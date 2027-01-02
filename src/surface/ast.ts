/**
 * The surface language's abstract syntax.
 *
 * Exists because `DerivationTree` records *where* a `@rule` matched, not the
 * shape of a production: a repeated production nests as same-label nodes
 * carrying partial values, so a pass over it cannot tell a partial value from
 * a complete one. The AST is built by the productions' own semantic actions,
 * which see each production exactly once. `parseToTree` remains the vehicle for
 * spans, diagnostics, and unparsing.
 */

// ── Names ────────────────────────────────────────────────────────────────────

/**
 * Who supplied a name — the `@` / `:` distinction (`surface-grammar.md` §2.2.1).
 *
 * `@` is a **namespace**, not a note about who chose the name: `machine` names
 * (`@self`, `@old`, `@result`, `@in`) denote values the machinery supplies and
 * are never renameable, while `author` names belong to the program. The two never
 * collide, which is why a variant field may be called `old` while `@old` still
 * denotes the snapshot.
 *
 * Carrying this in the **type** rather than in the string's spelling is what makes
 * the distinction checkable: `"old"` could be either, `{text: "old", space:
 * "machine"}` cannot.
 */
export type NameSpace = "machine" | "author"

/** One name and the namespace it belongs to. */
export interface Name {
    readonly text: string
    readonly space: NameSpace
}

/** A name the program owns: an author-chosen binder or a declared operation. */
export const authorName = (text: string): Name => ({ text, space: "author" })

/** A name the machinery supplies: a clause slot, a read, the `in:` argument. */
export const machineName = (text: string): Name => ({ text, space: "machine" })

// ── Expressions (`grammar.ts`'s `expr`) ───────────────────────────────────────

/**
 * Three application forms plus the primaries. No application production, no
 * anonymous binder — see `grammar.ts`'s `expr`.
 *
 * There is no separate unary node. `surface-syntax.md` §2.1's level-3 `unaryExpr`
 * and its lower levels all build a `Call`: a postfix send and a keyword send are
 * the same message chain, differing only in which of `messages`/`parts` carries
 * the selector.
 */
export type Expr = Call | BinOp | Primary

/** A receiver and its message chain. */
export interface Call {
    readonly kind: "call"
    readonly receiver: Primary
    /**
     * The selector's keyword parts, in source order. Empty for a bare operation
     * reference, which is a value, not a call. Collected greedily: when any
     * `key: arg` is present, all of them belong to this one call.
     */
    readonly parts: readonly KeyArg[]
    /** Unlabelled messages in the chain (the postfix unary send). */
    readonly messages: readonly string[]
}

/** A keyword part: `name: expr`. */
export interface KeyArg {
    readonly key: string
    readonly value: Expr
}

/** A binary call: one flat, left-associative precedence level. */
export interface BinOp {
    readonly kind: "binop"
    readonly op: string
    readonly lhs: Expr
    readonly rhs: Expr
}

/**
 * The primaries (§3.2's `primary`).
 *
 * A `pascalIdent` in expression position is a *variant reference* — a
 * zero-field variant read as a value (§3.4). A variant with fields is
 * *constructed*, which is `Construction`.
 */
export type Primary =
    | Lit
    | Ref
    | VariantRef
    | Construction
    | Paren
    | OpRef

/** A literal: whatever text a declared pattern matched (`surface-grammar.md` §2.4). */
export interface Lit {
    readonly kind: "lit"
    readonly text: string
}

/** A `camelCase` name in expression position — a binding or a declared operation. */
export interface Ref {
    readonly kind: "ref"
    readonly name: Name
}

/**
 * A zero-field variant as a value: `Red`, or qualified `Color Red`.
 * `qualifier` is the declaring type's name when written; bare is the default and
 * qualification is disambiguation.
 */
export interface VariantRef {
    readonly kind: "variantRef"
    readonly qualifier?: string
    readonly name: Name
}

/**
 * A construction with fields: `Point2D x: 1 y: 2`, or qualified
 * `Point Point2D x: 1 y: 2`.
 *
 * Fields are **named arguments**: each `field: value` pair binds by name, so the
 * order they are written in carries no meaning. Resolution requires the names to
 * be exactly the variant's declared set; elaboration emits the values in
 * declaration order, which is what the core's positional construction needs.
 */
export interface Construction {
    readonly kind: "construction"
    readonly qualifier?: string
    readonly variant: string
    readonly fields: readonly KeyArg[]
}

/** A parenthesized expression — the only way to re-open a message chain. */
export interface Paren {
    readonly kind: "paren"
    readonly inner: Expr
}

/**
 * An operation reference — the only spelling of a function value. An unbound
 * `camelCase` name in `primary` position resolves through the enclosing bindings,
 * then `Ω`.
 */
export interface OpRef {
    readonly kind: "opRef"
    readonly qualifier?: string
    readonly name: Name
}

// ── Types ─────────────────────────────────────────────────────────────────────

/**
 * A type is always a name, never a shape. There is no function-type production,
 * so no declaration can state `σ -> τ` and no position could inhabit one; an
 * operation's type is its `FunType` chain in `Ω`.
 *
 * No type variables, no type parameters — permanently. Subtyping is the sole
 * abstraction mechanism. `Family`/`Self` are reserved as declaration names.
 */
export interface AtomType {
    readonly kind: "atom"
    readonly name: string
}

// ── Spec records ────────────────────────────────────────────────────────────

/**
 * The recognized keys carry different shapes: `in`/`out` a type, `aux` a
 * reference, `properties` an expression; `para`/`histo` are bare flags. An
 * unknown key still parses as an expression so it can be reported rather than
 * rejected as a parse failure.
 */
export interface SpecRecord {
    readonly entries: readonly SpecEntry[]
}

/** One spec entry, discriminated by the key's value shape. */
export type SpecEntry =
    /** `in: Type` / `out: Type` — a declared type, not an expression. */
    | { readonly key: string; readonly kind: "type"; readonly type: AtomType }
    /** `properties: (…), <flags>` — an expression value. */
    | { readonly key: string; readonly kind: "expr"; readonly value: Expr }
    /**
     * `#name` — a reference to an operation, not a call of it.
     *
     * The sigil is what tells a reference apart from an application: `Foo bar`
     * applies (or constructs), while `#bar` names the operation itself. Every
     * spec key that takes an operation uses this one kind — `aux: #d` and
     * `inverse: #f` differ in what they mean, not in what they admit.
     */
    | { readonly key: string; readonly kind: "ref"; readonly name: string }
    /** `para` / `histo` — a bare flag. */
    | { readonly key: string; readonly kind: "flag" }

// ── Declarations ────────────────────────────────────────────────────────────

/** A program is `declaration*` — there are no expression statements. */
export interface SurfaceProgram {
    readonly declarations: readonly Declaration[]
}

/**
 * The forms a source file may declare.
 *
 * **Declined rather than pending:** `behavior`, `relation`, `query` and `io`
 * have no arm here because each lacks a *semantic* in the core, not merely a
 * production. A `relation`/`query` value is carried partly by auto-generated
 * operations that are not decided to be `Ω` entries, and an `io` transition
 * function returns a record, which the calculus has no type for. Giving one an
 * AST node with no production would put a form in the union that nothing can
 * reach, which is the shape this rule exists to reject
 * (`design-decisions.md` §"A declaration form exists only where a specification
 * and a semantic both do").
 */
export type Declaration = DataDecl | ProtocolDecl

/** `data Name <: Parent?` with an indented body. The head is a bare `pascalIdent`. */
export interface DataDecl {
    readonly kind: "data"
    readonly name: string
    readonly parent?: string
    readonly items: readonly DataBodyItem[]
}

/**
 * `protocol Name <: Parent1, Parent2?` with an indented body of operation
 * signatures.
 *
 * A member is a signature, not a definition: the protocol declares no variants,
 * so a member's `Self` is the conforming type, resolved per conformer
 * (`elaboration.md` §3.3).
 *
 * `parents` is always a list, and an absent clause is the empty one, so a reader
 * never has to tell "no parent" from "not yet known". More than one parent is legal
 * here and not on a `data` declaration: an obligation set is a union of
 * obligations (`design-decisions.md` §"A protocol's parents are a set; a data
 * type's is a link").
 */
export interface ProtocolDecl {
    readonly kind: "protocol"
    readonly name: string
    readonly parents: readonly string[]
    readonly members: readonly ProtocolMember[]
}

/**
 * The operations a protocol member may name, in this version.
 *
 * `unfold`, `merge` and `scan` are **not** here, and the reason is not policy: a
 * protocol member is an obligation on every conforming type, and no `data` body
 * can declare any of the three (they have no body-item production), so a member
 * of one of those kinds would be an obligation nothing could ever discharge. The
 * kinds return when their declarations do.
 */
export type ProtocolMemberOperation = "fold" | "map"

/**
 * One protocol member: an operation kind keyword plus its spec and optional
 * default body.
 *
 * The spec record is **required**: it is the member's type, and a signature
 * without one says nothing a conformer could provide. A `fold`/`map` member may
 * take a default; nothing else is a member this version admits.
 */
export interface ProtocolMember {
    readonly kind: "protocolMember"
    readonly operation: ProtocolMemberOperation
    readonly name: string
    readonly spec: SpecRecord
    /** The default body, when the member supplies one. */
    readonly body?: Expr
    /**
     * A default's contract clauses.
     *
     * Parsed, not elaborated: no clause elaborates yet (`elaboration.md` §5, the
     * contracts stage), so a member carrying one reports `unevaluated-contract`
     * exactly as a fold does.
     */
    readonly contractClauses: readonly ContractClause[]
}

/** A `data` body item. */
export type DataBodyItem =
    | VariantDecl
    | FoldDecl
    | UnfoldDecl
    | MapDecl
    | MergeDecl
    | ScanDecl
    | SatisfiesClause

/** `satisfies: ProtocolName` — conformance, a typing fact rather than a value. */
export interface SatisfiesClause {
    readonly kind: "satisfies"
    readonly protocol: string
}

/** Fields in declaration order; the surface spells them by name. */
export interface VariantDecl {
    readonly kind: "variantDecl"
    readonly name: string
    readonly fields: readonly FieldDecl[]
}

/** One variant field: `name: Type`. */
export interface FieldDecl {
    readonly name: string
    readonly type: AtomType
}

/**
 * `fold name specRecord?` with an indented body. Contract clauses parse here
 * because they are `foldItem`s; their semantics — the bindable-name set per
 * clause kind and the head arity — are a resolution rule, not elaboration.
 */
export interface FoldDecl {
    readonly kind: "foldDecl"
    readonly name: string
    readonly spec?: SpecRecord
    readonly contractClauses: readonly ContractClause[]
    readonly arms: readonly CaseArm[]
}

/**
 * One unfold arm: `Variant :seed -> guard | field: value …`.
 *
 * The arm is **seed-keyed**. Its head names a variant of the seed type, and its
 * body is the payload that supplies the declaring type's fields for that seed.
 *
 * **There is no guard, and that is what makes the construct total.** A guard is an
 * arbitrary `Bool`, so "some guard holds for every seed" is undecidable at
 * compile time; a declaration that could not produce a value for some seed would
 * type-check and strand at run time. Keying the head on the seed instead makes
 * exhaustiveness a check over a **finite declared variant set**, which is
 * decidable, and it leaves no expression in the arm whose value could disagree
 * with the structure that selected it.
 *
 * The consequence to accept: a seed type with no variants — a pattern carrier
 * such as `Int` — has no case split, so it cannot be an unfold's seed. Where the
 * structural stop is wanted, the seed is written as the data it is (`Nat`, whose
 * `Zero` stops the descent).
 */
export interface UnfoldArm {
    readonly head: ArmHead
    readonly payload: Expr
}

/**
 * `unfold name <in: Seed>` with an indented body of variant arms.
 *
 * **The result type is the declaring declaration, and it is not writable.** A
 * data unfold builds the type it is declared in, so the only spelling `out:`
 * could ever take is `Family` — a mandatory field with one possible value, which
 * is not a signature but a tautology. Worse, `Family` is the one type no arm can
 * *produce* (`prelude.md` §3), so `out: Family` reads as a claim that every arm
 * returns something nobody can hold. Omitting it states the same fact without
 * asserting its negation, so a data unfold has no `out:` at all.
 *
 * `in:` names the seed and is optional, because a seedless unfold is a constant
 * constructor (`elaboration.md` §3.1).
 */
export interface UnfoldDecl {
    readonly kind: "unfoldDecl"
    readonly name: string
    readonly spec?: SpecRecord
    readonly contractClauses: readonly ContractClause[]
    readonly arms: readonly UnfoldArm[]
}

/**
 * A map is field-keyed, not variant-keyed: each transform names a field and
 * binds its own parameter, so only the named fields change. Recursion through
 * `Family` descends automatically — that is what makes it a map rather than a
 * fold that happens to rebuild.
 * A map is an operation, so it carries the same contract set a fold does, in
 * the same shape: `contractClauses` holds the block that precedes the
 * transforms, and each clause describes the map as a whole rather than one
 * transform (`elaboration.md` §5).
 */
export interface MapDecl {
    readonly kind: "mapDecl"
    readonly name: string
    readonly spec?: SpecRecord
    readonly contractClauses: readonly ContractClause[]
    readonly transforms: readonly FieldTransform[]
}

/**
 * One field transform: `field param -> expr`. `param` binds the field's current
 * value, so a transform needs no lambda form of its own.
 */
export interface FieldTransform {
    readonly field: string
    readonly param: string
    readonly body: Expr
}

/**
 * A composed operation: `merge name <#op, #op, …>`.
 *
 * A merge declares no body because it has no semantics of its own — it is the
 * **composition** of the operations it names, applied in the order written, so
 * the first stage consumes the receiver and each later stage consumes its
 * predecessor's result. That is why `elaboration.md` §4.5 describes a merge by
 * rewriting one instead of by a rule: the stages say everything.
 *
 * The stages are **references**, not calls — `#doubleSum` names an operation
 * rather than invoking one — which is the same `#name` form a spec record's
 * `aux`/`inverse`/`distributive` take (`surface-grammar.md` §2.3).
 */
export interface MergeDecl {
    readonly kind: "mergeDecl"
    readonly name: string
    readonly stages: readonly string[]
}

/**
 * Every partial result of an existing fold: `scan name <#fold>`.
 *
 * A scan is declared over **another operation**, not over arms of its own, so it
 * carries one reference and no body. It installs as a getter, which is why its
 * target must be a getter too: a fold taking `in:` would make the scan a method
 * and the `in:` value's role at inner nodes a decision nobody has made.
 */
export interface ScanDecl {
    readonly kind: "scanDecl"
    readonly name: string
    readonly target: string
}

/** `demands: self | expr` — a clause kind, its bindable names, its body. */
/**
 * A contract clause on an operation: `demands`, `ensures`, or `rescue`.
 *
 * `invariant` is deliberately absent. An invariant describes the **instance**,
 * not one operation — `self size >= 0` holds of a `Stack` however many
 * operations it has — so it belongs at the declaration level, where it holds
 * around every operation rather than being restated on each (`elaboration.md`
 * §5.4). A clause belongs to an operation, which is why only these three do.
 */
export interface ContractClause {
    readonly kind: "demands" | "ensures" | "rescue"
    readonly bindings: readonly Binding[]
    readonly body: Expr
}

/**
 * One name a head introduces.
 *
 * `name` carries the namespace (`@` or `:`), and `label` says **which field**
 * an author binding fills. An arm head is label-keyed — `Cons :rest :value` and
 * `Cons :value :rest` denote the same handler — so a binding without a label
 * (`@old`, `_`) names no field: a machine parameter is extra to the variant's
 * fields, and a bare `_` stands for the field in the position it is written.
 */
export interface Binding {
    readonly name: Name
    /** The field this binding names, when it names one. */
    readonly label?: string
}

/**
 * `armHead -> armBody`. Bindings beyond the variant's field count bind the
 * fold's `in:` value — the only seed-binding mechanism.
 */
export interface CaseArm {
    readonly head: ArmHead
    readonly body: Expr
}

/** An arm head: a variant name (or `_`) and its bindings. */
export interface ArmHead {
    /** `undefined` for the wildcard arm `_`. */
    readonly variant?: string
    readonly bindings: readonly Binding[]
}
