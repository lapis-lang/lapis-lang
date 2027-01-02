/**
 * Name resolution for the surface language — the first tree-consuming pass.
 *
 * The pass walks the surface AST and answers the four questions elaboration
 * cannot answer locally:
 *
 * 1. **Which declarations exist**, and what each contributes — declared type
 *    names, their variants and fields, and their operations. This is the
 *    declaration table, and it is what makes the bare-vs-qualified rule
 *    decidable: a bare name resolves iff it is unique in scope.
 * 2. **Whether every type name resolves.** The surface has no type variables
 *    and no type parameters, permanently (`grammar.ts`'s `atomType`), so a name
 *    that is neither built in nor declared has no legitimate meaning. It is an
 *    error at the annotation, not an opaque variable minted for later: a minted
 *    variable would fail somewhere else entirely, far from the misspelling.
 * 3. **Whether every constructor resolves.** A construction names its variant
 *    inside a body, where `unknown-type` cannot reach, so constructor position
 *    gets its own walk: the name must denote a declared variant, a qualifier
 *    must name the type that declares it, and the keyword sequence must equal
 *    the variant's declared field sequence.
 * 4. **Whether a reserved reference was taken as a declaration name.**
 *    `Family` and `Self` are the language-defined recursive references; a user
 *    declaration may not shadow them, or the same spelling would flip the
 *    recursion discipline by what else happens to be in scope.
 *
 * Resolution is a separate pass rather than grammar gates because every one of
 * these questions is *whole-program*: `data List` may declare `Cons` before
 * `data Nat` refers to it, and the surface has no ordering rule.
 */

import type {
    AtomType,
    CaseArm,
    Construction,
    ContractClause,
    DataBodyItem,
    DataDecl,
    Declaration,
    Expr,
    FoldDecl,
    MapDecl,
    MergeDecl,
    Primary,
    ProtocolDecl,
    ProtocolMember,
    ScanDecl,
    SpecEntry,
    SpecRecord,
    SurfaceProgram,
    UnfoldArm,
    UnfoldDecl,
    VariantDecl,
} from "./ast.ts"

import { declaredSchemes, type SchemeRead } from "./schemes.ts"
import {
    isClaimSpecKey,
    isOperationClaimSpecKey,
    isRefSpecKey,
    isTermSpecKey,
    SPEC_KEYS,
} from "./spec_keys.ts"

// ── Diagnostics ──────────────────────────────────────────────────────────────

/**
 * A resolution failure: a rule, the offending name, and a message that names
 * the remedy.
 *
 * The message *text* is not yet pinned. This pass fixes the *reasons*: one
 * place per rejection for the diagnostic vocabulary to be pinned against.
 */
export interface ResolutionError {
    readonly reason:
        | "reserved-declaration-name"
        | "duplicate-declaration"
        | "duplicate-variant"
        | "unknown-type"
        | "unknown-variant"
        | "unknown-constructor"
        | "ambiguous-constructor"
        | "bad-qualifier"
        | "selector-mismatch"
        | "arity-mismatch"
        | "selector-arity"
        | "unknown-field"
        | "duplicate-spec-key"
        | "duplicate-field"
        | "duplicate-binding"
        | "out-of-order-clause"
        | "duplicate-rescue"
        | "clause-arity"
        | "clause-name"
        | "duplicate-transform"
        | "duplicate-inverse"
        | "unknown-spec-key"
        | "invalid-law"
        | "duplicate-law"
        | "duplicate-arm"
        | "reserved-binding-name"
        | "wildcard-arm"
        | "unknown-operation"
        | "invalid-parent"
        | "invalid-narrowing"
        | "parent-cycle"
        | "invalid-field-type"
        | "unknown-protocol"
        | "duplicate-member"
        | "duplicate-satisfies"
        | "diamond-mismatch"
        | "operation-case"
        | "scan-target"
        | "invalid-composition"
        | "incomplete-arms"
    readonly message: string
}

// ── The declaration table ────────────────────────────────────────────────────

/** One declared variant: its name and its fields in declaration order. */
export interface ResolvedVariant {
    readonly name: string
    readonly fields: readonly { readonly name: string; readonly type: AtomType }[]
}

/** One declared `data` type, as the rest of the pipeline sees it. */
export interface ResolvedData {
    readonly name: string
    readonly parent?: string
    readonly variants: readonly ResolvedVariant[]
    readonly folds: readonly FoldDecl[]
    readonly unfolds: readonly UnfoldDecl[]
    readonly maps: readonly MapDecl[]
    readonly merges: readonly MergeDecl[]
    readonly scans: readonly ScanDecl[]
    /** The protocols this declaration claims conformance to, in source order. */
    readonly satisfies: readonly string[]
}

/** One declared `protocol`, as resolution and elaboration see it. */
export interface ResolvedProtocol {
    readonly name: string
    /**
     * Every protocol this one extends, in declaration order.
     *
     * A list rather than one name: a protocol's obligation set is a union of
     * obligations, so a multi-parent head asks for more requirements rather than
     * needing to say which chain a member belongs to
     * (`design-decisions.md` §"A protocol's parents are a set; a data type's is a
     * link").
     */
    readonly parents: readonly string[]
    readonly members: readonly ProtocolMember[]
}

/** What a program declares, indexed for resolution. */
export interface DeclarationTable {
    /** The declared types, in source order. */
    readonly types: ReadonlyMap<string, ResolvedData>
    /**
     * Variant name → **every** declaring type's name, for bare resolution.
     *
     * Every candidate is kept so an ambiguity diagnostic can name each side.
     * Bare use resolves only when exactly one candidate is unrelated to the
     * others; see `ambiguousVariants`.
     */
    readonly variants: ReadonlyMap<string, readonly string[]>
    /**
     * Variant names whose declarers are not all one lineage — bare use is
     * ambiguous.
     *
     * A parent and a child that both declare a variant are *not* ambiguous: the
     * child's declaration is the parent's, narrowed (comb inheritance), so a
     * bare construction still denotes one constructor. Only declarers with no
     * ancestry relation collide.
     */
    readonly ambiguousVariants: ReadonlySet<string>
    /**
     * The operation names the program declares, across all types — folds and
     * maps, which are the only forms that declare one today (a `protocol`
     * member would too, but that has no production: `overview.md` §12.45).
     *
     * A **send** position is resolved against this set. A **reference** position
     * is not: it admits a binding and nothing else, because no surface value can
     * have a function type, so there is no spelling for an operation reached
     * without a receiver.
     *
     * It is collected whole-table rather than walked in order because the
     * surface has no declaration ordering rule: a fold may name one declared
     * below it.
     */
    readonly operations: ReadonlySet<string>
    /**
     * A carrier's name → the operation names that carrier declares.
     *
     * `aux d` resolves against this, not against `operations`:
     * `elaboration.md` §4.3 requires the auxiliary fold to be declared on the
     * same type as the primary one, so a companion belonging to another carrier
     * is not the companion the read names.
     */
    readonly operationsByCarrier: ReadonlyMap<string, ReadonlySet<string>>
    /**
     * A field name → the variants that declare it, in declaration order.
     *
     * A field is **not** a selector (`elaboration.md` §2.5: a unary send names a
     * parameterless fold). This index exists only so that a send naming a field
     * is rejected with a diagnostic that says which field it is and how to read
     * it, rather than as an unknown name. It resolves nothing.
     */
    readonly fields: ReadonlyMap<string, readonly string[]>
    /**
     * The declared protocols, in source order.
     *
     * A `protocol` declares no values and no types — it is a constraint — so it
     * lives in its own index rather than in `types`. A `satisfies:` claim is
     * checked against it, and elaboration turns each claim into an intersection
     * (`elaboration.md` §3.7).
     */
    readonly protocols: ReadonlyMap<string, ResolvedProtocol>
}

/** A resolution outcome: the table, the errors, or both. */
export interface ResolutionResult {
    readonly table: DeclarationTable
    readonly errors: readonly ResolutionError[]
    /** Whether the program resolved without errors. */
    readonly ok: boolean
}

/**
 * The names the language defines and no declaration may take.
 *
 * `Family` and `Self` are references, not types: `Family` is the μ-bound α of
 * the carrier being analyzed and `Self` is the declaring type itself.
 */
export const RESERVED_DECLARATION_NAMES: readonly string[] = ["Family", "Self"] as const

/**
 * The type names that resolve without a declaration (§3.8).
 *
 * `Any` and `Nothing` are the lattice bounds; `Family` and `Self` are the
 * recursive references. There are no others: a name not in this set must be
 * declared by the program.
 */
export const BUILTIN_TYPE_NAMES: readonly string[] = [
    "Any",
    "Nothing",
    "Family",
    "Self",
] as const

// ── The pass ─────────────────────────────────────────────────────────────────

/**
 * Resolve a program's names.
 *
 * Two phases, because a program's declarations are unordered: collect the table
 * from every declaration first, then validate every reference against it. A
 * single walk would reject a forward reference (`Cons` used by a type declared
 * above the one that declares it) — legal in the surface, which has no
 * declaration ordering rule.
 */
export function resolveProgram(program: SurfaceProgram): ResolutionResult {
    const errors: ResolutionError[] = []
    const table = collectTable(program.declarations, errors)
    // Which operation each map has claimed as its inverse, keyed by the
    // INVERSE's name. Program-wide because inverses pair one-to-one across the
    // program, not within one declaration.
    const inverses = new Map<string, string>()
    for (const decl of program.declarations) {
        validateDeclaration(decl, table, errors, inverses)
    }
    return { table, errors, ok: errors.length === 0 }
}

/** Phase one: build the declaration table, reporting declaration-level errors. */
function collectTable(
    declarations: readonly Declaration[],
    errors: ResolutionError[],
): DeclarationTable {
    const types = new Map<string, ResolvedData>()
    const protocols = new Map<string, ResolvedProtocol>()

    for (const decl of declarations) {
        if (RESERVED_DECLARATION_NAMES.includes(decl.name)) {
            errors.push({
                reason: "reserved-declaration-name",
                message: `"${decl.name}" is reserved by the language and cannot name a ` +
                    `declaration — choose another name`,
            })
        }
        switch (decl.kind) {
            case "data": {
                if (types.has(decl.name)) {
                    errors.push({
                        reason: "duplicate-declaration",
                        message: `"${decl.name}" is declared more than once`,
                    })
                    continue
                }
                types.set(decl.name, resolveData(decl, errors))
                break
            }
            // A protocol takes a declaration slot but is not a type: it declares
            // no variants, so nothing constructs it and it never reaches `types`.
            case "protocol": {
                if (types.has(decl.name) || protocols.has(decl.name)) {
                    errors.push({
                        reason: "duplicate-declaration",
                        message: `"${decl.name}" is declared more than once`,
                    })
                    continue
                }
                protocols.set(decl.name, resolveProtocol(decl, errors))
                break
            }
        }
    }

    // The variant index needs every declaration before it can classify a
    // collision, because "several declaring types" is not yet ambiguity: a
    // parent and child that both declare a variant are one constructor.
    const variants = new Map<string, string[]>()
    for (const data of types.values()) {
        for (const variant of data.variants) {
            const candidates = variants.get(variant.name)
            if (candidates === undefined) variants.set(variant.name, [data.name])
            else if (!candidates.includes(data.name)) candidates.push(data.name)
        }
    }

    const ambiguous = new Set<string>()
    for (const [name, candidates] of variants) {
        if (!allOneLineage(candidates, types)) ambiguous.add(name)
    }

    // Operation names, likewise whole-table. A fold is declared inside the type
    // it folds, so its name is the referring program's to read from anywhere in
    // the program — there is no ordering rule for the surface to enforce
    // (`resolveProgram`'s two phases exist for the same reason). What this set
    // does *not* decide is which type's operation a bare name means; that is
    // `Ω`'s keying, not resolution's.
    //
    // A `map` contributes an entry just as a fold does: it elaborates to an
    // operation (`elaboration.md` §4.4), so its name is one a body may send to.
    // So does an `unfold`: it takes a seed and constructs, which makes it the
    // *static* end of a composition rather than an instance member — and a merge
    // that fuses an unfold with a fold (`merge Total <#From, #sum>`) is the shape
    // a merge exists for, so leaving it out would make the sharpest case
    // unspellable.
    const operations = new Set<string>()
    const operationsByCarrier = new Map<string, Set<string>>()
    for (const data of types.values()) {
        const owned = new Set<string>()
        for (const fold of data.folds) owned.add(fold.name)
        for (const map of data.maps) owned.add(map.name)
        for (const unfold of data.unfolds) owned.add(unfold.name)
        operationsByCarrier.set(data.name, owned)
        for (const name of owned) operations.add(name)
    }

    // Field names, for the diagnostic that tells a field apart from a selector.
    // A name reaches here whether it belongs to the receiver or not: the message
    // names the declaring variant, so it does not claim the receiver has that
    // field.
    const fields = new Map<string, string[]>()
    for (const data of types.values()) {
        for (const variant of data.variants) {
            for (const field of variant.fields) {
                const declarers = fields.get(field.name)
                if (declarers === undefined) fields.set(field.name, [variant.name])
                else if (!declarers.includes(variant.name)) declarers.push(variant.name)
            }
        }
    }

    return {
        types,
        variants,
        ambiguousVariants: ambiguous,
        operations,
        operationsByCarrier,
        fields,
        protocols,
    }
}

/**
 * Whether every declarer of one variant name belongs to a single inheritance
 * chain — i.e. whether they are one constructor rather than a collision.
 *
 * A child re-declaring an inherited variant is narrowing it (comb inheritance),
 * so `List` and `IntList <: List` both declaring `Cons` is *not* ambiguous: bare
 * `Cons` still denotes one constructor. Two types with no ancestry relation are
 * a genuine collision, and the qualified form is required.
 */
function allOneLineage(
    candidates: readonly string[],
    types: ReadonlyMap<string, ResolvedData>,
): boolean {
    for (let i = 0; i < candidates.length; i++) {
        for (let j = i + 1; j < candidates.length; j++) {
            const a = candidates[i]!
            const b = candidates[j]!
            if (!isAncestorOf(a, b, types) && !isAncestorOf(b, a, types)) return false
        }
    }
    return true
}

/** Whether `ancestor` is `name`'s parent, grandparent, … (declared names only). */
function isAncestorOf(
    ancestor: string,
    name: string,
    types: ReadonlyMap<string, ResolvedData>,
): boolean {
    const seen = new Set<string>()
    let current = types.get(name)?.parent
    while (current !== undefined && !seen.has(current)) {
        if (current === ancestor) return true
        seen.add(current)
        current = types.get(current)?.parent
    }
    return false
}

/**
 * Every variant `decl` has, its own first then each ancestor's — the member set
 * `allVariants()` assembles at the type level, read here from the declaration
 * table because resolution runs before any type is built.
 *
 * Comb inheritance makes a variant belong to the whole chain: a child
 * constructing an inherited variant and a fold arm naming one are both legal,
 * and `elaboration.md` §7's dispatch sends an inherited variant to the parent's
 * handler. Resolution must therefore answer from the combined set, or the first
 * arm an author writes after `data D <: B` is reported `unknown-variant`.
 *
 * A cycle is guarded rather than assumed absent: `isAncestorOf` and this walk
 * both stop on a repeated name, so a malformed chain cannot hang resolution —
 * the cycle is reported separately.
 */
function variantsInLineage(
    decl: ResolvedData,
    types: ReadonlyMap<string, ResolvedData>,
): ResolvedVariant[] {
    const result = [...decl.variants]
    const seen = new Set<string>([decl.name])
    let current = decl.parent
    while (current !== undefined && !seen.has(current)) {
        seen.add(current)
        const resolved = types.get(current)
        if (resolved === undefined) break
        result.push(...resolved.variants)
        current = resolved.parent
    }
    return result
}

/** Build one type's resolved form, reporting duplicate variant names. */
function resolveData(decl: DataDecl, errors: ResolutionError[]): ResolvedData {
    const variants: ResolvedVariant[] = []
    const folds: FoldDecl[] = []
    const unfolds: UnfoldDecl[] = []
    const maps: MapDecl[] = []
    const merges: MergeDecl[] = []
    const scans: ScanDecl[] = []
    const satisfies: string[] = []
    const seen = new Set<string>()

    for (const item of decl.items) {
        switch (item.kind) {
            case "variantDecl": {
                if (seen.has(item.name)) {
                    errors.push({
                        reason: "duplicate-variant",
                        message:
                            `"${decl.name}" declares the variant "${item.name}" more than once`,
                    })
                    continue
                }
                seen.add(item.name)
                variants.push({
                    name: item.name,
                    fields: reportDuplicateFields(decl, item, errors),
                })
                break
            }
            case "foldDecl":
                folds.push(item)
                break
            case "unfoldDecl":
                unfolds.push(item)
                break
            case "mapDecl":
                maps.push(item)
                break
            case "mergeDecl":
                merges.push(item)
                break
            case "scanDecl":
                scans.push(item)
                break
            // A conformance claim is collected here and validated in phase two,
            // because the protocol it names may be declared below this type.
            case "satisfies":
                // A repeated claim is one obligation, not two: the conformance
                // check would otherwise run twice over the same requirements and
                // report every missing member twice. Every other binding site
                // rejects a repetition, so this one does too.
                if (satisfies.includes(item.protocol)) {
                    errors.push({
                        reason: "duplicate-satisfies",
                        message:
                            `"${decl.name}" claims conformance to "${item.protocol}" more than once`,
                    })
                    break
                }
                satisfies.push(item.protocol)
                break
        }
    }

    return decl.parent === undefined
        ? { name: decl.name, satisfies, variants, folds, unfolds, maps, merges, scans }
        : {
            name: decl.name,
            parent: decl.parent,
            satisfies,
            variants,
            folds,
            unfolds,
            maps,
            merges,
            scans,
        }
}

/**
 * Collect a `protocol`'s members, reporting what is decidable from the
 * declaration alone.
 *
 * **A name is declared once.** Two members of one name would give a conformer two
 * things to supply for one word.
 *
 * The rest of a member's shape is the grammar's, not this pass's: the kind is
 * restricted to the two a `data` body can discharge, the spec record is required,
 * and the name is an `operationName` for both, so no case rule is needed. Whether a
 * *conformer* provides each required operation is answered at elaboration, when a
 * conforming type is in hand.
 */
function resolveProtocol(
    decl: ProtocolDecl,
    errors: ResolutionError[],
): ResolvedProtocol {
    const seen = new Set<string>()

    for (const member of decl.members) {
        if (seen.has(member.name)) {
            errors.push({
                reason: "duplicate-member",
                message: `"${decl.name}" declares the member "${member.name}" more than once`,
            })
        }
        seen.add(member.name)
        // Everything else a member can get wrong is decided by a shape this pass
        // already sees: the kind is restricted by the grammar to the two a `data`
        // body can discharge, the spec is required by the grammar, and the name's
        // case follows from the kind because both admitted kinds take
        // `operationName`. What remains is the member's own references, which
        // `validateMember` checks against the table.
    }

    return { name: decl.name, parents: decl.parents, members: decl.members }
}

/**
 * Report a field name a variant declares twice, keeping every declared field.
 *
 * A field's name **is** its construction selector, and the order-insensitivity
 * argument in `surface-grammar.md` §2.8 rests on the names being unique within
 * the variant (`surface-syntax.md` §4.1 states it as a premise). A repeated name
 * breaks that premise in two ways. A **construction** naming the field once
 * still satisfies the selector check, because the rule compares name *sets* and
 * a duplicate declaration has no name the construction omitted — so the
 * construction leaves elaboration free to fill two positions. A **value**
 * cannot keep both: `VariantVal.fields` is a name-keyed `Map`, so the second slot
 * is silently dropped (`overview.md` §12.90). This pass is the only place the
 * declaration can be reported.
 *
 * Every field is kept rather than deduplicated, which is what a variant-level
 * `duplicate-variant` does. The difference is deliberate: dropping a field would
 * change the arity every later check measures against, so an arm that names both
 * positions — the natural spelling when the declaration itself writes both —
 * would report `arity-mismatch` claiming it “binds 2 name(s), but the variant has
 * 1 field(s)”, contradicting the declaration it is looking at. One mistake keeps
 * one message.
 */
function reportDuplicateFields(
    decl: DataDecl,
    variant: VariantDecl,
    errors: ResolutionError[],
): readonly { readonly name: string; readonly type: AtomType }[] {
    const seen = new Set<string>()
    const fields: { readonly name: string; readonly type: AtomType }[] = []
    for (const field of variant.fields) {
        if (seen.has(field.name)) {
            errors.push({
                reason: "duplicate-field",
                message: `the variant "${variant.name}" of "${decl.name}" declares the ` +
                    `field "${field.name}" more than once — a field's name is its ` +
                    `construction selector, and a value keeps one slot per name`,
            })
        }
        seen.add(field.name)
        fields.push({ name: field.name, type: field.type })
    }
    return fields
}

/**
 * Report a name that a binding site may not take, and otherwise remember it.
 *
 * Every binding site is a *declaration* site — a variant field, an arm head, a
 * clause head, or a `map` transform's key — and "names are declared, never
 * bound" is the rule they share (`design-decisions.md` §"Program shape and name
 * introduction"). Introducing one name twice in one scope is what each caller
 * rejects; which reason it reports is the only thing that differs.
 */
function declareBinding(
    name: string,
    seen: Set<string>,
    reason: ResolutionError["reason"],
    message: string,
    errors: ResolutionError[],
): void {
    if (seen.has(name)) {
        errors.push({ reason, message })
        return
    }
    seen.add(name)
}

/**
 * Reject a **type** name the language defines where an author chooses a
 * binding's name.
 *
 * Only `Family` and `Self` reach this check: they are *type* references
 * (`RESERVED_DECLARATION_NAMES` forbids both as declaration names), and no
 * binding may shadow one for a body beneath it.
 *
 * The five machinery names are **not** reserved. `@` is the machine's namespace
 * (`surface-grammar.md` §2.2.1), so `in`, `self`, `old`, `prev` and `aux` are
 * ordinary identifiers: a field, an operation, a declaration or an arm binder
 * may be named any of them, and the machine's value is reached as `@name`.
 * Reserving them was what made `Bar in: Any` unspellable.
 */
function rejectReservedBinding(
    name: string,
    context: string,
    errors: ResolutionError[],
): void {
    if (!RESERVED_DECLARATION_NAMES.includes(name)) return
    errors.push({
        reason: "reserved-binding-name",
        message: `${context} binds "${name}", which the language defines — ` +
            `\`Family\` is the carrier's μ-bound and \`Self\` the declaring type, ` +
            `so neither may name a binding`,
    })
}

/** Phase two: validate every reference in a declaration against the table. */
function validateDeclaration(
    decl: Declaration,
    table: DeclarationTable,
    errors: ResolutionError[],
    inverses: Map<string, string>,
): void {
    switch (decl.kind) {
        case "data": {
            if (decl.parent !== undefined) {
                requireTypeName(decl.parent, `the parent of "${decl.name}"`, table, errors)
                validateParent(decl, table, errors)
            }
            for (const item of decl.items) {
                if (item.kind === "satisfies") {
                    requireProtocolName(
                        item.protocol,
                        `the conformance claim of "${decl.name}"`,
                        table,
                        errors,
                    )
                }
                validateBodyItem(decl, item, table, errors, inverses)
            }
            return
        }
        case "protocol": {
            for (const parent of decl.parents) {
                requireProtocolName(parent, `the parent of "${decl.name}"`, table, errors)
            }
            validateProtocolParents(decl, table, errors)
            validateDiamond(decl, table, errors)
            for (const member of decl.members) {
                validateMember(member, decl, table, errors)
            }
            return
        }
    }
}

/**
 * Validate a `data` declaration's parent clause against `surface-syntax.md` §4.1.
 *
 * The parent's *name* is checked separately (`requireTypeName`, `unknown-type`).
 * This is the four remaining rules the section states, each of which was
 * accepted silently before: a declaration that broke one resolved clean and
 * elaborated, so the type built was not the type the source described.
 *
 * - **No `Any`/`Nothing` extension.** Every data type is already an implicit
 *   subtype of `Any`, and the bottom type has no subtypes, so `[<: Any]` and
 *   `[<: Nothing]` describe no relation a declaration can add.
 * - **Ancestry is acyclic.** `data A <: B` / `data B <: A` makes the member set
 *   undefined; the build would also reject it, but the diagnostic belongs where
 *   the author can be pointed at the two declarations.
 * - **A variant name is not re-declared** unless the redeclaration is a valid
 *   field narrowing, checked by `validateNarrowing`.
 */
function validateParent(
    decl: DataDecl,
    table: DeclarationTable,
    errors: ResolutionError[],
): void {
    const parent = decl.parent
    if (parent === undefined) return

    if (parent === "Any" || parent === "Nothing") {
        errors.push({
            reason: "invalid-parent",
            message: parent === "Any"
                ? `"${decl.name}" declares \`<: Any\`, which adds nothing — every data ` +
                    `type is already a subtype of \`Any\`, so the clause describes no ` +
                    `relation; remove it`
                : `"${decl.name}" declares \`<: Nothing\`, which no type can satisfy — ` +
                    `the bottom type has no subtypes; remove the clause`,
        })
        return
    }

    // `decl.name` declared as its own ancestor covers `A <: A` too: the walk
    // starts at the parent, so the self case needs the name check as well.
    if (decl.name === parent || isAncestorOf(decl.name, parent, table.types)) {
        errors.push({
            reason: "parent-cycle",
            message: `"${decl.name}" and "${parent}" are each the other's ancestor — a ` +
                `parent chain must be acyclic, since a variant set is the chain's union`,
        })
        return
    }

    const ancestors = table.types.get(parent)
    if (ancestors === undefined) return

    const own = new Map<string, ResolvedVariant>()
    for (const item of decl.items) {
        if (item.kind === "variantDecl") {
            own.set(item.name, {
                name: item.name,
                fields: item.fields.map((f) => ({ name: f.name, type: f.type })),
            })
        }
    }
    const inherited = variantsInLineage(ancestors, table.types)
    for (const [name, variant] of own) {
        const ancestor = inherited.find((v) => v.name === name)
        if (ancestor === undefined) continue
        // A restatement is a narrowing even when it reads identically: `Family`
        // is the μ-bound of the carrier being *declared*, so `rest: Family`
        // means "a List" in `List` and "an IntList" in `IntList <: List`. The
        // recursion rebinds, which is why the prelude's own `IntList <: List`
        // restates `Cons` verbatim and is a narrower type. Textual identity is
        // therefore not a no-op test, and this rule must not treat it as one.
        validateNarrowing(decl, variant, ancestor, table, errors)
    }
}

/**
 * Whether a re-declared inherited variant is a valid covariant narrowing
 * (`surface-syntax.md` §4.1, "Field narrowing").
 *
 * The child restates some or all of the parent's fields, and each restated type
 * must be a *subtype* of the parent's: narrowing is what makes depth subtyping
 * sound, so widening would make the child's value invalid where the parent's was
 * expected. Fields the child does not mention are inherited unchanged, and a
 * field the parent does not have is not a narrowing at all — it is a new field,
 * which comb inheritance does not admit.
 *
 * The subtype question is asked of the declaration *table*, not of built types:
 * resolution runs before any type exists, and the two answers available here are
 * the ones the source can decide — the same name (exact), or `Family`/`Self`
 * identity. A relation that needs the built lattice (a declared descendant used
 * as a field type) is admitted here and settled by the type-level check, so this
 * rule never rejects a program the lattice would accept.
 */
function validateNarrowing(
    decl: DataDecl,
    child: ResolvedVariant,
    parent: ResolvedVariant,
    table: DeclarationTable,
    errors: ResolutionError[],
): void {
    for (const field of child.fields) {
        const inherited = parent.fields.find((f) => f.name === field.name)
        if (inherited === undefined) {
            errors.push({
                reason: "invalid-narrowing",
                message: `"${decl.name}" re-declares the inherited variant "${child.name}" ` +
                    `with a new field "${field.name}" — a narrowing may restate an inherited ` +
                    `field's type, never add one`,
            })
            continue
        }
        if (isNarrowingType(field.type, inherited.type, table.types)) continue
        errors.push({
            reason: "invalid-narrowing",
            message: `"${decl.name}" re-declares "${child.name}"'s field "${field.name}" as ` +
                `${field.type.name}, but the inherited field is ${inherited.type.name} — a ` +
                `re-declaration may narrow a field's type, never widen it`,
        })
    }
}

/**
 * Whether a re-specified field type narrows its inherited type.
 *
 * The rule is §4.1's: each restated field type must be a subtype of the parent's.
 * Resolution runs before any type is built, so it can decide two cases with
 * certainty and must not overreach on the rest:
 *
 * - **Decided here.** A declared name pair is related exactly when one is the
 *   other or a declared ancestor; a mismatch is `invalid-narrowing`. `Any` and
 *   `Nothing` are decided too, because they are the lattice's bounds rather than
 *   declarations: `Any` is the *widest* type, so no field narrows to it, and
 *   `Nothing` narrows every field (S-Bot) — including this one.
 * - **Deferred.** `Family` and `Self` are structural and resolve per carrier, so
 *   a pair involving either cannot be judged from names alone; a `Family` on both
 *   sides is the `IntList <: List` shape and must stay legal. An undeclared name
 *   never reaches here (`unknown-type` fires first), so "not a declared type"
 *   means one of the structural names and is admitted.
 */
function isNarrowingType(
    child: AtomType,
    parent: AtomType,
    types: ReadonlyMap<string, ResolvedData>,
): boolean {
    if (child.name === parent.name) return true
    // `Any` is the top: no field type is a subtype of it but itself, so a
    // restatement to `Any` widens — the child would then hold a value the
    // parent's field forbids, and `isSubtype(child, parent)` would be false
    // while the value remained constructible.
    if (child.name === "Any") return false
    // `Nothing` is the bottom: it is a subtype of every field type (S-Bot).
    if (child.name === "Nothing") return true
    // `Family`/`Self` resolve per carrier and cannot be related by name. A
    // `Nothing` child is already handled above; anything else here is undecidable
    // from the declaration table, so admit it and let the type-level check decide.
    if (isStructuralTypeName(child.name) || isStructuralTypeName(parent.name)) return true
    if (!types.has(parent.name)) return true
    return isAncestorOf(parent.name, child.name, types)
}

/** The type names `elaborateType` resolves structurally rather than by lookup. */
function isStructuralTypeName(name: string): boolean {
    return name === "Family" || name === "Self" || name === "Any" || name === "Nothing"
}

/** Validate one `data` body item. */
function validateBodyItem(
    decl: DataDecl,
    item: DataBodyItem,
    table: DeclarationTable,
    errors: ResolutionError[],
    inverses: Map<string, string>,
): void {
    switch (item.kind) {
        case "variantDecl":
            for (const field of item.fields) {
                const context = `field "${field.name}" of "${item.name}"`
                requireOpenFieldType(field.type, decl.name, context, errors)
                validateType(field.type, context, table, errors)
            }
            return
        case "foldDecl":
            validateFold(decl, item, table, errors)
            return
        case "unfoldDecl":
            validateUnfold(decl, item, table, errors)
            return
        case "mapDecl": {
            // A map is an operation, so its contract clauses follow the fold's
            // rules — the same four kinds, the same order, one of each, and the
            // same scope for a clause body (`elaboration.md` §5).
            if (item.spec !== undefined) {
                validateSpec(
                    item.spec,
                    `map "${item.name}"`,
                    "map",
                    decl.name,
                    item.name,
                    table,
                    errors,
                )
            }
            validateContractClauses(
                item.contractClauses,
                `map ${item.name}`,
                declaresInParameter(item),
                table,
                errors,
                {
                    owner: "clause",
                    schemes: declaredSchemes(item.spec),
                    declared: new Set(),
                    carrier: decl.name,
                },
            )
            // A transform's key names the field it rewrites, so it must be a field
            // the declaring type actually has. A key that matches no field would
            // describe nothing while the declaration still read as if it did.
            const declaredFields = new Set(
                table.types.get(decl.name)?.variants.flatMap(
                    (variant) => variant.fields.map((field) => field.name),
                ) ?? [],
            )
            const transformKeys = new Set<string>()
            for (const transform of item.transforms) {
                if (!declaredFields.has(transform.field)) {
                    errors.push({
                        reason: "unknown-field",
                        message: `\`map ${item.name}\` transforms "${transform.field}", which no ` +
                            `variant of "${decl.name}" declares — a transform names one of the ` +
                            `type's fields, or the name has nothing to rewrite`,
                    })
                }
                declareBinding(
                    transform.field,
                    transformKeys,
                    "duplicate-transform",
                    `\`map ${item.name}\` transforms the field "${transform.field}" more ` +
                        `than once — each transform names one field, so the second ` +
                        `would replace the first`,
                    errors,
                )
                rejectReservedBinding(
                    transform.param,
                    `a transform of \`map ${item.name}\``,
                    errors,
                )
                // A transform's scope is its own parameter plus, when the map
                // declares one, `in` — the extra argument the declaration says
                // the transform takes. Reading `in` without it is an
                // `unknown-operation` naming the missing key.
                // A map transform has no head, so its `in:` argument is not
                // declared the way an arm's is: the spec record's `in:` key IS
                // the declaration (`surface-grammar.md` §4.3), and the body
                // reads it as `@in`. Its own parameter is an author name, so it
                // enters the scope bare.
                validateExpression(
                    transform.body,
                    table,
                    errors,
                    declaresInParameter(item)
                        ? new Set([transform.param, "in"])
                        : new Set([transform.param]),
                    {
                        owner: "map-transform",
                        schemes: NO_CONTEXT.schemes,
                        declared: new Set(),
                        carrier: decl.name,
                    },
                )
            }
            // `inverse: #f` is a pairing claim (laws.ts's `inverse` kind,
            // `lc.md` §7.2): the named operation must exist, and two maps may not
            // claim the same partner — the pair is what the round trip is stated
            // over, so a second claimant leaves which pair is meant ambiguous.
            //
            // A **mutual** claim is accepted: `a` saying `inverse: #b` and `b`
            // saying `inverse: #a` states one pair, and the keys differ so the
            // uniqueness rule is not the one that applies.
            const inverse = item.spec?.entries.find((e) => e.key === "inverse")
            if (inverse !== undefined) {
                if (inverse.kind !== "ref") {
                    errors.push({
                        reason: "unknown-operation",
                        message: `\`map ${item.name}\` declares \`inverse:\` without a ` +
                            `\`#name\` — an inverse names the operation it pairs with, ` +
                            `and a call is not a reference`,
                    })
                } else if (!table.operations.has(inverse.name)) {
                    errors.push({
                        reason: "unknown-operation",
                        message: `\`map ${item.name}\` declares \`inverse: #${inverse.name}\`, ` +
                            `which no type declares — an inverse names an operation`,
                    })
                } else if (inverses.has(inverse.name)) {
                    errors.push({
                        reason: "duplicate-inverse",
                        message:
                            `\`map ${item.name}\` declares \`inverse: #${inverse.name}\`, but ` +
                            `\`${inverse.name}\` is already the inverse of ` +
                            `\`${inverses.get(inverse.name)}\` — inverses pair one-to-one`,
                    })
                } else {
                    inverses.set(inverse.name, item.name)
                }
            }
            return
        }
        case "mergeDecl":
            validateMerge(decl, item, table, errors)
            return
        case "scanDecl":
            validateScan(decl, item, table, errors)
            return
    }
}

/**
 * Validate a composed operation: its stages exist, compose, and its name's case
 * follows from them.
 *
 * A merge's semantics are its stages, in order — the first consumes the receiver
 * and each later stage consumes its predecessor's result — so the declaration is
 * answerable from the table alone. Three things are checked:
 *
 * - **Every stage is a declared operation.** A reference names an operation; a
 *   name nothing declares describes nothing.
 * - **A composition has at most one `unfold` and at most one `fold`.** That is
 *   not a typing fact: a second fold would type (each rebuilds the carrier), but
 *   a merge consumes the structure once, so a pipeline with two says nothing one
 *   fold with composed arms cannot. Maps are unbounded because composing them
 *   narrows work rather than repeating it.
 * - **The name's case follows from the FIRST stage.** A merge beginning with an
 *   `unfold` takes a seed, so it is a **static constructor** and must be
 *   PascalCase; anything else is reached through an instance and must be
 *   camelCase. The case is a reader's only signal for which spelling reaches it,
 *   so a wrong case names the remedy rather than being accepted silently.
 */
function validateMerge(
    _decl: DataDecl,
    merge: MergeDecl,
    table: DeclarationTable,
    errors: ResolutionError[],
): void {
    for (const stage of merge.stages) {
        if (!table.operations.has(stage)) {
            errors.push({
                reason: "unknown-operation",
                message: `\`merge ${merge.name}\` composes \`#${stage}\`, which no type ` +
                    `declares — a stage is a reference to an operation, and a merge ` +
                    `has no body of its own`,
            })
        }
    }

    const unfolds = merge.stages.filter(
        (stage) => operationKindOf(stage, table) === "unfold",
    )
    if (unfolds.length > 1) {
        errors.push({
            reason: "invalid-composition",
            message: `\`merge ${merge.name}\` composes ${unfolds.length} unfolds ` +
                `(${unfolds.map((s) => `#${s}`).join(", ")}) — only one stage may ` +
                `generate a structure`,
        })
    }

    // At most one fold, with **no exception**. The prototype collapses adjacent
    // Horner-fusable pairs before this check so a `distributive:` claim does not
    // trip it, but a Horner claim needs a **binary** inner fold and the outer one
    // is consumed as the pair's second stage, so the emitted composition would
    // take an arity the declaration does not have. A merge consumes the structure
    // once; two folds that both consume it say nothing one fold with composed
    // arms cannot (`overview.md` §12.134).
    const folds = merge.stages.filter(
        (stage) => operationKindOf(stage, table) === "fold",
    )
    if (folds.length > 1) {
        errors.push({
            reason: "invalid-composition",
            message: `\`merge ${merge.name}\` composes ${folds.length} folds ` +
                `(${folds.map((s) => `#${s}`).join(", ")}) — a merge consumes the ` +
                `structure once, so only one stage may be a fold`,
        })
    }

    // A stage-0 unfold takes the seed, so the whole composition is a static
    // construction; any other shape is reached through an instance.
    const first = merge.stages[0]
    const hylomorphic = first !== undefined &&
        operationKindOf(first, table) === "unfold"
    const isPascal = /^[A-Z]/.test(merge.name)
    if (hylomorphic && !isPascal) {
        errors.push({
            reason: "operation-case",
            message: `\`merge ${merge.name}\` begins with the unfold \`#${first}\`, ` +
                `so it takes a seed and is constructed rather than sent — spell ` +
                `it \`${upperFirst(merge.name)}\``,
        })
    } else if (!hylomorphic && isPascal) {
        errors.push({
            reason: "operation-case",
            message: `\`merge ${merge.name}\` begins with \`#${first ?? ""}\`, so it ` +
                `is reached through an instance rather than constructed — spell it ` +
                `\`${lowerFirst(merge.name)}\``,
        })
    }
}

/**
 * Validate a scan: its target is a declared **getter** on the same type.
 *
 * A scan applies an existing fold at every subterm, so the fold has to exist and
 * has to be reachable without an argument. A target taking `in:` would need a
 * value at every inner node, which nobody has decided, so it is rejected rather
 * than given a guessed rule (`overview.md` §12.134).
 */
function validateScan(
    decl: DataDecl,
    scan: ScanDecl,
    table: DeclarationTable,
    errors: ResolutionError[],
): void {
    if (!table.operations.has(scan.target)) {
        errors.push({
            reason: "unknown-operation",
            message: `\`scan ${scan.name}\` names \`#${scan.target}\`, which no type ` +
                `declares — a scan applies a declared fold at every subterm`,
        })
        return
    }
    const target = table.types.get(decl.name)?.folds.find(
        (fold) => fold.name === scan.target,
    )
    if (target === undefined) {
        errors.push({
            reason: "unknown-operation",
            message: `\`scan ${scan.name}\` names \`#${scan.target}\`, which ` +
                `"${decl.name}" does not declare — a scan applies one of its own ` +
                `type's folds`,
        })
        return
    }
    if (declaresInParameter(target)) {
        errors.push({
            reason: "scan-target",
            message: `\`scan ${scan.name}\` names \`#${scan.target}\`, which declares ` +
                `\`in:\` — a scan installs as a getter, so its target must take ` +
                `the receiver alone`,
        })
    }
}

/** The kind of operation a name denotes, when a type declares one of that name. */
function operationKindOf(
    name: string,
    table: DeclarationTable,
): "fold" | "map" | "merge" | "scan" | "unfold" | undefined {
    for (const type of table.types.values()) {
        if (type.folds.some((fold) => fold.name === name)) return "fold"
        if (type.maps.some((map) => map.name === name)) return "map"
        if (type.merges.some((merge) => merge.name === name)) return "merge"
        if (type.scans.some((scan) => scan.name === name)) return "scan"
        // An unfold is a stage like any other. Omitting it would make the sharpest
        // composition unspellable — a merge exists to fuse an unfold with a fold
        // (`overview.md:599`'s `merge Total <#From, #sum>`), and that is the one
        // shape a merge is *for*.
        if (type.unfolds.some((unfold) => unfold.name === name)) return "unfold"
    }
    return undefined
}

function upperFirst(name: string): string {
    return name.length === 0 ? name : name[0]!.toUpperCase() + name.slice(1)
}

function lowerFirst(name: string): string {
    return name.length === 0 ? name : name[0]!.toLowerCase() + name.slice(1)
}

/**
 * An unfold's name is `PascalCase`, because an unfold is constructed.
 *
 * It takes a seed and **builds** its result, so it is reached as a construction
 * rather than sent to an existing value — the same construction/instance split
 * `merge`'s `operation-case` draws for a stage-0 unfold, and the two rules are one
 * rule read at two sites.
 *
 * The grammar admits either casing precisely so this can report it: a wrong
 * spelling is a mistake with an obvious remedy, and rejecting it at the lexeme
 * would be `forest=0` with no diagnostic — a silent failure dressed as a parse
 * error.
 */
function requirePascalName(name: string, errors: ResolutionError[]): void {
    if (/^[A-Z]/.test(name)) return
    errors.push({
        reason: "operation-case",
        message: `\`unfold ${name}\` is a construction, so it is named the way a type is ` +
            `— spell it \`${upperFirst(name)}\``,
    })
}

/**
 * Validate a data unfold: its spec, its contract clauses, and its arms.
 *
 * **The arms are keyed by the SEED's variants, and that is what makes the
 * construct total at compile time.** A seed is always one of its type's variants,
 * so one arm per seed variant covers every seed by construction — there is no
 * premise about which arm applies, because the seed's own shape decides it and the
 * checker has the finite variant set in hand. Exhaustiveness is therefore a set
 * comparison over a declared list, not a question about an expression's value.
 *
 * This is the property a `Bool` **guard** cannot have. A guard is arbitrary, so
 * "some arm applies to every seed" is undecidable: a wrong comparison, or two
 * guards that are both false, type-checks and then strands the value at run time.
 * Keying on the seed removes the guard entirely — the variant that selected the arm
 * is the condition, so nothing in the arm can disagree with it.
 *
 * A seed with **no variants** — a pattern carrier such as `Int`, or a missing
 * `in:` — has no case split to key on, so it is rejected at the signature rather
 * than accepted as a declaration whose partiality nothing could detect.
 *
 * The result carrier is the declaring type and is unwritable — see `UnfoldDecl`
 * for why `out:` was removed rather than fixed. That is what makes this rule
 * (`lc.md` §5.4's `T-Unfold, data`) a different judgement from a `behavior`'s
 * observation-keyed unfold rather than a variant of it.
 */
function validateUnfold(
    decl: DataDecl,
    unfold: UnfoldDecl,
    table: DeclarationTable,
    errors: ResolutionError[],
): void {
    requirePascalName(unfold.name, errors)
    if (unfold.spec !== undefined) {
        validateSpec(
            unfold.spec,
            `unfold "${unfold.name}"`,
            "fold",
            decl.name,
            unfold.name,
            table,
            errors,
        )
        rejectUnfoldOut(unfold, decl, errors)
    }

    const resolved = table.types.get(decl.name)
    const declaresIn = declaresInParameter(unfold)
    validateContractClauses(
        unfold.contractClauses,
        `unfold ${unfold.name}`,
        declaresIn,
        table,
        errors,
        {
            owner: "clause",
            schemes: declaredSchemes(unfold.spec),
            declared: new Set(),
            carrier: decl.name,
        },
    )

    if (resolved === undefined) return
    const seed = seedVariants(unfold, table)
    if (seed === undefined) {
        // Three real cases, each with its own remedy. Without a variant-bearing
        // seed there is no finite set to be exhaustive over, so the construct
        // could not be total — and saying only "needs a seed" would leave the
        // author guessing which of the three they wrote.
        if (declaresIn) {
            const named = unfold.spec?.entries.find((e) => e.key === "in")
            const seedName = named?.kind === "type" ? named.type.name : "that type"
            const known = named?.kind === "type" && table.types.has(named.type.name)
            errors.push(
                known
                    ? {
                        reason: "invalid-composition",
                        message: `\`unfold ${unfold.name}\` seeds from "${seedName}", which ` +
                            `declares no variants — an unfold's arms are keyed by the seed's ` +
                            `variants, so a seed with no case split has no finite arm set ` +
                            `and the construct could not be shown total`,
                    }
                    : {
                        reason: "unknown-type",
                        message: `\`unfold ${unfold.name}\` seeds from "${seedName}", which is ` +
                            `not a declared type — a seed must be a data type whose ` +
                            `variants can key the arms`,
                    },
            )
        } else {
            // **A seedless unfold is rejected, and the reason is the calculus.**
            // `lc.md` §2.2's term grammar is `unfold [T] s {oⱼ → gⱼ}` — a seed
            // is part of the form — and §5.4's `T-Unfold`/`T-Unfold-Data` both
            // premise `Γ ⊢ s : Σ`. There is no seedless rule, so a term without
            // one has no type and no step. `elaboration.md` §3.1 described the
            // shape as a constant constructor; that description was of a construct
            // this calculus does not have, and it is corrected rather than
            // implemented. Reported here so the surface cannot emit a term the core
            // cannot read — the accept-and-drop class this milestone exists to
            // remove.
            errors.push({
                reason: "invalid-composition",
                message: `\`unfold ${unfold.name}\` declares no \`in:\` — an unfold ` +
                    `takes a seed (\`lc.md\` §2.2's \`unfold [T] s {…}\`), and ` +
                    `T-Unfold-Data premises one, so there is no seedless form to ` +
                    `emit; declare the seed the constant is built from`,
            })
        }
        return
    }

    // **Exhaustiveness over the seed's variants, and nothing else.** A seed always
    // *is* one of its type's variants, so one arm per variant is total by
    // construction — no expression decides anything, and there is no premise left
    // for a checker to discharge at run time.
    const seen = new Set<string>()
    for (const arm of unfold.arms) {
        const variantName = arm.head.variant
        if (variantName === undefined) {
            errors.push({
                reason: "wildcard-arm",
                message: `\`unfold ${unfold.name}\` uses a wildcard arm — an unfold arm must ` +
                    `name the seed variant it handles, because the payload is typed ` +
                    `against that variant's fields`,
            })
            continue
        }
        const variant = seed.find((v) => v.name === variantName)
        if (variant === undefined) {
            errors.push({
                reason: "unknown-variant",
                message: `\`unfold ${unfold.name}\` has an arm for "${variantName}", which ` +
                    `the seed type declares no variant of`,
            })
            continue
        }
        declareBinding(
            variantName,
            seen,
            "duplicate-arm",
            `\`unfold ${unfold.name}\` declares an arm for "${variantName}" more than ` +
                `once — one arm per seed variant, so the second handles a seed the ` +
                `first already answered`,
            errors,
        )
        // The head binds the **seed** variant's fields, flat: one binder per field,
        // in declaration order, with `:name` claiming the field is also named
        // `name`. It is not a nested pattern — `Slice remaining: (Succ ...)` does
        // not parse — so a variant's inner shape cannot be destructured here.
        validateArmBindings(unfold, variant, { head: arm.head } as CaseArm, errors)
        validateUnfoldArm(decl, unfold, arm, declaresIn, table, errors)
    }

    for (const variant of seed) {
        if (!seen.has(variant.name)) {
            errors.push({
                reason: "incomplete-arms",
                message: `\`unfold ${unfold.name}\` has no arm for the seed variant ` +
                    `"${variant.name}" — every seed variant needs one, or a seed of ` +
                    `that shape has no result and the declaration is not total`,
            })
        }
    }
}

/**
 * The variants an unfold's arms are keyed by: the seed type's own.
 *
 * `undefined` when there is no seed type to read them from — no `in:`, or an `in:`
 * whose entry is not a type. **Both are the only cases that reach here**, which is
 * narrower than "a seed with no variants": a pattern carrier such as `Int` creates
 * no `table.types` entry at all (`grammar.ts` lists pattern members as
 * unimplemented), and `Family` in `in:` is already rejected as `unknown-type` by
 * `validateSpec` before this runs. So the branch below reports *no usable seed*,
 * and the "no variants" reading is not a state the checker can produce.
 */
function seedVariants(
    unfold: UnfoldDecl,
    table: DeclarationTable,
): readonly ResolvedVariant[] | undefined {
    const entry = unfold.spec?.entries.find((e) => e.key === "in")
    if (entry === undefined || entry.kind !== "type") return undefined
    const seedType = table.types.get(entry.type.name)
    if (seedType === undefined) return undefined
    return seedType.variants
}

/**
 * A data unfold has no `out:`, and writing one is an error rather than a no-op.
 *
 * The result is the declaring type — there is nothing to choose — so the only
 * spelling an `out:` could take is `Family`, which `prelude.md` §3 bans from a
 * result because no value is `<: Family`. Accepting it would leave a declaration
 * asserting that every arm returns something nobody can hold, and silently
 * ignoring it would leave the author believing they had chosen something. Naming
 * the reason is the only useful response.
 */
function rejectUnfoldOut(
    unfold: UnfoldDecl,
    decl: DataDecl,
    errors: ResolutionError[],
): void {
    if (unfold.spec?.entries.some((e) => e.key === "out") !== true) return
    errors.push({
        reason: "invalid-field-type",
        message: `\`unfold ${unfold.name}\` declares \`out:\`, but a data unfold ` +
            `builds "${decl.name}" itself — its result is the declaring type, so ` +
            `there is nothing to name and no \`out:\` to write`,
    })
}

/**
 * Resolve an unfold arm's guard and payload as expressions.
 *
 * An arm's scope is its own head plus `in` when the declaration takes a seed.
 * `self` is *not* in scope: in a `data` unfold the arms build the value rather
 * than observe it, so there is no constructed value to name — that is the codata
 * unfold's binding, and the two are different constructs (`lc.md` §5.4).
 *
 * The payload is the arm's only expression. There is no guard to walk, which is
 * what leaves nothing in an arm whose value could disagree with the seed variant
 * that selected it.
 */
function validateUnfoldArm(
    decl: DataDecl,
    unfold: UnfoldDecl,
    arm: UnfoldArm,
    declaresIn: boolean,
    table: DeclarationTable,
    errors: ResolutionError[],
): void {
    const scope = new Set<string>(arm.head.bindings.map((b) => b.name.text))
    if (declaresIn) scope.add("in")
    const context: ReferenceContext = {
        owner: "fold-arm",
        schemes: declaredSchemes(unfold.spec),
        declared: new Set(),
        carrier: decl.name,
    }
    validateExpression(arm.payload, table, errors, scope, context)
}

/**
 * Validate a fold: its spec's types, its contract clauses, and its arms.
 *
 * An arm head binds exactly the variant's fields. The fold's `in:` parameter is
 * not one of them: it is machinery-supplied and read from the body as `in`
 * (`surface-grammar.md` §4.1). That is why the core's handler list and the arm
 * head agree on the field count — `E-Fold` walks `variant.fields` (`lc.md` §3.1)
 * and the head names no more than that. `self` is *not* in the same position: the
 * core binds it only for an unfold generator, so a fold arm reading it names
 * nothing.
 */
function validateFold(
    decl: DataDecl,
    fold: FoldDecl,
    table: DeclarationTable,
    errors: ResolutionError[],
): void {
    if (fold.spec !== undefined) {
        validateSpec(
            fold.spec,
            `fold "${fold.name}"`,
            "fold",
            decl.name,
            fold.name,
            table,
            errors,
        )
    }
    const resolved = table.types.get(decl.name)
    const declaresIn = declaresInParameter(fold)

    // A clause body is an expression like any other, so a constructor may appear
    // in it and must be resolved there. Its scope is the head it wrote — `demands
    // self old p -> …` binds `self`, `old` and `p` — plus `in` when the fold
    // declares one, which is machinery-supplied rather than written. A clause's
    // `self` is the declaration's receiver, not a fold arm's subterm, so the body
    // kind is `other`.
    validateContractClauses(
        fold.contractClauses,
        `fold ${fold.name}`,
        declaresIn,
        table,
        errors,
        {
            owner: "clause",
            schemes: declaredSchemes(fold.spec),
            declared: new Set(),
            carrier: decl.name,
        },
    )

    // One arm per variant. The core's handler list is a dispatch table keyed by
    // constructor (`lc.md` §3.1: `E-Fold` selects exactly one handler), and arm
    // order carries no meaning (`elaboration.md` §10: arms are "a total function
    // from variants"). A second arm for one variant turns that into a
    // first-match chain, so the first arm wins and the rest are unreachable dead
    // code — silently, since `T-Fold` still types them.
    const armVariants = new Set<string>()
    for (const arm of fold.arms) {
        const variant = arm.head.variant
        // `_` is the wildcard, reported as `wildcard-arm`; it names no variant.
        // An undeclared name is `unknown-variant` and is not added, so one
        // mistake yields one diagnostic.
        if (
            variant !== undefined &&
            resolved !== undefined &&
            variantsInLineage(resolved, table.types).some((v) => v.name === variant)
        ) {
            declareBinding(
                variant,
                armVariants,
                "duplicate-arm",
                `\`fold ${fold.name}\` has more than one arm for "${variant}" — an arm is a ` +
                    `dispatch-table entry keyed by its variant, so the second is ` +
                    `unreachable and would only be visible as dead code`,
                errors,
            )
        }
        validateArm(decl, fold, arm, resolved, declaresIn, table, errors)
    }
}

/**
 * Whether a fold declares an `in:` parameter, which is what puts `in` in scope
 * in its bodies.
 *
 * A fold without one has no `in` to read, so naming it there is an error rather
 * than a reference to nothing.
 */
function declaresInParameter(
    decl: FoldDecl | MapDecl | UnfoldDecl,
): boolean {
    return decl.spec?.entries.some((entry) => entry.key === "in") ?? false
}

/**
 * The order the clause kinds are written in, which is the order the machinery
 * runs them (`elaboration.md` §5.5: demands, then the body or its rescue, then
 * ensures).
 *
 * A fixed order makes the block readable as that execution trace. It also
 * removes a reading the language cannot mean: an `ensures` written above a
 * `demands` looks like it applies first, and nothing in the semantics would
 * agree.
 *
 * `invariant` is not here because it is not an operation clause: an invariant
 * describes the instance, so it is declared once at the declaration level and
 * runs around every operation (`elaboration.md` §5.4).
 */
const CLAUSE_ORDER: readonly ContractClause["kind"][] = [
    "demands",
    "rescue",
    "ensures",
]

/**
 * The arguments each clause kind's body is applied to, in the order the
 * machinery passes them (`elaboration.md` §5.1–§5.3).
 *
 * A clause head is a **pattern over that argument list**, so these are the only
 * names it may write, one per position, and it writes exactly as many as there
 * are. Anything else is a name with no argument behind it — which is what made
 * an arbitrary head silently bind nothing.
 *
 * The operation's own `in:` argument is the last parameter of every kind
 * (`elaboration.md` §5.2 applies the body to `(self, old, result, val)`), appended by
 * `clauseSlots` when the declaration has one. `rescue`'s `retry` is not one of
 * these: it is not an argument but the closure the handler returns, and it
 * stays last so the extra argument reads in the same position as it does
 * elsewhere.
 */
const CLAUSE_SLOTS: Readonly<Record<ContractClause["kind"], readonly string[]>> = {
    demands: ["self"],
    ensures: ["self", "old", "result"],
    rescue: ["self", "err", "retry"],
}

/**
 * The slots a clause of this kind must bind, in order.
 *
 * `in` is appended after the pinned names when the operation declares `in:`,
 * except for `rescue`, where `retry` stays last: a handler that returns names
 * its recovery path, and that name belongs where the body's result is.
 */
function clauseSlots(
    kind: ContractClause["kind"],
    declaresIn: boolean,
): readonly string[] {
    const pinned = CLAUSE_SLOTS[kind]
    if (!declaresIn) return pinned
    if (kind === "rescue") return [pinned[0], pinned[1], "in", pinned[2]]
    return [...pinned, "in"]
}

/**
 * Check a clause head against its kind's slots: the count, then the names.
 *
 * The count is exact, because a head one short leaves a slot unnamed and one
 * over names an argument nothing passes.
 *
 * The names are compared as a **set**, not positionally. A slot name is the
 * machinery's, so it identifies its argument wherever it is written — `old` is
 * the pre-call snapshot in any position — which makes name→argument a total
 * function that never consults order. Requiring a canonical order would report
 * a permutation as an error while meaning the same clause, and it would report
 * it twice (once per misplaced name) for a single harmless reordering. What IS
 * reported is a name that is no slot at all, and a slot no name covers: those
 * are the two ways a head can fail to denote the argument list.
 *
 * `_` is exempt from the name half: it discards the slot **in its own
 * position**, exactly as an arm head's `_` discards a field. It carries no name
 * to identify a slot by, so it covers the slot it sits at and nothing else —
 * `ensures _ _ result` discards both the receiver and the snapshot.
 */
function requireClauseHead(
    clause: ContractClause,
    slots: readonly string[],
    label: string,
    errors: ResolutionError[],
): void {
    const wrote = clause.bindings.length
    if (wrote !== slots.length) {
        errors.push({
            reason: "clause-arity",
            message: `the \`${clause.kind}\` clause of \`${label}\` binds ${wrote} ` +
                `${wrote === 1 ? "name" : "names"} where the machinery passes ` +
                `${slots.length} — a clause head is the argument list its body is ` +
                `applied to, so it writes ${slotsText(slots)}${
                    wrote < slots.length ? ", naming `_` for any it does not use" : ""
                }`,
        })
        // A wrong count leaves slots unaccounted for, so the name check has no
        // honest set to compare against.
        return
    }
    const bound = new Set(
        clause.bindings.filter((b) => b.name.text !== "_").map((b) => b.name.text),
    )
    const unknown = [...bound].filter((name) => !slots.includes(name))
    // `_` discards the slot **in its own position**, so it covers that slot
    // without naming it: it is the way to say "this argument exists and I do not
    // read it", and it carries no name to identify a slot by.
    const covered = new Set<string>()
    for (const [position, binding] of clause.bindings.entries()) {
        const slot = slots[position]
        if (binding.name.text === "_") {
            if (slot !== undefined) covered.add(slot)
            continue
        }
        covered.add(binding.name.text)
    }
    const uncovered = slots.filter((slot) => !covered.has(slot))
    if (unknown.length === 0 && uncovered.length === 0) return

    const problems = [
        ...unknown.map((name) => `"${name}" names no argument the machinery passes`),
        ...uncovered.map((slot) => `"${slot}" is a passed argument the head does not name`),
    ]
    errors.push({
        reason: "clause-name",
        message: `the \`${clause.kind}\` clause of \`${label}\` binds ` +
            `${problems.join("; ")} — a clause head binds each argument by the name ` +
            `the machinery gives it (${slotsText(slots)}), or \`_\` to discard it`,
    })
}

/** `self`, `self and old`, `self, old and result` — a slot list in prose. */
function slotsText(slots: readonly string[]): string {
    if (slots.length === 1) return `\`${slots[0] as string}\``
    const last = slots[slots.length - 1] as string
    return `${slots.slice(0, -1).map((s) => `\`${s}\``).join(", ")} and \`${last}\``
}

/**
 * Validate an operation's contract clauses: each body walked in the scope a
 * clause has, and the block in `CLAUSE_ORDER`.
 *
 * Shared by a fold and a map because a clause is a property of the operation, not
 * of the case arm or transform beneath it (`elaboration.md` §5). `label` names
 * the declaration in every message, so a diagnostic says `fold size` or `map
 * bump` rather than guessing.
 *
 * **A kind may repeat, and repeats conjoin — except `rescue`, which is one
 * handler.** Several `demands` are clauses of one precondition: Design by
 * Contract composes them with `and`, and `ensures`/`invariant` are AND-composed
 * the same way (`elaboration.md` §5). A rescue is not a condition but a handler,
 * so there is nothing to conjoin: two of them would be two candidates for the
 * same failure with no rule saying which runs, and a runtime that stores one
 * handler per operation would keep the last and drop the rest silently. Recovery
 * alternatives live *inside* one handler — a retry budget is a declaration on
 * it, not a second handler beside it — so a second `rescue` adds nothing and is
 * reported.
 */
function validateContractClauses(
    clauses: readonly ContractClause[],
    label: string,
    declaresIn: boolean,
    table: DeclarationTable,
    errors: ResolutionError[],
    context: ReferenceContext = NO_CONTEXT,
): void {
    let previous = -1
    let rescueSeen = false
    for (const clause of clauses) {
        // The kinds have a fixed order, because their bodies run in it. A
        // repeated kind is in order by construction — it sits with its own
        // group — so the check compares the kind's position, not the clause's.
        const position = CLAUSE_ORDER.indexOf(clause.kind)
        if (position < previous) {
            errors.push({
                reason: "out-of-order-clause",
                message: `\`${label}\` writes \`${clause.kind}\` after ` +
                    `${
                        CLAUSE_ORDER.slice(position + 1, previous + 1).join(" and ")
                    } — the clauses are written in the order they run ` +
                    `(${CLAUSE_ORDER.join(", ")}), so the block reads as the ` +
                    `operation's execution`,
            })
        }
        previous = Math.max(previous, position)
        // The one kind a repeat cannot conjoin, for the reason in the docblock.
        if (clause.kind === "rescue") {
            if (rescueSeen) {
                errors.push({
                    reason: "duplicate-rescue",
                    message: `\`${label}\` declares \`rescue\` more than once — a rescue is a ` +
                        `single handler for a failure, not a condition to conjoin, so a ` +
                        `second would be unreachable. State the alternatives inside one ` +
                        `handler, since a retry budget belongs to it`,
                })
            }
            rescueSeen = true
        }
        validateContractClause(clause, label, declaresIn, table, errors, context)
    }
}

/**
 * Validate one clause: its head's names, then its body.
 */
function validateContractClause(
    clause: ContractClause,
    label: string,
    declaresIn: boolean,
    table: DeclarationTable,
    errors: ResolutionError[],
    context: ReferenceContext = NO_CONTEXT,
): void {
    const slots = clauseSlots(clause.kind, declaresIn)
    requireClauseHead(clause, slots, label, errors)
    // The head IS the scope: a clause name denotes the argument the machinery
    // passes in that position and nothing is ambient, so `self` is readable
    // exactly when the head wrote it.
    const scope = new Set(
        clause.bindings.filter((b) => b.name.text !== "_").map((b) => b.name.text),
    )
    const clauseBindings = new Set<string>()
    for (const binding of clause.bindings) {
        if (binding.name.text === "_") continue
        declareBinding(
            binding.name.text,
            clauseBindings,
            "duplicate-binding",
            `the \`${clause.kind}\` clause of \`${label}\` binds "${binding}" more ` +
                `than once — a clause head binds one name per parameter, so the ` +
                `second would shadow the first`,
            errors,
        )
        rejectReservedBinding(
            binding.name.text,
            `the \`${clause.kind}\` clause of \`${label}\``,
            errors,
        )
    }
    validateExpression(clause.body, table, errors, scope, {
        owner: "clause",
        schemes: context.schemes,
        declared: new Set(),
        carrier: context.carrier,
    })
}

/**
 * Validate one case arm: its head against the variant set, and its body's
 * constructor references.
 */
function validateArm(
    decl: DataDecl,
    fold: FoldDecl,
    arm: CaseArm,
    resolved: ResolvedData | undefined,
    declaresIn: boolean,
    table: DeclarationTable,
    errors: ResolutionError[],
): void {
    // An arm's scope is its own head, plus `in` when the fold declares the
    // parameter. `self` is deliberately absent: a fold arm has no codata value to
    // name (`rejectUnintroducedReference`), unlike an unfold generator. Another
    // arm's bindings are NOT in scope — each arm is a separate clause.
    const scope = new Set(arm.head.bindings.map((b) => b.name.text))
    if (declaresIn) scope.add("in")
    // The prefixed reads are only meaningful in the scheme their fold declares,
    // which the fold's own spec record states (`surface-grammar.md` §2.9).
    const context: ReferenceContext = {
        owner: "fold-arm",
        schemes: declaredSchemes(fold.spec),
        declared: declaredReads(arm),
        carrier: decl.name,
    }

    if (arm.head.variant === undefined) {
        // `_` is the wildcard arm: one body covering every variant this fold has
        // not named. It is the surface's spelling of exhaustiveness over an open
        // variant set (`surface-syntax.md` §4.1), which is exactly what comb
        // inheritance creates.
        //
        // The core has no open-wildcard handler, so the expansion is the
        // **elaboration's**: it has the fold's variant set in hand and emits one
        // handler per uncovered variant. That placement is what makes the
        // semantics stable — a subtype added later gets its own `_` expansion
        // from its own fold, rather than silently changing what this one means.
        //
        // One arm, one body, so the body is resolved once. The head binds
        // nothing: a wildcard has no variant, so it has no fields to destructure
        // (`surface-grammar.md` §4.2 — the arm's scope is the head it wrote).
        if (arm.head.bindings.length > 0) {
            errors.push({
                reason: "arity-mismatch",
                message: `the wildcard arm \`_\` in \`fold ${fold.name}\` binds ` +
                    `${arm.head.bindings.length} name(s), but a wildcard matches variants with ` +
                    `different field lists and so binds none — name the variant whose fields ` +
                    `the body reads`,
            })
        }
        validateExpression(arm.body, table, errors, scope, context)
        return
    }

    // The variant may be inherited: comb inheritance makes the child's member
    // set the parent's plus its own, and `elaboration.md` §7 dispatches an
    // inherited variant to the parent's handler. Searching the lineage is what
    // lets a child's fold name it — searching `resolved.variants` alone would
    // reject the first arm an author writes after `data D <: B`.
    const variant = resolved === undefined
        ? undefined
        : variantsInLineage(resolved, table.types).find((v) => v.name === arm.head.variant)
    if (variant === undefined) {
        errors.push({
            reason: "unknown-variant",
            message: `"${decl.name}" has no variant "${arm.head.variant}" — a fold arm must ` +
                `name one of its type's variants`,
        })
    }
    if (variant !== undefined) {
        validateArmBindings(fold, variant, arm, errors)
    }

    validateExpression(arm.body, table, errors, scope, context)
}

/**
 * An arm head binds exactly as many names as the variant has fields.
 *
 * The count is exact, not a minimum. Too few leaves a field unnamed; too many
 * names a slot the emitted handler does not have, which the emitter would
 * silently drop — the failure mode that made a two-parameter fold elaborate to
 * a one-parameter definition.
 *
 * The **names** are the author's, chosen freely: a binder is written `:name`,
 * and the marker says the name belongs to nobody else. Position alone ties the
 * `i`th binder to the `i`th field, which is sound rather than lossy — the
 * emitter builds the handler from the same binders the typing read (both call
 * `armBinderNames`), so no two rules can disagree about which slot a name
 * denotes. A head that reorders its binders therefore computes something else,
 * visibly, instead of contradicting a name it was required to spell.
 *
 * `_` is exempt from the duplicate rule at any position. It is the discard
 * token, not a name (`surface-grammar.md` §2.2): it binds nothing, so it can be
 * written more than once and read nowhere, and the slot it leaves is the
 * emitter's to spell from the declaration.
 */
function validateArmBindings(
    fold: FoldDecl | UnfoldDecl,
    variant: ResolvedVariant,
    arm: CaseArm,
    errors: ResolutionError[],
): void {
    // An **unfold** arm's head binds the SEED variant's fields, flat — one binder
    // per field, in declaration order — so the arity rule is the same one a fold's
    // arm has, one type over. It is not a nested pattern: a variant's *inner* shape
    // cannot be destructured, which is why a one-variant seed admits exactly one arm.
    // The payload then reads those bindings to build the declaring type's field list. This is what a target-keyed head could not check: it bound
    // the whole seed as one value, so the arity said nothing about the variant it
    // named.
    // A `@name` binding is a **machine parameter**, not a field, so the field
    // arity counts author bindings only: `Succ :pred @in` binds one field and a
    // parameter, and the parameter is not a second field.
    const fieldBindings = arm.head.bindings.filter((b) => b.name.space === "author")
    const bound = fieldBindings.length
    const fields = variant.fields.length
    if (bound !== fields) {
        errors.push({
            reason: "arity-mismatch",
            message: bound < fields
                ? `the arm for "${variant.name}" binds ${bound} name(s), but the variant has ` +
                    `${fields} field(s) — every field must be bound`
                : `the arm for "${variant.name}" binds ${bound} name(s), but the variant has ` +
                    `${fields} field(s) and \`${fold.kind === "unfoldDecl" ? "unfold" : "fold"}` +
                    ` ${fold.name}\` binds no extra argument — ` +
                    `the \`in:\` value is read from the body as \`in\``,
        })
        return
    }

    // **Every binding must land on a declared field.** The emitter matches a
    // binding's label to the variant's field names, so a label the variant does
    // not declare leaves a field uncovered and the body reading a name no
    // handler binds — which surfaces as one whole-definition `not-well-formed`
    // with no span unless it is reported here (§12.115).
    //
    // The shorthand makes the same claim as `label: name`, not a weaker one:
    // `:x` says field `x` exists. Renaming is `label: name` and nothing else,
    // which is why there is no positional fallback to appeal to.
    // Every field must be covered exactly once, and **the label is what covers
    // it** — the emitter matches `label` to the field's name, so a shorthand
    // whose name is not a field name covers nothing and the body then reads a
    // name no handler binds. That failure used to be invisible here and surfaced
    // at elaboration as one whole-definition `not-well-formed` with no span,
    // which is the defect class this pass exists to remove.
    for (const binding of fieldBindings) {
        // A bare `_` names no field, so it covers none by label: it discards the
        // field at the position it was written, which is the one place position
        // still means something (`label: _` is the form that names its field).
        if (binding.label === undefined && binding.name.text === "_") continue
        const label = binding.label ?? binding.name.text
        if (variant.fields.some((declared) => declared.name === label)) continue
        errors.push({
            reason: "unknown-field",
            message: `the arm for "${variant.name}" binds a field "${label}", which the variant ` +
                `does not declare — a binding names its field, and this one declares ` +
                `${variant.fields.map((f) => `\`${f.name}\``).join(", ")}`,
        })
    }

    // A `:`-marked binder introduces a name, so two of them in one head is the
    // same duplicate-introduction every other binding site rejects. It became
    // possible when the names stopped being the fields': field names are
    // distinct by construction, an author's need not be.
    const seen = new Set<string>()
    for (const binding of fieldBindings) {
        if (binding.name.text === "_") continue
        declareBinding(
            binding.name.text,
            seen,
            "duplicate-binding",
            `the arm for "${variant.name}" binds "${binding.name.text}" more than once — an arm head ` +
                `binds one name per field, so the second would shadow the first`,
            errors,
        )
        // A binder is now an author's name, so the machinery's names are
        // reachable here for the first time: `M :in` would shadow the fold's own
        // argument for the whole arm.
        rejectReservedBinding(binding.name.text, `the arm for "${variant.name}"`, errors)
    }
}

/**
 * Validate a spec record: every entry's key and value, the key's multiplicity,
 * and the claims it makes.
 *
 * `specRecord` is a keyword *list*, so nothing in the grammar stops a key
 * appearing twice, and `specType` reads the first match — the second would be
 * silently dropped. A repeated `in:` is the dangerous case: it *looks* like the
 * way to declare a second operand, resolves cleanly, and then elaborates to a
 * one-parameter operation. It is rejected here instead.
 *
 * **The key set is closed, and that one rule is what makes the record honest.**
 * `specEntryProd` dispatches on the key and unknown keys fall through to an
 * expression, so *any* name reaches the AST; without a check it is accepted and
 * dropped. A typo, an unread key and a misspelt law are therefore one defect
 * with no diagnostic between them (`overview.md` §12.35).
 */
function validateSpec(
    spec: SpecRecord,
    owner: string,
    ownerKind: "fold" | "map",
    carrier: string,
    selfName: string,
    table: DeclarationTable,
    errors: ResolutionError[],
): void {
    const seen = new Set<string>()
    const lawKinds = new Set<string>()
    for (const entry of spec.entries) {
        // The key comes first: an unknown key has no value whose shape anything
        // has agreed on, and reporting the duplicate *instead* would leave the
        // name unexplained — which is the defect the closure exists to fix.
        if (requireSpecKey(entry.key, owner, errors)) continue
        if (seen.has(entry.key)) {
            // A law key is a *claim*, so a repeat reads as two assertions rather
            // than as a typo, and `duplicate-law` says that; every other key is a
            // declaration whose second copy is simply dropped. One mistake keeps
            // one message either way.
            if (isClaimSpecKey(entry.key)) {
                errors.push({
                    reason: "duplicate-law",
                    message: `${owner} claims \`${entry.key}\` twice — one claim of a kind ` +
                        `states the axiom, and a second has no composition rule`,
                })
            } else {
                errors.push({
                    reason: "duplicate-spec-key",
                    message:
                        `${owner} declares "${entry.key}" more than once in its spec record — ` +
                        `each key may appear once, and a repeated one is silently dropped`,
                })
            }
            continue
        }
        seen.add(entry.key)

        // `inverse:` describes a `map`'s partner; a fold has no inverse
        // semantics, so the key would be recorded and never read.
        if (entry.key === "inverse" && ownerKind !== "map") {
            errors.push({
                reason: "unknown-spec-key",
                message:
                    `${owner} declares \`inverse:\`, which only a \`map\` takes — a fold has ` +
                    `no partner to pair with, and the key would be dropped without a word`,
            })
        }

        if (entry.kind === "type") {
            const context = `the "${entry.key}" of ${owner}`
            validateType(entry.type, context, table, errors)
        }
        // Every reference-taking key names an operation, and a bare occurrence
        // states no operand at all — so `aux` beside `para` is not a scheme
        // opt-in with an implied companion, it is a key whose value is missing.
        // `aux`'s operand is additionally the *companion* — a different operation
        // on the same carrier — which is a narrower judgement than naming any
        // declared operation, so that key keeps its own rule.
        if (entry.kind !== "ref" && isRefSpecKey(entry.key)) {
            errors.push({
                reason: "invalid-law",
                message: `${owner} declares \`${entry.key}\` with no value — it names an ` +
                    `operation, so write \`${entry.key}: #name\``,
            })
            continue
        }
        if (entry.kind === "ref" && entry.key === "aux") {
            requireCompanion(
                entry.name,
                `the \`aux:\` of ${owner}`,
                carrier,
                selfName,
                table,
                errors,
            )
            continue
        }

        if (isClaimSpecKey(entry.key)) {
            lawKinds.add(entry.key)
            validateLawClaim(entry, owner, table, errors)
        }
    }
}

/**
 * Require the key to be one the language reads, and report it (returning
 * `true`) when it is not, so the caller stops rather than validating a value
 * whose meaning nothing has agreed on.
 *
 * The nearest-declared-key hint is what makes the diagnostic actionable: a
 * misspelling is by far the commonest reason a key is unknown. `properties` gets
 * its own sentence because the corpus teaches it as a spelling, and its remedy is
 * a restructure rather than a correction.
 */
function requireSpecKey(
    key: string,
    owner: string,
    errors: ResolutionError[],
): boolean {
    if (key === "properties") {
        errors.push({
            reason: "unknown-spec-key",
            message: `${owner} declares \`properties:\`, which is not a spec key — a law is ` +
                `written as its own claim, so \`properties: (commutative)\` is written ` +
                `\`commutative\``,
        })
        return true
    }
    if (SPEC_KEYS.includes(key)) return false
    const closest = closestName(key, SPEC_KEYS)
    errors.push({
        reason: "unknown-spec-key",
        message: `${owner} declares \`${key}\`, which is not a spec key` +
            (closest === undefined ? "" : ` — did you mean \`${closest}\`?`) +
            ` (a spec record takes: ${SPEC_KEYS.join(", ")})`,
    })
    return true
}

/** The nearest name by edit distance, when one is close enough to be a typo. */
function closestName(
    written: string,
    candidates: readonly string[],
): string | undefined {
    let best: string | undefined
    let bestDistance = maxEdits(written)
    for (const candidate of candidates) {
        const distance = editDistance(written, candidate)
        if (distance < bestDistance) {
            best = candidate
            bestDistance = distance
        }
    }
    return best
}

/**
 * How many edits still count as a typo, for a name of this length.
 *
 * A flat bound of three suggests `in` for `zzz` and `out` for `foo`, because a
 * short word is within three edits of almost anything. Tying the bound to the
 * length keeps `commutive` → `commutative` (two edits on ten characters) while a
 * name with nothing in common falls below the threshold and gets no suggestion
 * at all — a wrong hint is worse than none, since it reads as the answer.
 */
function maxEdits(written: string): number {
    if (written.length < 4) return 1
    return Math.max(1, Math.floor(written.length / 3))
}

/** Levenshtein distance, for the key-suggestion hint. */
function editDistance(a: string, b: string): number {
    let previous = Array.from({ length: b.length + 1 }, (_, i) => i)
    for (let i = 1; i <= a.length; i++) {
        const current = [i]
        for (let j = 1; j <= b.length; j++) {
            const substitution = previous[j - 1]! + (a[i - 1] === b[j - 1] ? 0 : 1)
            current[j] = Math.min(previous[j]! + 1, current[j - 1]! + 1, substitution)
        }
        previous = current
    }
    return previous[b.length]!
}

/**
 * Validate one law claim at the declaration.
 *
 * What is checked here is what the **record** can see: the claim's name is in
 * the closed vocabulary, a repeated kind is reported (a second claim of one kind
 * has no composition rule — the law machinery stores a list, so a duplicate is
 * a declaration mistake rather than two claims), and an operation argument names
 * an operation the declaring type declares. Whether the carrier's operation
 * actually *has* the claimed shape — arity, a composable signature — is
 * `LawRegistry.validateLaw`'s, run at elaboration with `Ω` in hand
 * (`elaboration.md` §6.1 step 1).
 *
 * A **term** argument is not walked here. It is an expression, and resolution
 * has already walked it as one; whether the term denotes the identity element a
 * schema can instantiate is the law machinery's, which types the axiom against
 * the operation's signature.
 */
function validateLawClaim(
    entry: SpecEntry,
    owner: string,
    table: DeclarationTable,
    errors: ResolutionError[],
): void {
    const claim = `the \`${entry.key}\` claim of ${owner}`

    // The argument shape follows from the kind, and the grammar already built the
    // value for it — so the only way a kind can arrive with the wrong shape is a
    // key `spec_keys.ts` does not classify, which is `requireSpecKey`'s report.
    // One arm per shape therefore, rather than one guard per kind.
    if (isOperationClaimSpecKey(entry.key)) {
        if (entry.kind !== "ref") return
        requireLawOperation(entry.name, claim, table, errors)
        return
    }

    if (isTermSpecKey(entry.key)) {
        if (entry.kind !== "expr") return
        // The term is an ordinary expression, so it resolves like one: its
        // constructors and its operations are checked, and its bindings are the
        // enclosing body's (a spec record introduces none).
        validateExpression(entry.value, table, errors)
    }
}

/** Validate a type expression's names. */
function validateType(
    type: AtomType,
    context: string,
    table: DeclarationTable,
    errors: ResolutionError[],
): void {
    requireTypeName(type.name, context, table, errors)
}

/**
 * Require that a **data** variant field's type is the *recursive* position
 * rather than a closed reference to the type being declared.
 *
 * A `data` declaration is read bottom-up, and `Family` is the marker for that
 * orientation (`prelude.md` §3, `lc.md` §5.2): a field over it holds `α` of the
 * μ-term, so a fold's arm receives the **already-folded** result and the
 * recursion is the fold's own induction. Two spellings name the carrier instead,
 * and both close the recursion silently — **`Self`**, and **the declaration's own
 * name** (`overview.md` §12.109, §12.110).
 *
 * The consequence is not cosmetic and not local: a fold over such a type cannot
 * recurse at all, and the arm that tries reports an inferred `Any` rather than
 * the induction — or, once a declared `out:` disagrees, a whole-definition
 * `not-well-formed` naming neither the field nor the declaration. Rejecting the
 * field is the only place the author can be told which spelling was meant.
 *
 * **This is the `data` half of the rule, and the codata half is its mirror.** In
 * a `behavior`, an observer typed `Self` is the *corecursive* reference — the
 * ν-bound position, `surface-syntax.md` §7 — so it is the recursive spelling
 * there rather than the carrier, and must not be rejected. `validateBodyItem`'s
 * caller is the `data` variant arm, which is what scopes this check: a `behavior`
 * observer is a different declaration form with the opposite premise
 * (`overview.md` §12.111 puts the missing production out of reach for now).
 *
 * A field naming a **different** data declaration stays legal, and is
 * load-bearing: two types may each hold the other, and `Family` cannot spell that
 * — it is each type's *own* μ-bound. Only the self-reference is closed by mistake.
 */
function requireOpenFieldType(
    type: AtomType,
    carrier: string,
    context: string,
    errors: ResolutionError[],
): void {
    const isSelf = type.name === "Self"
    // Every other name — `Family`, `Any`, a *different* declaration, a field's own
    // type — resolves normally. Only the carrier's two spellings close the
    // recursion, and `Self` is one of them because in a `data` it *is* the carrier.
    if (!isSelf && type.name !== carrier) return
    // One message shape for both spellings: each names the offending type, so the
    // only difference is the aside correcting `Self`'s codata meaning — the one
    // place a reader is likely to have got the rule from.
    const spelled = isSelf
        ? "`Self`, which in a `data` declaration is the carrier — the type being declared — and " +
            "not the recursive field"
        : `\`${carrier}\`, the type being declared — the carrier rather than the recursive position`
    errors.push({
        reason: "invalid-field-type",
        message: `${context} is typed ${spelled}, so it closes the recursion and no fold ` +
            `over "${carrier}" can recurse; write \`Family\` for the recursive position` +
            // `Self`'s carve-out rides on the `Self` branch only: it is the one
            // spelling whose correct meaning lives somewhere else.
            (isSelf
                ? " (`Self` is the recursive spelling for a `behavior` observer, which this is not)"
                : ""),
    })
}

// ── Expressions ──────────────────────────────────────────────────────────────

/**
 * Which kind of declaration body an expression belongs to.
 *
 * Only one rule depends on it: `self` names the codata value an unfold generator
 * constructs, so it denotes nothing inside a fold arm or a map transform. Every
 * other scope question is answered by the bindings the body introduces, which
 * the `scope` set carries.
 */
/**
 * Which body a reference occurs in, for the names whose meaning depends on it
 * (`rejectUnintroducedReference`).
 *
 * - **`fold-arm`** — a fold's case arm. `self` names nothing here: the core binds
 *   it only for an unfold generator.
 * - **`map-transform`** — a map's transform. A transform receives ONE FIELD'S
 *   value, never the instance being rebuilt, so `self` names nothing here either.
 * - **`clause`** — a contract clause's body. `self` is readable when the head
 *   binds it, because the head is the argument list (`surface-grammar.md` §4.5):
 *   a slot names an argument, so writing it is how the author asks for it.
 * - **`other`** — a spec value or a field type. `self` is the declaration's
 *   receiver and is legal (`surface-grammar.md` §4.2).
 */
type BodyOwner = "fold-arm" | "map-transform" | "clause" | "other"

/**
 * What a reference's meaning depends on, beyond the scope: the body it sits in,
 * and the schemes the enclosing declaration declares.
 *
 * These travel together because the prefixed reads need both — `old` is a scheme
 * read in a fold arm and a clause slot in a clause body, and which one it is
 * decides everything else about it (`surface-grammar.md` §2.9, §4.5).
 */
interface ReferenceContext {
    readonly owner: BodyOwner
    /** The schemes the enclosing declaration declares. Empty elsewhere. */
    readonly schemes: ReadonlySet<SchemeRead>
    /**
     * The scheme reads the enclosing **arm head** declared.
     *
     * Nothing in a body is ambient: `@old f` is readable exactly where the head
     * wrote `@old` (`surface-grammar.md` §4.1). Empty for every other body,
     * which is why a clause or a transform derives no read.
     */
    readonly declared: ReadonlySet<SchemeRead>
    /**
     * The type the enclosing declaration is declared on.
     *
     * `aux d` resolves against this carrier's own operations, because
     * `elaboration.md` §4.3 requires the companion fold to be on the same type.
     */
    readonly carrier: string | undefined
}

/** A context that declares no schemes and sits in no particular body. */
const NO_CONTEXT: ReferenceContext = {
    owner: "other",
    schemes: new Set(),
    declared: new Set(),
    carrier: undefined,
}

/**
 * Validate an expression's names: its constructor references and its operation
 * references.
 *
 * Constructor position is the one naming position `unknown-type` cannot reach,
 * so it needs its own walk. A *constructor* is a `pascalIdent` in expression
 * position — a `variantRef` or a `construction` — and nothing else, so
 * constructor validation itself needs no scope: an arm binding is lowercase, and
 * cannot shadow a constructor.
 *
 * An **operation reference** is the lowercase name in one of three positions — a
 * bare `opRef`, a `binop`'s `op`, and a postfix send's message — and it does need
 * the scope, because the same spelling may be an arm binding instead. A name in
 * one of those positions resolves iff it is a binding the enclosing body
 * introduces, or an operation the program declares anywhere.
 *
 * Every expression form is covered, because any of these can appear anywhere: a
 * construction's field values, a call's receiver and parts, a `binop`'s
 * operands, and a `unary`'s operand, through any depth of parentheses.
 *
 * @param scope The names the enclosing body binds. Defaults to empty, so a site
 * that introduces no names of its own (a variant declaration's field type, a spec
 * record's value) reads naturally.
 */
function validateExpression(
    expr: Expr,
    table: DeclarationTable,
    errors: ResolutionError[],
    scope: ReadonlySet<string> = new Set(),
    context: ReferenceContext = NO_CONTEXT,
): void {
    switch (expr.kind) {
        case "binop":
            // `a add b` and `a + b` are the same shape: the operator is a send, so
            // it names an operation and admits no binding either.
            requireOperationName(expr.op, "operator", table, errors)
            validateExpression(expr.lhs, table, errors, scope, context)
            validateExpression(expr.rhs, table, errors, scope, context)
            return
        case "call":
            validatePrimary(expr.receiver, table, errors, scope, context)
            // Both send spellings name an operation and are checked whatever the
            // receiver is. The parser decides which node a send becomes, not the
            // semantics: a `pascalIdent` receiver in head position builds a
            // `construction` (which `validateConstruction` checks), while a
            // binding, an `in`, or anything parenthesised stays a `call`. Leaving
            // the `call` arm unchecked is what let `pred bogus: Zero` through.
            for (const message of expr.messages) {
                requireOperationName(message, "message", table, errors)
            }
            requireKeywordSelector(expr.parts, table, errors)
            for (const part of expr.parts) {
                validateExpression(part.value, table, errors, scope, context)
            }
            return
        default:
            validatePrimary(expr, table, errors, scope, context)
    }
}

/**
 * Where an operation name may occur, which decides what it has to denote.
 *
 * - **reference** — a bare `opRef`, a value position. There is no receiver, and an
 *   operation is reachable only through an instance of its carrier
 *   (`design-decisions.md` §"Operation identity is the carrier and the name"), so
 *   this position admits a **binding only**. A declared operation is not
 *   reachable here, and the core agrees: a bare name emits as a variable
 *   reference, which is why `Zero -> size` cannot elaborate even when `size` is
 *   declared (`surface-syntax.md` §3.1 — a function value cannot be passed).
 * - **message** / **operator** / **selector** — send positions. The receiver is the
 *   value the operation applies to, and that receiver selects the owner, so all
 *   three admit a declared operation name. None admits a **binding**: a send is a
 *   method call, so `pred size` reads `pred` as a value and sends `size` to it —
 *   the binding is the *receiver*, never the selector (`elaboration.md` §2.5).
 */
type OperationPosition = "reference" | "message" | "operator" | "selector"

/** How each position reads in a diagnostic, including its article. */
const POSITION_DESCRIPTION: Readonly<Record<OperationPosition, string>> = {
    reference: "a reference position",
    message: "a message position",
    operator: "an operator position",
    selector: "a selector",
}

/**
 * Require a lowercase name in operation position to denote an operation.
 *
 * A **reference** position admits a **binding in scope** — an arm that binds
 * `pred` and writes `pred` means its own `pred`. A **send** position admits only
 * a **declared operation**: the send names the operation and supplies the
 * receiver as its first argument, so the name has to denote one. Reaching a
 * binding is the send's *receiver* (`pred size`), never its selector. The core
 * agrees: elaboration renders a selector as `#<selector>(receiver, args)`, and
 * that application form is gated on `Ω`, so a selector naming no operation has
 * no spelling there.
 *
 * Forward references are legal: `table.operations` is collected whole-program, so
 * a fold may name one declared below it. The core still applies its own ordering
 * when it installs `Ω`; that is the core's rule, not the surface's, and it is the
 * one whose message names a "forward reference".
 */
function requireOperationName(
    name: string,
    position: OperationPosition,
    table: DeclarationTable,
    errors: ResolutionError[],
    scope: ReadonlySet<string> = new Set(),
): void {
    // Only a reference reads the scope, and only it may: a send names an
    // operation, and a binding is never one. `scope` keeps a default so the send
    // call sites say what they mean by passing nothing.
    if (position === "reference") {
        if (scope.has(name)) return
        errors.push({
            reason: "unknown-operation",
            message: `"${name}" denotes no binding in scope — a reference position is a value, ` +
                `and an operation is reachable only through a receiver that is an instance of ` +
                `its carrier, as in \`x ${name}\``,
        })
        return
    }
    if (table.operations.has(name)) return
    errors.push({
        reason: "unknown-operation",
        message: fieldRemedy(name, position, table) ??
            `"${name}" denotes no operation — ${POSITION_DESCRIPTION[position]} names an ` +
                `operation some type declares, and a binding is not one`,
    })
}

/**
 * Require a keyword send to name one declared operation.
 *
 * A keyword send is a method call: `recv k: v` applies the operation the
 * selector names to the receiver and `v`. So the selector's keys must form one
 * operation name, which `elaboration.md` §2.3 spells as the keys joined by `:`
 * (`take:` and `append:` are one part each; `between:and:` would be two and is
 * retired). Two parts therefore name no operation, whatever the keys are: an
 * operation takes the receiver and **at most one** `in:` value, so a two-part
 * selector is an arity error, not a differently-grouped call.
 *
 * This is checked here rather than in `validateConstruction` because the parser
 * only builds a `construction` for a `pascalIdent` receiver. A binding, an `in`,
 * or a parenthesised receiver stays a `call`, and no construction ever sees it.
 */
function requireKeywordSelector(
    parts: readonly { readonly key: string }[],
    table: DeclarationTable,
    errors: ResolutionError[],
): void {
    if (parts.length === 0) return
    const written = parts.map((p) => p.key).join(":")
    if (parts.length > 1) {
        errors.push({
            reason: "selector-arity",
            message: `the selector "${written}" has ${parts.length} keyword parts — a selector ` +
                `has one part at most, because an operation takes the receiver and at most one ` +
                `\`in:\` value`,
        })
        return
    }
    const key = parts[0]!.key
    if (table.operations.has(key)) return
    errors.push({
        reason: "unknown-operation",
        message: fieldRemedy(key, "selector", table) ??
            `"${key}" names no operation — a selector is the operation's keyword sequence, so ` +
                `it must name an operation some type declares`,
    })
}

/**
 * The diagnostic for a send that names a field instead of an operation, or
 * `undefined` when the name declares no field.
 *
 * A field has no accessor of its own: the elimination form is a *declared* fold,
 * so a field is read by sending the fold that projects it (`elaboration.md` §2.5
 * — uniform access is stated in terms of operations, and a send names one).
 * `somePoint x` therefore names no operation, and the useful thing to say is
 * which field it is and what the readable form looks like.
 *
 * The remedy depends on the send's shape, because the fold that satisfies it
 * does too: a bare send is a property access, so a parameterless fold
 * (`<out: T>`) is the whole of it; a keyword send is a method call carrying an
 * argument, so the fold must declare that argument (`<in: T, out: T>`), and
 * suggesting a parameterless one would send the author to a definition the core
 * rejects on arity. An operator send gets no remedy: `a x b` passes both operands
 * positionally, which a fold does not otherwise take, so there is no rewrite to
 * offer.
 *
 * The message does not claim the **receiver** has this field. Resolution knows
 * the receiver's spelling, not its type, and a field name is not unique across
 * variants, so "`x` is a field of `Point2D`" is the accurate claim — and it holds
 * whether the name was reached as a field or as the binder an arm head created
 * for it, since a binder may take the field's name (`surface-grammar.md` §4.1).
 */
function fieldRemedy(
    name: string,
    position: OperationPosition,
    table: DeclarationTable,
): string | undefined {
    const declarers = table.fields.get(name)
    if (declarers === undefined) return undefined
    const where = declarers.length === 1
        ? `the variant \`${declarers[0]}\``
        : `the variants ${declarers.map((d) => `\`${d}\``).join(", ")}`
    const head = `"${name}" names a field of ${where}, not an operation — a field is read by ` +
        `sending a declared fold that projects it`
    if (position === "message") {
        return head + `, and no per-field accessor is derived — declare one ` +
            `(\`fold ${name} <out: T>\`) and it may keep this name`
    }
    if (position === "selector") {
        return head + `, and a keyword send passes an argument, so that fold ` +
            `declares one (\`fold ${name} <in: T, out: U>\`)`
    }
    return head
}

/** Validate one primary's constructor reference. */
function validatePrimary(
    primary: Primary,
    table: DeclarationTable,
    errors: ResolutionError[],
    scope: ReadonlySet<string> = new Set(),
    context: ReferenceContext = NO_CONTEXT,
): void {
    switch (primary.kind) {
        case "paren":
            validateExpression(primary.inner, table, errors, scope, context)
            return
        case "construction":
            validateConstruction(primary, table, errors, scope, context)
            return
        case "variantRef":
            validateConstruction(
                {
                    kind: "construction",
                    qualifier: primary.qualifier,
                    variant: primary.name.text,
                    fields: [],
                },
                table,
                errors,
                scope,
                context,
            )
            return
        // A bare lowercase name is an operation reference: a function value named
        // by an operation, or a binding read as one. Leaving it unchecked sends
        // the name into the emitted core text, where it surfaces as one
        // whole-definition type error with no span and no name.
        case "opRef":
            requireOperationName(primary.name.text, "reference", table, errors, scope)
            return
        // A literal is matched text and names nothing.
        case "lit":
            return
        // A `ref` is one of the forms the machinery supplies: `self`, `in`,
        // `Family`, `Self`, and the `old`/`prev`/`aux` prefixes. `in` is in
        // scope when the declaration declares `in:` or a clause head binds it,
        // and `self` names nothing in a fold arm or a map transform; see
        // `rejectUnintroducedReference`.
        case "ref":
            rejectUnintroducedReference(primary.name.text, context, scope, table, errors)
            return
    }
}

/**
 * Reject a machinery-supplied name a body has nothing to read.
 *
 * Two families reach a body this way, and they fail for different reasons.
 *
 * **The bare machinery names.** `in` names the operation's `in:` argument, and it
 * reaches a body two ways that both put it in `scope`: the declaration writes
 * `in: <type>` (`surface-grammar.md` §4.1) or a clause head binds it (§4.5). A
 * body reading it with no `in` in scope has nothing to read. `self` names the
 * codata value an **unfold** generator constructs; a fold arm has none, because
 * the core builds a fold handler's context from the variant's field bindings and
 * nothing else (`spanFoldHandler`; the one `self` binding is
 * `typedUnfoldGenerator`). A map transform has none either — it receives one
 * field's value rather than the instance being rebuilt.
 *
 * **The prefixed reads.** `old f`, `prev f` and `aux d` are the paramorphism,
 * histomorphism and zygomorphism reads (`surface-grammar.md` §2.9). Each names
 * something, so its operand is checkable here; leaving it to elaboration would
 * report a mistaken operand as one whole-definition `not-well-formed` with no
 * span and no name. The subject differs by read:
 *
 * - `old` and `prev` take a **binder in the enclosing body's scope**. They do NOT
 *   take a field of the carrier: since the binder marker an arm head's names are
 *   the author's and need not match the fields' spelling, so "a field of the
 *   carrier" would reject the natural `Push :v :r -> old r`.
 * - `aux` takes a **declared operation**, never a scope name.
 *   `elaboration.md` §4.3 requires the auxiliary fold to be declared on the
 *   same carrier, and `surface-grammar.md` §4.1 records the hazard this rule
 *   keeps: `aux length` reads the fold `length` even when a binder carries that
 *   name.
 *
 * **A clause's own names are not checked here.** A clause head is a parameter
 * list (`surface-grammar.md` §4.5), so `requireClauseHead` polices it and its
 * bindings are ordinary entries in `scope`; nothing about a clause is ambient.
 * `old` needs no exception for this: the parser builds a bare reference in a
 * clause body, so the slot arrives as a name in `scope` like `self`, and only a
 * *prefixed* read reaches the scheme branch below.
 *
 * **A read outside its scheme's fold names nothing.** Each prefixed form only has
 * a meaning where its scheme is declared — `old` under `<para>`, `prev` under
 * `<histo>`, `aux` under `<aux: …>` — so a read in a fold declaring none of them
 * denotes nothing even when its operand resolves.
 */
function rejectUnintroducedReference(
    name: string,
    context: ReferenceContext,
    scope: ReadonlySet<string>,
    table: DeclarationTable,
    errors: ResolutionError[],
): void {
    const prefix = name.match(/^(old|prev|aux) (.+)$/)
    if (prefix !== null) {
        // A prefixed read only ever arrives from an arm or a transform: a clause
        // body derives none of the three (`grammar.ts`'s `referenceProd` gates the
        // family, so `old` there is the slot instead). Nothing this function can
        // do makes a clause weaker than an arm — the grammar already did.
        const read = prefix[1] as SchemeRead
        requireSchemeRead(read, prefix[2]!, context, scope, table, errors)
        return
    }
    // `old` is a bare reference only in a clause body (`grammar.ts`'s
    // `referenceProd`), where the head binds it with `:` — so it is judged like
    // `in`: readable iff the head named it. Without this a `demands`, whose head
    // supplies no snapshot, would still read `old`.
    if (name === "old" && context.owner === "clause" && !scope.has("old")) {
        errors.push({
            reason: "unknown-operation",
            message: `\`old\` denotes the pre-call snapshot, and this clause's ` +
                `head does not bind it — \`ensures\` is the kind that passes it, ` +
                `in the slot \`old\``,
        })
        return
    }
    if (name === "in" && !scope.has("in")) {
        errors.push({
            reason: "unknown-operation",
            message: `\`in\` denotes the operation's \`in:\` argument, and the ` +
                `enclosing operation supplies none — declare \`in: <type>\` in ` +
                `its spec record, or bind \`in\` in a clause head`,
        })
        return
    }
    if (name !== "self") return
    if (context.owner === "clause") {
        // A clause head is a parameter list, so `self` is readable exactly when
        // the head binds it (`surface-grammar.md` §4.5). Nothing in a clause is
        // ambient: the head is the scope.
        if (scope.has("self")) return
        errors.push({
            reason: "unknown-operation",
            message: `\`self\` denotes the instance the operation was sent to, and this ` +
                `clause's head does not bind it — write \`self\` in the slot the ` +
                `machinery passes it in`,
        })
        return
    }
    if (context.owner === "other") return
    errors.push({
        reason: "unknown-operation",
        message: context.owner === "map-transform"
            ? `\`self\` denotes the instance an operation was sent to, and a map ` +
                `transform receives one field's value rather than the instance ` +
                `being rebuilt — name the transform's own parameter instead`
            : `\`self\` denotes the codata value an \`unfold\` generator ` +
                `constructs, so a fold arm has nothing to read it as — a fold's ` +
                `arm binds the variant's fields`,
    })
}

/** The scheme reads an arm head declared, for its body's read check. */
function declaredReads(arm: CaseArm): ReadonlySet<SchemeRead> {
    const declared = new Set<SchemeRead>()
    for (const binding of arm.head.bindings) {
        if (binding.name.space !== "machine") continue
        const text = binding.name.text
        if (text === "old" || text === "prev" || text === "aux") declared.add(text)
    }
    return declared
}

/** How each prefixed read is spelled with an operand, for a diagnostic. */
const SCHEME_EXAMPLE: Readonly<Record<SchemeRead, string>> = {
    old: "old f",
    prev: "prev f",
    aux: "aux d",
}

/**
 * Require an `aux` operand — at the read site or in the spec record — to name an
 * operation the declaring type has.
 *
 * `elaboration.md` §4.3 says the auxiliary fold "must be declared on the same
 * type", so the lookup is scoped to the carrier rather than to every operation
 * the program declares: a companion on another carrier is not the fold the read
 * means. **Both ends are checked here** so the read site cannot rest on a
 * declaration the spec record never validated.
 *
 * @param label How the position reads in a diagnostic — `\`aux\`` at the read
 * site, or the spec record's key with its owner.
 * @param selfName The declaration's own name, so a fold cannot name itself as its
 * own companion; `undefined` at the read site, where that case cannot arise.
 */
function requireCompanion(
    name: string,
    label: string,
    carrier: string | undefined,
    selfName: string | undefined,
    table: DeclarationTable,
    errors: ResolutionError[],
): void {
    if (name === selfName) {
        errors.push({
            reason: "unknown-operation",
            message: `"${name}" is the declaring fold itself — ${label} names a ` +
                `COMPANION, so it is a different operation on the same type`,
        })
        return
    }
    const owned = carrier === undefined ? undefined : table.operationsByCarrier.get(carrier)
    if (owned?.has(name)) return
    errors.push({
        reason: "unknown-operation",
        message: owned === undefined || carrier === undefined
            ? `"${name}" names no operation — ${label} reads the auxiliary ` +
                `fold's result, so it must be an operation the declaring type ` +
                `declares`
            : `"${name}" is not an operation \`${carrier}\` declares — ${label} ` +
                `reads a companion fold on the SAME type, so both folds belong ` +
                `to one carrier`,
    })
}

/**
 * Require a law's operation argument to name an operation the declaring type
 * declares.
 *
 * The scope is the **carrier**, not the whole program, because that is what the
 * law machinery's `distributive` schema instantiates: it applies the two
 * operations to one element, so a partner belonging to a different type has no
 * shared element to be stated over. Reporting it here also means a misspelt
 * argument gets a name-level diagnostic instead of arriving at elaboration as
 * one `invalid-law` about `Ω` — the same reason every other operand is resolved
 * at its reference.
 */
function requireLawOperation(
    name: string,
    label: string,
    table: DeclarationTable,
    errors: ResolutionError[],
): void {
    if (table.operations.has(name)) return
    errors.push({
        reason: "unknown-operation",
        message: `"${name}" names no operation — ${label} takes an operation, and ` +
            `only a declaration can supply one`,
    })
}

/**
 * Require a prefixed read's operand to name what that read reads from, and the
 * enclosing fold to declare the scheme that gives the read a meaning.
 *
 * The scheme gate is deliberately first: a read in a fold that declares none of
 * the three has no subject at all, so reporting a mistyped operand before saying
 * the read is misplaced would send the author to fix the wrong word.
 */
function requireSchemeRead(
    read: SchemeRead,
    operand: string,
    context: ReferenceContext,
    scope: ReadonlySet<string>,
    table: DeclarationTable,
    errors: ResolutionError[],
): void {
    if (!context.schemes.has(read)) {
        errors.push({
            reason: "unknown-operation",
            message: `\`@${read}\` is the ${SCHEME_DESCRIPTION[read]} read, and ` +
                `this \`fold\` declares no ${SCHEME_WARRANT[read]} — a body ` +
                `outside that scheme has no such value to read`,
        })
        return
    }
    // **The head declares what the body reads.** An arm head is the body's whole
    // scope (`surface-grammar.md` §4.1), so `<para>` makes `@old` *available*
    // rather than readable without saying so: the arm that reads it writes
    // `@old` in its head. That is what keeps a reader from having to scan the
    // fold's spec record to know what a body may use, and it is why an arm whose
    // variant has no recursive field simply omits the parameter.
    if (!context.declared.has(read)) {
        errors.push({
            reason: "unknown-operation",
            message: `\`@${read}\` is not declared by this arm's head, and \`fold\` declares ` +
                `${SCHEME_WARRANT[read]} — write \`@${read}\` in the head of the arm that ` +
                `reads it`,
        })
        return
    }
    if (read === "aux") {
        // `aux` names a companion operation, so the operand resolves against the
        // operations the fold's own carrier declares — `elaboration.md` §4.3
        // requires the auxiliary fold to be declared on the same type, and a
        // companion on another carrier is not the one the read names.
        requireCompanion(
            operand,
            `\`aux\``,
            context.carrier,
            undefined,
            table,
            errors,
        )
        return
    }
    if (scope.has(operand)) return
    errors.push({
        reason: "unknown-operation",
        message: `"${operand}" is not a binding in scope — \`${SCHEME_EXAMPLE[read]}\` ` +
            `reads the value bound under that name, and ${SCHEME_SUBJECT[read]}`,
    })
}

/** How each read names its result, for a diagnostic. */
const SCHEME_DESCRIPTION: Readonly<Record<SchemeRead, string>> = {
    old: "paramorphism",
    prev: "histomorphism",
    aux: "zygomorphism",
}

/** The spec record key that declares each scheme. */
const SCHEME_WARRANT: Readonly<Record<SchemeRead, string>> = {
    old: "`<para>`",
    prev: "`<histo>`",
    aux: "`<aux: …>`",
}

/** What an arm head has to bind for each read's operand to resolve. */
const SCHEME_SUBJECT: Readonly<Record<SchemeRead, string>> = {
    old: "an arm head binds the variant's fields under names the author chooses",
    prev: "an arm head binds the variant's fields under names the author chooses",
    aux: "an arm head binds the variant's fields, not the auxiliary fold",
}

/**
 * Validate a construction (or a nullary variant reference) against the variants
 * in scope.
 *
 * Three rules:
 *
 * 1. **A qualifier must name a declared type that declares the variant.** An
 *    undeclared qualifier, or a type whose member set lacks the variant, is
 *    `bad-qualifier` — this is the `(Ghost One)` / `(A Two)` case.
 * 2. **A bare name must be unambiguous.** No candidate anywhere is
 *    `unknown-constructor`; several candidates unrelated by ancestry is
 *    `ambiguous-constructor`, naming each. A parent and child that both declare
 *    it are one constructor, not a collision.
 * 3. **Every field must be named exactly once, and nothing else.** Field names
 *    bind by name, so the order they are written in carries no meaning: a
 *    construction supplies a set of `field: value` pairs, and elaboration emits
 *    them in declaration order. A name that is missing, duplicated, or undeclared
 *    leaves a slot unbound or a value without a slot — `selector-mismatch`.
 *
 * This is a **construction**'s rule, and it is the contrast that makes an arm
 * head's spelling matter: a construction identifies each slot by name (`x: …`),
 * so its order is free and its names must be the fields'. An arm head binds a
 * bare positional list of `:`-marked names, so its order is the meaning and its
 * names are the author's (`surface-grammar.md` §4.1).
 */
function validateConstruction(
    construction: Construction,
    table: DeclarationTable,
    errors: ResolutionError[],
    scope: ReadonlySet<string> = new Set(),
    context: ReferenceContext = NO_CONTEXT,
): void {
    const { qualifier, variant: name, fields } = construction

    for (const field of fields) {
        validateExpression(field.value, table, errors, scope, context)
    }

    const declarers = qualifier === undefined
        ? resolveBareConstructor(name, table, errors)
        : resolveQualifiedConstructor(qualifier, name, table, errors)
    if (declarers === undefined || declarers.length === 0) return

    // The rule reads the *declared* field set. Several declarers of one lineage
    // share it, so any candidate will do; a genuine collision was reported above.
    const declared = table.types.get(declarers[0]!)?.variants.find((v) => v.name === name)
    if (declared === undefined) return
    requireSelector(
        name,
        qualifier,
        fields.map((f) => f.key),
        declared.fields.map((f) => f.name),
        errors,
    )
}

/**
 * The type that declares `name` as an unfold, if any.
 *
 * An **introduction operation is a constructor** as far as a reader is concerned:
 * it takes a seed and produces a value of the declaring type, which is what
 * `Cons` does too. So a construction position may name one, and both spellings
 * work — bare (`Range`) and qualified (`NatList Range`) — because a user cannot
 * be expected to know that one is a variant and the other is an operation. The
 * declaration's casing carries that fact instead: `unfold` is PascalCase-only
 * (`grammar.ts`'s `unfoldNameProd`), so a PascalCase name in a construction
 * position is either a variant or an unfold and nothing else.
 */
function unfoldOwnerOf(
    name: string,
    table: DeclarationTable,
): string | undefined {
    for (const type of table.types.values()) {
        if (type.unfolds.some((unfold) => unfold.name === name)) return type.name
    }
    return undefined
}

/**
 * A bare construction's declaring types, or `undefined` when the name is
 * unknown or ambiguous (each already reported).
 */
function resolveBareConstructor(
    name: string,
    table: DeclarationTable,
    errors: ResolutionError[],
): readonly string[] | undefined {
    const candidates = table.variants.get(name)
    if (candidates === undefined || candidates.length === 0) {
        // **An unfold is an introduction operation, so it is a constructor to a
        // reader** — `Range` and `NatList Range` are both spellings of the same
        // thing, and neither is an accident. A declaration's casing says which
        // (`unfold` is PascalCase-only), so a PascalCase name that is no variant
        // is looked up as an unfold before being rejected.
        if (unfoldOwnerOf(name, table) !== undefined) return []
        errors.push({
            reason: "unknown-constructor",
            message: `"${name}" is not a declared variant — a construction must name a variant ` +
                `declared by a type in scope`,
        })
        return undefined
    }
    if (table.ambiguousVariants.has(name)) {
        errors.push({
            reason: "ambiguous-constructor",
            message:
                `"${name}" is ambiguous — declared by ${listOf(candidates)}; qualify it with ` +
                `the declaring type, as in "${candidates[0]} ${name}"`,
        })
        return undefined
    }
    return candidates
}

/**
 * A qualified construction's declaring type, or `undefined` when the qualifier
 * or variant does not resolve (each already reported).
 *
 * A qualifier names the _declaring_ type, so the variant must be declared by it
 * directly — not merely inherited into its member set. Which type constructs an
 * inherited variant is a separate question, decided with comb inheritance.
 */
function resolveQualifiedConstructor(
    qualifier: string,
    name: string,
    table: DeclarationTable,
    errors: ResolutionError[],
): readonly string[] | undefined {
    const type = table.types.get(qualifier)
    if (type === undefined) {
        errors.push(
            table.types.has(qualifier)
                ? {
                    reason: "bad-qualifier",
                    message: `"${qualifier}" declares no variant "${name}" — a qualifier must ` +
                        `name the type that declares the constructor`,
                }
                : {
                    reason: "bad-qualifier",
                    message: `"${qualifier}" (qualifying "${name}") is not a declared type`,
                },
        )
        return undefined
    }
    // An unfold declared in this type is a constructor of it, so a qualified
    // reference to one resolves the same way a variant does.
    if (type.unfolds.some((u) => u.name === name)) return [qualifier]
    if (!type.variants.some((v) => v.name === name)) {
        errors.push({
            reason: "bad-qualifier",
            message: `"${qualifier}" declares no variant "${name}" — a qualifier must name the ` +
                `type that declares the constructor`,
        })
        return undefined
    }
    return [qualifier]
}

/**
 * Require that a construction names exactly the variant's declared fields.
 *
 * The comparison is on the **sets**: field names bind by name, so
 * `P2 y: … x: …` supplies the same two slots as `P2 x: … y: …` and is equally
 * well-formed. Order is not part of a construction's meaning — the caller names
 * each slot, and elaboration emits the arguments in declaration order from the
 * names. Only a name that is missing, duplicated, or undeclared leaves a slot
 * unbound or a value with no slot, which is the rejection.
 */
function requireSelector(
    variant: string,
    qualifier: string | undefined,
    written: readonly string[],
    declared: readonly string[],
    errors: ResolutionError[],
): void {
    const label = qualifier === undefined ? variant : `${qualifier} ${variant}`
    const missing = declared.filter((field) => !written.includes(field))
    const unknown = written.filter((field) => !declared.includes(field))
    const duplicated = written.filter((field, i) => written.indexOf(field) !== i)

    if (missing.length === 0 && unknown.length === 0 && duplicated.length === 0) return

    const problems: string[] = []
    if (unknown.length > 0) problems.push(`no field ${listOf(unknown)}`)
    if (missing.length > 0) problems.push(`missing ${listOf(missing)}`)
    if (duplicated.length > 0) problems.push(`${listOf(duplicated)} given twice`)
    errors.push({
        reason: "selector-mismatch",
        message: `"${label}" declares ${fieldList(declared)}, but it is constructed with ` +
            `${fieldList(written)} — ${problems.join(", ")}`,
    })
}

/** `["a", "b"]` → `` `a`, `b` `` — for diagnostics. */
function listOf(names: readonly string[]): string {
    return names.map((n) => `\`${n}\``).join(", ")
}

/** A field sequence for a diagnostic, or "no fields" when empty. */
function fieldList(names: readonly string[]): string {
    return names.length === 0 ? "no fields" : `the fields ${listOf(names)}`
}

/**
 * Require that a type name is a built-in or a declared type.
 *
 * There is no third possibility: the surface has no type variables (§3.8), so
 * an unknown name is always an error and never a minted variable.
 */
function requireTypeName(
    name: string,
    context: string,
    table: DeclarationTable,
    errors: ResolutionError[],
): void {
    if (BUILTIN_TYPE_NAMES.includes(name)) return
    if (table.types.has(name)) return
    errors.push({
        reason: "unknown-type",
        message: `"${name}" (in ${context}) is not a declared type — the surface has no type ` +
            `variables, so every type name must be declared or built in`,
    })
}

/**
 * Require a name to denote a declared `protocol`.
 *
 * A protocol is not a type, so it cannot stand in a `data` parent clause or a
 * field type; it is what `satisfies:` names. Keeping the two namespaces apart is
 * why this is a separate check rather than a branch of `requireTypeName` — the
 * remedy differs, because the author of a type position who meant a protocol
 * wants `satisfies:`, not a declaration.
 */
function requireProtocolName(
    name: string,
    context: string,
    table: DeclarationTable,
    errors: ResolutionError[],
): void {
    if (table.protocols.has(name)) return
    errors.push({
        reason: "unknown-protocol",
        message: table.types.has(name)
            ? `"${name}" (in ${context}) is a declared type, not a protocol — a conformance claim ` +
                `names an operation set, and a type is not one`
            : `"${name}" (in ${context}) is not a declared protocol`,
    })
}

/**
 * A protocol's `<: Parent` must be a declared protocol, transitively acyclic, and
 * must not name itself.
 *
 * Conformance is transitive (`elaboration.md` §3.3), so a cycle would make "every
 * `A` conformer satisfies `B`" true of nothing. The check mirrors the data
 * parent-cycle rule, one namespace over.
 */
function validateProtocolParents(
    decl: ProtocolDecl,
    table: DeclarationTable,
    errors: ResolutionError[],
): void {
    for (const parent of decl.parents) {
        if (parent !== decl.name && !reachesProtocol(parent, decl.name, table)) continue
        errors.push({
            reason: "parent-cycle",
            message: `"${decl.name}" <: "${parent}" is a cycle — a protocol's conformance is ` +
                `transitive, so a cycle would make its requirements unsatisfiable`,
        })
    }
}

/**
 * Whether `target` is reachable from `start` by following protocol parents.
 *
 * A parent **set** makes the ancestry a graph rather than a chain, so the walk
 * carries its own visited set and returns if it meets one — which is what keeps a
 * diamond (two paths to one ancestor) from looping, and what makes an ancestry
 * shared by two parents terminate.
 */
function reachesProtocol(
    start: string,
    target: string,
    table: DeclarationTable,
): boolean {
    const seen = new Set<string>()
    const stack: string[] = [start]
    while (stack.length > 0) {
        const current = stack.pop() as string
        if (current === target) return true
        if (seen.has(current)) continue
        seen.add(current)
        const decl = table.protocols.get(current)
        if (decl !== undefined) stack.push(...decl.parents)
    }
    return false
}

/**
 * Report two **incomparable** ancestors declaring one member name differently
 * (`design-decisions.md` §"A protocol's parents are a set; a data type's is a
 * link").
 *
 * The incomparability test is what keeps this from firing on a chain: `C <: B <: A`
 * with `B` and `A` both declaring `size` is an ordinary re-declaration, and the
 * nearer declaration rightly wins. Two parents that are not each other's ancestor
 * have no such order, so a difference between them is an ambiguity the author has
 * to settle by re-declaring the member.
 *
 * Three things are compared, and any one of them differing is a mismatch:
 *
 * - the **kind**, because a `map` and a `fold` are different obligations;
 * - whether the member takes an `in:` value, because that is its arity;
 * - the **written atom names** of `in:`/`out:`, with `Self` compared as one name.
 *   No conforming type exists here, so the comparison cannot be structural — that
 *   would need the built lattice, which is elaboration's business;
 * - the **kinds of contract clause** in use, because two parents each supplying a
 *   `demands` give two preconditions rather than a disagreement, because
 *   `semantics.md` §6.3 makes `demands` weaken, while one supplying a `demands`
 *   and the other
 *   none is a difference in what the member promises.
 *
 * A member the protocol itself declares is settled, so it is skipped: the child's
 * record is the obligation, and `elaboration.md` §3.3 unions its laws with every
 * ancestor's.
 */
function validateDiamond(
    decl: ProtocolDecl,
    table: DeclarationTable,
    errors: ResolutionError[],
): void {
    if (decl.parents.length < 2) return

    // Every ancestor's declaration of every name, tagged with the protocol that
    // wrote it. The walk is bounded by the protocols declared, so a malformed
    // graph cannot make it diverge.
    const declared = new Map<
        string,
        { readonly protocol: string; readonly member: ProtocolMember }[]
    >()
    const visited = new Set<string>()
    const stack = [...decl.parents]
    while (stack.length > 0) {
        const name = stack.pop() as string
        if (name === decl.name || visited.has(name)) continue
        visited.add(name)
        const ancestor = table.protocols.get(name)
        if (ancestor === undefined) continue
        for (const member of ancestor.members) {
            const entries = declared.get(member.name) ?? []
            entries.push({ protocol: name, member })
            declared.set(member.name, entries)
        }
        stack.push(...ancestor.parents)
    }

    const own = new Set(decl.members.map((m) => m.name))
    for (const [name, entries] of declared) {
        if (own.has(name)) continue
        const reported = reportDiamondClash(decl, name, entries, table, errors)
        if (reported) continue
    }
}

/**
 * Report the first incomparable disagreement over one member name, if any.
 *
 * Every pair is examined so the message can name **both** parents; the first
 * disagreeing pair is reported and the rest of that name is skipped, because one
 * name is one mistake and the author's remedy — re-declare the member — settles all
 * of them at once.
 */
function reportDiamondClash(
    decl: ProtocolDecl,
    memberName: string,
    entries: readonly { readonly protocol: string; readonly member: ProtocolMember }[],
    table: DeclarationTable,
    errors: ResolutionError[],
): boolean {
    for (let i = 0; i < entries.length; i++) {
        for (let j = i + 1; j < entries.length; j++) {
            const left = entries[i] as {
                readonly protocol: string
                readonly member: ProtocolMember
            }
            const right = entries[j] as {
                readonly protocol: string
                readonly member: ProtocolMember
            }
            if (left.protocol === right.protocol) continue
            // A chain is an order, not an ambiguity: the nearer declaration wins.
            if (
                reachesProtocol(left.protocol, right.protocol, table) ||
                reachesProtocol(right.protocol, left.protocol, table)
            ) continue
            const difference = memberDifference(left.member, right.member)
            if (difference === undefined) continue
            errors.push({
                reason: "diamond-mismatch",
                message:
                    `"${decl.name}" extends both "${left.protocol}" and "${right.protocol}", ` +
                    `which declare "${memberName}" differently (${difference}) — re-declare ` +
                    `"${memberName}" in "${decl.name}" to say which one it means`,
            })
            return true
        }
    }
    return false
}

/** What two ancestor declarations of one member disagree about, or `undefined`. */
function memberDifference(left: ProtocolMember, right: ProtocolMember): string | undefined {
    if (left.operation !== right.operation) {
        return `a ${left.operation} against a ${right.operation}`
    }
    // The arity is compared before the types, because a member with no `in:` and one
    // with `in:` are different operations and `in: Self` against "no `in:`" reads as
    // a type difference when the real difference is one fewer argument.
    const leftIn = memberTypeName(left, "in")
    const rightIn = memberTypeName(right, "in")
    if ((leftIn === undefined) !== (rightIn === undefined)) {
        return leftIn === undefined
            ? `no \`in:\` against \`in: ${rightIn}\``
            : `\`in: ${leftIn}\` against no \`in:\``
    }
    // Both declare an `in:`, or neither does, so the remaining comparison is over the
    // names each writes — including `in:`'s, which can differ when both are present.
    for (const key of ["in", "out"] as const) {
        const a = memberTypeName(left, key)
        const b = memberTypeName(right, key)
        if (a !== b) return `\`${key}: ${a ?? "none"}\` against \`${key}: ${b ?? "none"}\``
    }
    const a = contractKindSignature(left)
    const b = contractKindSignature(right)
    if (a !== b) return `clauses [${a}] against [${b}]`
    return undefined
}

/** The atom name a member's `in:`/`out:` entry writes, or `undefined` when absent. */
function memberTypeName(member: ProtocolMember, key: "in" | "out"): string | undefined {
    for (const entry of member.spec.entries) {
        if (entry.key === key && entry.kind === "type") return entry.type.name
    }
    return undefined
}

/** The clause kinds a member carries, sorted, as one comparable string. */
function contractKindSignature(member: ProtocolMember): string {
    return [...new Set(member.contractClauses.map((c) => c.kind))].sort().join(",")
}

/**
 * Validate one protocol member's references.
 *
 * A member's spec is a `fold`/`map`-shaped record, so its `in:`/`out:` are types
 * and its law keys name operations of the *conforming* type — which no protocol
 * can see at this point. So the type-valued keys are checked and the
 * operation-valued ones are not; the latter become a conformance obligation
 * instead, discharged per conformer at elaboration.
 */
function validateMember(
    member: ProtocolMember,
    decl: ProtocolDecl,
    table: DeclarationTable,
    errors: ResolutionError[],
): void {
    // A member is a `fold`/`map` signature, so its record follows the same rules a
    // `data` body's does — the closed key set, duplicate keys, and the law-claim
    // shapes (`surface-grammar.md` §2.10). Reusing `validateSpec` rather than
    // re-listing the keys is what keeps the two from diverging: `properties:` and
    // an outright typo are both `unknown-spec-key` here, as they are on a fold.
    //
    // The carrier a member's type references is the *conforming* type, which this
    // pass cannot see, so the owner name passed in is the protocol's own and
    // serves only to label a diagnostic.
    validateSpec(
        member.spec,
        `${member.operation} member "${member.name}"`,
        member.operation,
        decl.name,
        member.name,
        table,
        errors,
    )
    // A member's type references are resolved by `validateSpec`, with one exception:
    // `Self` is legal here (the conforming type) and `Family` is not.
    for (const entry of member.spec.entries) {
        if (entry.kind === "type") {
            rejectFamilyInMemberType(
                entry.type,
                `the ${member.operation} member "${member.name}" of "${decl.name}"`,
                errors,
            )
        }
    }
    // A default body composes operations over `self`, which a protocol cannot
    // resolve: the operations it may send to are the conformer's. Its scope is
    // therefore checked at elaboration against the conforming type.
}

/**
 * Reject `Family` in a protocol member's type.
 *
 * `Family` is the μ-bound recursive position of a *variant*, and a protocol
 * declares no variants, so a signature has no μ binder for it to refer to;
 * `Self` is the spelling that names the conforming type (`elaboration.md` §3.3).
 * Every other name in a member's record is a type reference `validateSpec` already
 * checks, which is why this rule is separate: it is the one type rule a member has
 * that a `data` body's operation does not.
 */
function rejectFamilyInMemberType(
    type: AtomType,
    context: string,
    errors: ResolutionError[],
): void {
    if (type.name !== "Family") return
    errors.push({
        reason: "invalid-field-type",
        message: `${context} types a field \`Family\`, which no protocol can supply — ` +
            `\`Family\` is the μ-bound recursive position of a variant, and a protocol ` +
            `declares no variants; write \`Self\` for the conforming type`,
    })
}

// ── Convenience ──────────────────────────────────────────────────────────────

/** Render resolution errors as one message per line, for tests and the CLI. */
export function formatResolutionErrors(errors: readonly ResolutionError[]): string {
    return errors.map((e) => `${e.reason}: ${e.message}`).join("\n")
}
