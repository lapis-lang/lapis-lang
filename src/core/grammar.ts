/**
 * LC Grammar — the concrete syntax of the Lapis Core Calculus.
 *
 * This is NOT the Lapis surface syntax. It is a minimal notation for LC terms,
 * suitable as an executable spec, test input, and potential IR.
 *
 * Concrete syntax:
 *
 *   Types:    σ ::= Ident                    type name (Stack, Stream, Int, ...)
 *             | σ → σ                        function type
 *             | ( σ )                        parenthesized
 *
 *   Terms:    t ::= \x:σ. t                  lambda
 *             | ^α <: σ. t                   type abstraction (Λα <: σ. t)
 *             | let x:σ = t in t             let-binding
 *             | fold [σ] t {handlers}        fold (catamorphism)
 *             | fold [σ] t {patternHandlers} pattern-matched fold (T/E-FoldMatch)
 *             | unfold [σ] t {generators}    unfold (anamorphism)
 *             | cofold [σ] t {handler}       cofold (codata elimination)
 *             | t t                          application (left-assoc)
 *             | t . Ident                    observation (postfix)
 *             | t [σ]                        type application (postfix)
 *             | Ident                        variable
 *             | Ident (args)                 variant construction
 *             | ident (args)                 named operation application
 *             | match("p")                   pattern-matched construction
 *             | ( t )                        parenthesized
 *
 *   Handlers: C(x₁ x₂ ...) → t              fold handler (variant + bindings)
 *
 *   Pattern handler: match("pᵢ") → t         pattern-matched fold handler
 *                                            (no binding position — the body
 *                                            references `match : Token`)
 *
 *   Generators: o → t                        unfold generator (observer + body)
 *
 *   Cofold handler: o(x₁ x₂ ...) → t         cofold handler (observer + bindings)
 *
 * Productions:
 *
 *   exprProd      = lambdaProd | typeAbsProd | letProd | foldProd
 *                 | unfoldProd | cofoldProd | obsProd   (fold: variant +
 *                                                        pattern heads in
 *                                                        ONE handler list)
 *   obsProd       = appProd ( "." ident | "[" type "]" )*
 *   appProd       = typeAppProd ( ws1 typeAppProd )*
 *   typeAppProd   = atomProd ( "[" type "]" )*
 *   atomProd      = "(" expr ")" | variantName "(" args ")" | opProd | patternToken
 *                 | patternMatchProd | ident
 *   opProd        = ident "(" args ")"   (registry-gated; tight paren — no ws)
 *   patternMatchProd = "match" "(" patternString ")"  (registry-gated; tight paren)
 *   patternString = '"' patternChar* '"'    (the quoted pattern source)
 *   typeProd      = atomType ( "→" typeProd )?
 *   atomType      = "(" type ")" | typeName
 *
 * An abstract grammar declares the shared structure (productions), and concrete
 * subclasses implement semantic actions (type checker, evaluator).
 *
 * See _docs/theory/lc.md for the formal specification.
 */

import {
    assert,
    char,
    type DerivationTree,
    empty,
    epsilon,
    Grammar,
    invariant,
    literal,
    or,
    type Parser,
    pred,
    rule,
    sepBy,
    seq,
    type Span,
} from "@lapis-lang/lang-forma"

import {
    Any,
    CodataType,
    DataType,
    descendsFrom,
    Field,
    FunType,
    isPatternCarrierType,
    Nothing,
    Token,
    type Type,
    TypeVar,
    TypeVarEnv,
} from "./types.ts"

import {
    type CheckedOpSig,
    isSymbolicOpChar,
    OP_NAME_SIGIL,
    OpRegistry,
    parseOperationName,
} from "./ops.ts"

import { parsePattern, patternToString } from "./pattern_lang.ts"

/**
 * The reserved words of the LC concrete syntax — never lexed as an `ident`.
 *
 * The list is minimal by design: every entry must be load-bearing.
 *
 * `in` is the one genuinely load-bearing reservation. It is the only
 * keyword in a mid-expression position — the `let` terminator, exactly
 * where a variable could appear as an application argument. With `in`
 * lexed as an `ident`, `let x:Any = f in y in z` has two parses that type
 * at different types (def = `(f in) y`, body = `z` vs. def = `f`, body =
 * `(y in) z`) — a type-splitting ambiguity. Rejecting `in` from `ident`
 * kills the second reading.
 *
 * The keyword formers (`let`, `fold`, `unfold`, `cofold`) are NOT reserved
 * — their keyword positions are all prefix positions with mandatory
 * whitespace-delimited continuations (`fold [T] e {...}`, `let x:σ =
 * ...`), which a variable occurrence can never match. A variable named
 * `fold` parses exactly once: as a variable (`fold a b` is application)
 * or not at all. The same positional-disjointness argument that lets
 * `opIdent` accept keywords applies to `ident`.
 *
 * `opIdent` (operation names) is fully keyword-permissive for the same
 * reason.
 */
export const LC_RESERVED_WORDS: readonly string[] = [
    "in",
] as const

// ── Pattern anchoring (the T-Pattern lexer premise) ─────────────────────────────

// The anchoring walk lives on the abstract grammar as a METHOD
// (`isResolvableAndAnchored`, below — it needs the registry to propagate
// the anchoring through type references transitively).

// ── Shape ─────────────────────────────────────────────────────────────────────

/**
 * The shape maps production names to their parse-tree types.
 * Subclasses specialize these (e.g., AST builder: expr=Term, type checker: expr=Type).
 */
export interface LCShape {
    [k: string]: unknown
    expr: unknown
    atom: unknown
    type: Type
}

// ── Type registry ─────────────────────────────────────────────────────────────

/**
 * A registry of named types, used to resolve type names during parsing.
 * The grammar needs to know what `Stack`, `Stream`, etc. refer to.
 *
 * Also provides reverse lookups: variant name → DataType, observer name →
 * CodataType, pattern source → DataType. These let `variantCon`, `obs`,
 * and `matchedPattern` semantic actions resolve the containing type from just
 * the constructor/observer/pattern name.
 *
 * **Registration is final.** `register` REJECTS a type whose name is already
 * registered (`TypeRegistryError`) — the same duplicate-redeclaration policy
 * `OpRegistry.declare` applies (its check 2), and for the same reason: the
 * reverse indexes (variant, observer, pattern) are built incrementally, with
 * the pattern index deliberately keeping a source's FIRST declaration (the
 * lexer's declaration-order tie-break). A same-named re-registration would
 * overwrite the `types` entry while leaving the reverse indexes pointing at
 * the PRIOR instance — a stale mapping the lookups cannot surface (the
 * indexes key by variant/observer/pattern names, not by type name, so
 * "remove the old entries for this type name" has no sound implementation
 * without a full index rebuild, and a silent first-pick is the ambiguity the
 * tie-break exists to name). Every call site constructs a fresh registry per
 * harness (fixtures, per-test setups, the shared-store memo keys by registry
 * identity) — replacement is not a supported operation, so it is an error,
 * not a hazard.
 *
 * Cross-type NAME collisions (two distinct types declaring the same VARIANT
 * or OBSERVER name) are NOT rejected here — the last registration wins that
 * reverse-lookup key, and the certificate machinery treats the collision as
 * a loud failure when it matters (the certified-prefix construction
 * validates the constructed value's carrier against the declaring type). The
 * pattern index keeps first-declaration-wins, the one key whose tie-break
 * the lexer's own resolution documents.
 */
export class TypeRegistryError extends Error {
    constructor(message: string) {
        super(message)
        this.name = "TypeRegistryError"
    }
}

export class TypeRegistry {
    private readonly types = new Map<string, DataType | CodataType>()
    /**
     * Variant name → every REGISTERED carrier whose lineage declares it, in
     * registration order.
     *
     * An array rather than a single entry because a name reaches more than one
     * carrier in two legitimate ways: a comb child inherits a parent's variant
     * (`allVariants` walks the chain, so the variant belongs to both), and two
     * unrelated carriers can pick the same name. The second is a real collision,
     * not an error at REGISTRATION time — a type is registered independently of
     * the types around it — so the index records every carrier and leaves the
     * answer to `lookupVariant`, which asks first whether the name is DECLARED or
     * merely inherited, and only then whether ancestry picks one carrier.
     *
     * A single-entry map cannot represent either: the second registrant
     * overwrites the first, so the collision is unrepresentable and the answer
     * is whatever registered last (`overview.md` §12.78).
     */
    private readonly variantIndex = new Map<string, DataType[]>()
    private readonly observerIndex = new Map<string, CodataType[]>()
    private readonly patternIndex = new Map<string, DataType>()

    /**
     * The registered type's DECLARED patterns as CANONICAL sources — the
     * indexing vocabulary, defined in exactly one place. A `DataType` walks
     * `allPatterns()` (the parent chain — comb inheritance: a comb child
     * whose PARENT declared the pattern is equally a declaring carrier,
     * mirroring the variant walk's `allVariants()`); a `DataType` has
     * no parent chain, so its own slot is the whole language. Rendering
     * through `patternToString` (the round-trip normalization) is part of
     * this contract: every index key is canonical, so the reverse lookup and
     * the term gates agree on the identity without per-site normalization.
     */
    private canonicalPatternSourcesOf(
        type: DataType,
    ): readonly string[] {
        // The carrier's full lineage language: own slot + ancestors (comb
        // inheritance — the same member set the fold gates read).
        return type.allPatterns().map((p) => patternToString(p))
    }

    /**
     * Register a type. A type whose NAME is already registered is rejected —
     * registration is final (see the class doc).
     *
     * @throws TypeRegistryError when the name is already registered.
     */
    register(type: DataType | CodataType): void {
        if (this.types.has(type.name)) {
            throw new TypeRegistryError(
                `"${type.name}" is already registered — registration is final; ` +
                    "construct a fresh TypeRegistry for a revised type set",
            )
        }
        this.types.set(type.name, type)
        // Index variants for reverse lookup. Appending, never replacing: two
        // carriers declaring one name is representable here, and `lookupVariant`
        // is what decides whether that is inheritance or a collision.
        if (type instanceof DataType) {
            for (const variant of type.allVariants()) {
                const declarers = this.variantIndex.get(variant.name)
                if (declarers === undefined) {
                    this.variantIndex.set(variant.name, [type])
                } else if (!declarers.includes(type)) {
                    declarers.push(type)
                }
            }
        }
        // Index observers for reverse lookup. Appending, never replacing, for the
        // same reason the variant walk above does: a codata child inherits a
        // parent's observer, and two unrelated carriers can pick one name, so the
        // index holds every carrier and `lookupObserver` decides between them.
        if (type instanceof CodataType) {
            for (const observer of type.allObservers()) {
                const declarers = this.observerIndex.get(observer.name)
                if (declarers === undefined) {
                    this.observerIndex.set(observer.name, [type])
                } else if (!declarers.includes(type)) {
                    declarers.push(type)
                }
            }
        }
        // Index patterns for reverse lookup: the pattern's canonical source
        // (the shared `canonicalPatternSourcesOf` vocabulary) maps to its
        // type. Two claim disciplines meet here, and the INHERITANCE one
        // wins: a subtype carrier RE-CLAIMS a pattern its lineage declares,
        // replacing an ancestor's index entry — the index owner is the
        // MOST-SPECIFIC registered carrier, so `match("…")` for an inherited
        // pattern introduces a token of the most specific registered carrier
        // (the comb subtyping direction makes that token valid everywhere
        // the ancestor's would be: child <: parent). A NON-lineage collision
        // (two unrelated types declaring the identical pattern) keeps the
        // first-declaration tie-break — the ambiguity the surface
        // declaration machinery must reject; at the core layer the first
        // declaration wins, deterministically. The lineage test (is the
        // previous owner an ancestor of the new registrant?) is what
        // separates an inheritance re-claim from a genuine collision.
        // A mixed carrier indexes BOTH its member kinds: the variant walk
        // above AND the pattern walk here — a mixed `data Color { Red,
        // Green, Blue, #[A-F0-9]{6} }` is reachable from both dispatches.
        if (type instanceof DataType) {
            for (const source of this.canonicalPatternSourcesOf(type)) {
                const existing = this.patternIndex.get(source)
                if (existing === undefined) {
                    this.patternIndex.set(source, type)
                    continue
                }
                // Re-claim: the new registrant is a DESCENDANT of the
                // indexed owner (the owner's lineage contains the pattern
                // AND the new type's chain passes through it) — the most
                // specific carrier takes ownership, so the introduction
                // form's carrier name follows the term's expected carrier.
                // Anything else (a sibling collision) leaves the first
                // declaration standing.
                if (
                    type instanceof DataType && existing instanceof DataType &&
                    this.isAncestorOf(existing, type)
                ) {
                    this.patternIndex.set(source, type)
                }
            }
        }
    }

    /**
     * Whether `ancestor` is in `type`'s parent chain — the lineage test that
     * separates inheritance from collision. Two callers: the pattern re-claim
     * (a subtype's registration re-points inherited patterns to itself; a
     * collision between unrelated carriers does not re-point) and
     * `lineageCarrier` (the most specific carrier answers a variant name its
     * family declares). Chain identity is object identity (`parent` links are
     * published instances).
     *
     * The walk itself lives in `types.ts` (`descendsFrom`), because the subtype
     * relation asks the same question and one definition serves both: a
     * re-claim and a subtype premise that disagreed about lineage would be the
     * same defect in two places.
     */
    private isAncestorOf(
        ancestor: DataType | CodataType,
        type: DataType | CodataType,
    ): boolean {
        // Strict: a carrier does not re-claim its own entry, only an ancestor's.
        return type !== ancestor && descendsFrom(type, ancestor)
    }

    lookup(name: string): DataType | CodataType | undefined {
        return this.types.get(name)
    }

    /**
     * Reverse lookup: the DataType one bare variant name denotes.
     *
     * A name two unrelated carriers declare denotes neither — no carrier is
     * right for the other, so the term must name its carrier (the `#T Cₖ(…)`
     * form, `lc.md` §2.2). Silently returning either is what made a value's
     * identity follow declaration order (`overview.md` §12.78).
     *
     * See `variantPool` for which carriers are asked, and `pickOneOrInherited`
     * for how several are reduced to one.
     */
    lookupVariant(variantName: string): DataType | undefined {
        return this.pickOneOrInherited(this.variantPool(variantName))
    }

    /**
     * Reverse lookup: the CodataType one bare observer name denotes.
     *
     * The question `lookupVariant` asks, for the same reasons — the most specific
     * declaring carrier answers, and a name two unrelated carriers declare
     * denotes neither. An OBSERVATION does not ask this question: see
     * `lookupObserverOf`.
     */
    lookupObserver(observerName: string): CodataType | undefined {
        return this.pickOneOrInherited(this.observerPool(observerName))
    }

    /**
     * The codata type `T-Obs` reads `observerName` out of, given that the
     * scrutinee has type `scrutinee`.
     *
     * The scrutinee's own declaration answers when it declares the observer;
     * otherwise a carrier the scrutinee INHABITS does (`lc.md` §5.3). Asking `T`
     * first is what keeps a narrowed observer at its own carrier, since
     * `S-Codata-Depth` makes the narrowing child the SUBTYPE.
     *
     * The fallback filters the declaring pool by inhabitance rather than asking
     * `lookupObserver`, and that is deliberate: `lookupObserver` refuses a name
     * two unrelated carriers declare, which is right for a name WITHOUT a
     * receiver and wrong here — a `⊥` scrutinee inhabits every carrier.
     *
     * The inhabitance judgement is injected because this module must not own a
     * second copy of the subtype relation (`lc.md` §4), on the same principle
     * `ops.ts` follows for well-formedness.
     */
    lookupObserverOf(
        scrutinee: Type,
        observerName: string,
        inhabitedBy: (carrier: CodataType) => boolean,
    ): CodataType | undefined {
        // `T`: the scrutinee's own declaration answers, narrowing included.
        if (
            scrutinee instanceof CodataType &&
            scrutinee.observers.some((observer) => observer.name === observerName)
        ) {
            return scrutinee
        }
        // Otherwise a carrier the scrutinee inhabits. For a lineage that is the
        // declaration `allObservers` lets the scrutinee see, and a carrier it
        // does not inhabit is excluded, so an unrelated declarer cannot answer.
        const inhabited = this.observerPool(observerName).filter(inhabitedBy)
        if (inhabited.length === 0) return undefined
        // More than one inhabitant is `⊥`: `S-Bot` is the only way to inhabit
        // two unrelated carriers. Which one answers is unobservable — the
        // conclusion is `⊥` by nothing propagation, before any observer type is
        // read — so the premise asks only that SOME carrier declares the name.
        return inhabited[0]
    }

    /**
     * The carriers that declare a variant name — or, when none declares it,
     * the carriers that merely inherit it.
     *
     * The second half is a real case, not a convenience: a child may be the only
     * registered member of its family, and the names its base declares must
     * still resolve. Declaration is asked first because inheriting a name is not
     * declaring one.
     */
    private variantPool(variantName: string): readonly DataType[] {
        return this.declaringPool(
            variantName,
            this.variantIndex,
            (carrier) => carrier.variants,
        )
    }

    /** The observer counterpart of `variantPool`, over the same rule. */
    private observerPool(observerName: string): readonly CodataType[] {
        return this.declaringPool(
            observerName,
            this.observerIndex,
            (carrier) => carrier.observers,
        )
    }

    /**
     * The one carrier a pool denotes: its single member, or the most specific of
     * several. `undefined` for an empty pool and for one whose members are
     * unrelated — no bare name is right for either.
     */
    private pickOneOrInherited<T extends DataType | CodataType>(
        pool: readonly T[],
    ): T | undefined {
        if (pool.length === 0) return undefined
        if (pool.length === 1) return pool[0]
        return this.lineageCarrier(pool)
    }

    /**
     * The carriers a bare name is answered from, in registration order.
     *
     * The declared ones when any carrier declares it, otherwise the carriers
     * that merely inherit it — the fallback exists so registering one member of
     * a family still resolves the names that family declares. See
     * `lookupVariant` for why declaration is asked first.
     *
     * Shared by both reverse indexes: `own` is the carrier's OWN member slot
     * (`variants` / `observers`), so "declares" means the carrier's own
     * declaration and never an ancestor's.
     */
    private declaringPool<T extends DataType | CodataType>(
        name: string,
        index: ReadonlyMap<string, T[]>,
        own: (carrier: T) => readonly { readonly name: string }[],
    ): readonly T[] {
        const carriers = index.get(name)
        if (carriers === undefined) return []
        const declaring = carriers.filter((carrier) =>
            own(carrier).some((member) => member.name === name)
        )
        return declaring.length > 0 ? declaring : carriers
    }

    /**
     * The most specific carrier among a pool, or `undefined` when they are
     * unrelated.
     *
     * "Most specific" is the one every other member descends from, which is the
     * comb-inheritance answer: a child re-declaring an inherited member owns it,
     * because the child's value is equally a parent's. The search runs over the
     * pool rather than over each candidate's whole family, so a registration
     * order cannot decide it (the defect `patternIndex`'s re-claim had to add a
     * lineage test to avoid).
     *
     * `undefined` means the pool is not one lineage — at least two members have
     * no ancestry relation, so no single carrier is right for both.
     */
    private lineageCarrier<T extends DataType | CodataType>(
        declarers: readonly T[],
    ): T | undefined {
        for (const candidate of declarers) {
            if (
                declarers.every((other) =>
                    other === candidate || this.isAncestorOf(other, candidate)
                )
            ) {
                return candidate
            }
        }
        return undefined
    }

    /**
     * Reverse lookup: find the type that declares a pattern by its
     * canonical source. The key is `patternToString`'s rendering (the
     * round-trip normalization), so a caller's source string must be in the
     * same canonical form — the `match("…")` form's payload parses through
     * `parsePattern` and compares canonically, so two spellings of one AST
     * (`[0123456789]` and `[0-9]`) agree.
     *
     * Returns the FIRST type that registered the pattern (registration order —
     * the lexer's declaration-order tie-break, `surface-syntax.md` §1.3).
     * A `DataType` whose declaration carries pattern members resolves here
     * too (Stage-1: the two carrier shapes coexist until absorption).
     *
     * The returned owner is the INDEX owner — the registration-order pick —
     * NOT necessarily the carrier a term's fold names: a comb child whose
     * PARENT declared the pattern inherits it (`allPatterns`), so
     * pattern-carrier MEMBERSHIP on a specific carrier is answered by
     * `declaresPattern` below. Consumers that ask "which type owns this
     * pattern" (the introduction form's carrier name) read the index;
     * consumers that ask "can THIS carrier handle this pattern" (the fold
     * handler gates) read the lineage predicate — the two questions have
     * different answers under comb inheritance, and conflating them is what
     * breaks a child-carrier fold over an inherited pattern.
     */
    lookupPatternSource(patternSource: string): DataType | undefined {
        return this.patternIndex.get(patternSource)
    }

    /**
     * Whether the given carrier's lineage DECLARES the pattern — the
     * membership test the fold-path gates read. A carrier handles an
     * inherited pattern: its own slot, or any ancestor's (the same chain
     * `allPatterns` walks, and the same rule the variant fold applies —
     * `findVariant` searches the parent chain, so a comb child's fold
     * handles an inherited variant; the pattern side must agree). The
     * `DataType` arm is exact: its own slot is its whole language.
     * The canonical comparison mirrors the index's key normalization.
     */
    declaresPattern(type: DataType, canonicalSource: string): boolean {
        return type.findPattern(canonicalSource) !== undefined
    }
}

// ── Abstract LC grammar ───────────────────────────────────────────────────────

/**
 * Abstract LC grammar. Defines the shared productions for parsing LC terms.
 *
 * Subclasses implement abstract semantic-action methods to choose the
 * representation (AST, Type, Value) — the Bracha pattern from stlc.ts.
 *
 * The `registry` provides named types (Stack, Stream, etc.) that the grammar
 * resolves during parsing.
 */
// deno-lint-ignore no-explicit-any
@invariant((self: AbstractLC<any>) => self.start() !== undefined)
export abstract class AbstractLC<S extends LCShape> extends Grammar<S> {
    /** The type registry, set before parsing. */
    protected registry: TypeRegistry = new TypeRegistry()

    /** The operation registry (Ω), set before parsing. */
    protected opRegistry: OpRegistry = new OpRegistry()

    /** Set the type registry before parsing. */
    setRegistry(registry: TypeRegistry): this {
        this.registry = registry
        return this
    }

    /** Set the operation registry (Ω) before parsing. */
    setOpRegistry(opRegistry: OpRegistry): this {
        this.opRegistry = opRegistry
        return this
    }

    /**
     * The source text the current parse is reading, and the base offset of
     * that parse within it.
     *
     * A production that re-parses a spanned REGION passes the text to
     * `_forward` and stores captured spans as `span.start + _inputOffset`, so
     * whichever entry point drives the parse must have set both first. There
     * are three such entry points — `parse`, `parseToTree`, and a subclass's
     * `parseWith` — and they do not share a driver, so this class sets both at
     * the seams it owns and a subclass's `parseWith` reaches the same one.
     * Missing any leaves a handler-body re-parse slicing the wrong text, which
     * rejects a term the other entry points accept.
     */
    protected sourceText: string = ""

    /** Base offset of the current parse within {@link sourceText}. */
    protected _inputOffset: number = 0

    /**
     * A span captured during the current parse, made ABSOLUTE.
     *
     * A re-parse reports offsets relative to the substring it read, so every
     * captured span is rebased by the offset the re-parse was running under.
     * One definition keeps the seven capture sites from drifting apart.
     */
    protected absoluteSpan(span: Span): Span {
        return {
            start: span.start + this._inputOffset,
            end: span.end + this._inputOffset,
        }
    }

    /**
     * Re-parse a spanned region of `source` with the parse state switched to it,
     * restoring the enclosing state afterwards.
     *
     * The three states — the text, the offset, and the re-parse itself — travel
     * together: a caller that changed one without the others would slice the
     * wrong text or store a span at the wrong base. A `finally` restores them,
     * so a throw inside the region cannot leak its window outward.
     */
    protected withSource<T>(source: string, offset: number, body: () => T): T {
        const savedSource = this.sourceText
        const savedOffset = this._inputOffset
        this.sourceText = source
        this._inputOffset = offset
        try {
            return body()
        } finally {
            this.sourceText = savedSource
            this._inputOffset = savedOffset
        }
    }

    /**
     * Record the text and reset the offset before it reaches the engine —
     * `parse` and `parseWith`.
     *
     * This is the OUTER-entry seam. A re-parse during a parse does not come
     * through here: a production re-parses a region with `_forward`, which takes
     * the text and the absolute offset as arguments and reads the fields the
     * re-parse is already running under. Resetting on entry is therefore safe —
     * nothing mid-parse depends on state this clears. A future caller that
     * started a nested parse would have to preserve both fields around it.
     */
    protected override _parseWith<T>(input: string, start: Parser<T>): Set<T> {
        return this.withSource(input, 0, () => super._parseWith(input, start))
    }

    /** Record the text and reset the offset before it reaches the engine — `parseToTree`. */
    override parseToTree(
        input: string,
    ): { readonly forest: Set<S[keyof S]>; readonly trees: readonly DerivationTree[] } {
        return this.withSource(input, 0, () => super.parseToTree(input))
    }

    // ── Abstract semantic actions ─────────────────────────────────────────────

    protected abstract lam(param: string, type: Type, body: S["expr"]): S["expr"]
    protected abstract app(fn: S["atom"], arg: S["atom"]): S["expr"]
    protected abstract let_(name: string, type: Type, def: S["expr"], body: S["expr"]): S["expr"]
    protected abstract varRef(name: string, ctx: unknown): S["atom"]
    protected abstract paren(e: S["expr"]): S["atom"]
    protected abstract variantCon(name: string, args: S["atom"][]): S["atom"]

    /**
     * A construction that names its carrier: `#Owner Variant(args)`.
     *
     * The default delegates to `variantCon`, which is correct for a subclass
     * whose atom does not resolve a carrier. The cost summary is the one such
     * subclass: it records a `provenance` naming the constructor, and the
     * carrier plays no part in a cost. Every subclass that CAN carry the
     * carrier does — the type checker and the evaluator use the named type, and
     * the derivation fragment records its name on the node so the term renders
     * back to the same spelling.
     *
     * The default keeps the bare and qualified forms agreeing for a subclass
     * that does not distinguish them, which is what makes the new production
     * additive rather than a second behaviour to keep in step.
     */
    protected variantConOwner(_owner: DataType, name: string, args: S["atom"][]): S["atom"] {
        return this.variantCon(name, args)
    }

    protected abstract obs(scrutinee: S["atom"], observerName: string): S["expr"]
    /**
     * A fold handler arm — ONE discriminated record for both member kinds
     * (the merged fold form, lc.md §5.2): a VARIANT arm carries the
     * constructor name and its field bindings; a PATTERN arm carries the
     * pattern's CANONICAL source (the same `patternToString` identity the
     * introduction form carries, so dispatch and exhaustiveness key on
     * canonical form everywhere). Exactly one of the two payloads is
     * present — the `kind` tag is the record's discriminant.
     */
    protected abstract fold(
        dataType: DataType,
        scrutinee: S["expr"],
        handlers: (
            | { kind: "variant"; variantName: string; bindings: string[]; body: S["expr"] }
            | { kind: "pattern"; patternSource: string; body: S["expr"] }
        )[],
        resultType: Type,
    ): S["expr"]
    protected abstract unfold(
        codataType: CodataType,
        seed: S["expr"],
        generators: { observerName: string; body: S["expr"] }[],
        seedType: Type,
    ): S["expr"]
    protected abstract typeAbs(tyVar: string, bound: Type, body: S["expr"]): S["expr"]
    protected abstract typeApp(body: S["expr"], argType: Type): S["expr"]
    protected abstract cofold(
        codataType: CodataType,
        scrutinee: S["expr"],
        handler: { observerName: string; bindings: string[]; body: S["expr"] },
        resultType: Type,
    ): S["expr"]
    protected abstract opApp(opName: string, args: S["atom"][]): S["atom"]

    /**
     * A matched token: `Ident` resolving to a registered `DataType`.
     * The action receives both the type name and the raw matched text (they
     * coincide in this grammar-based lexer — the token's source IS its
     * content; a richer lexer would pass the lexed span's text here).
     */
    protected abstract matchedToken(carrier: DataType, text: string): S["atom"]

    /**
     * A pattern-matched construction: `match("p")` — the explicit introduction
     * form for a pattern-matched data type (T-Pattern, lc.md §5.1). The action
     * receives the type the declared pattern belongs to, the pattern's
     * CANONICAL source (`patternToString` — the declared pattern's identity,
     * so two spellings of one AST yield identical tokens), and the raw
     * spelling the term carried (diagnostics). The premises (the pattern is
     * declared on a registered `DataType`, anchored, and its type
     * references resolve) are enforced by `patternMatchProd`'s gate before
     * this action is reached.
     */
    protected abstract matchedPattern(
        carrier: DataType,
        patternSource: string,
        rawSource: string,
    ): S["atom"]

    // ── Context extension hook (for type checker / evaluator subclasses) ──────

    protected extendCtx(ctx: unknown, _name: string, _type: Type): unknown {
        return ctx // no-op for AST builder
    }

    /**
     * Extend the context for a pattern-fold handler's fixed `match` binding
     * (lc.md §5.2b's `tᵢ : Token → σ`). The binding carries the handler's
     * CANONICAL pattern source alongside the Token type, so a subclass can
     * bind the TOKEN's identity (its per-pattern size variable
     * `token(T:<p>)`), not just the kind. The base returns the plain
     * `extendCtx(ctx, "match", Token)` extension (the checker's shape — the
     * binding's Γ type is Token); the cost engine overrides this to give the
     * binding its pattern-specific size identity (the same variable
     * `matchedPattern`'s cost summary produces — a body that references
     * `match` keeps the token's size/dispatch identity).
     */
    protected patternFoldBinding(
        ctx: unknown,
        _dataTypeName: string,
        _canonicalSource: string,
    ): unknown {
        return this.extendCtx(ctx, "match", Token)
    }

    /**
     * Whether `name` is bound as a TERM VARIABLE in the inherited context
     * (Γ for the type checker, ρ for the evaluator). The base grammar has no
     * term context, so this returns `false`.
     *
     * Consumed by `patternTokenProd`: the token branch is ordered BEFORE the
     * variable branch, so a registered pattern-type name would shadow a
     * bound variable of the same name — the gate consults this hook to fall
     * through to `varProd` whenever the name is a live term variable, which
     * keeps T-Var/E-Var reachable for PascalCase names.
     */
    protected nameBound(_name: string, _ctx: unknown): boolean {
        return false
    }

    /**
     * Extract the type-variable context (Δ) from the inherited context.
     * The base grammar has no Δ, so this returns an empty TypeVarEnv.
     * Subclasses that track Δ (e.g. the type checker) override this to
     * return the Δ portion of their context.
     */
    protected typeVarCtx(_ctx: unknown): TypeVarEnv {
        return new TypeVarEnv()
    }

    /**
     * Extend the inherited context with an updated type-variable context (Δ).
     * The base grammar has no Δ, so this is a no-op (returns ctx unchanged).
     * Subclasses that track Δ override this to thread the extended Δ through
     * the context.
     */
    protected extendTypeVarCtx(ctx: unknown, _delta: TypeVarEnv): unknown {
        return ctx
    }

    /**
     * Hook for the type of a fold handler's field binding.
     * - AST builder: returns `field.type` (the declared type; a Family field
     *   stays Family — the carrier is the consumer's knowledge).
     * - Type checker: the fixpoint subclass overrides the fold production
     *   entirely (Family fields rebind to σ); this hook is never reached.
     * - Cost engine: returns the fold-recursion marker for Family fields.
     */
    protected foldFieldType(field: Field, _dataType: DataType): Type {
        return field.type
    }

    // ── Type productions ──────────────────────────────────────────────────────

    // σ → τ
    //
    // `delta` (Δ) is the type-variable context, threaded through type
    // productions so `atomType` can resolve bound type variables before the
    // registry. The default empty Δ is used at top level; `typeAbsProd`
    // extends Δ when entering a type-abstraction body.
    @rule
    typeProd(delta: TypeVarEnv = new TypeVarEnv()): Parser<Type> {
        return or(
            seq(this.atomType(delta), this.ws, this.arrow, this.ws, this.typeProd(delta))
                .map(([dom, , , , cod]) => new FunType(dom, cod)),
            this.atomType(delta),
        )
    }

    // → | ->
    protected get arrow(): Parser<string> {
        return or(literal("→"), literal("->"))
    }

    // ( σ )  |  Ident
    //
    // Resolution order: bound type variable (Δ) → built-in → registry → TypeVar.
    // Checking Δ first resolves a bound type variable to a `TypeVar` carrying
    // its declared bound, before consulting built-ins or the registry.
    @rule
    protected atomType(delta: TypeVarEnv = new TypeVarEnv()): Parser<Type> {
        return or(
            seq(char("("), this.ws, this.typeProd(delta), this.ws, char(")"))
                .map(([, , t]) => t),
            // `@Token` — the core-owned raw-text type. The sigil is what makes
            // the name unspellable as a declaration (`typeName` admits only
            // `[A-Z][A-Za-z0-9_]*`), so a user's `data Token` is a different
            // type rather than a capture of this one.
            seq(char("@"), literal("Token")).map(() => Token),
            this.typeName.map((name) => {
                // Bound type variable — resolve via Δ, carrying the declared bound
                const tyVarBound = delta.lookup(name)
                if (tyVarBound) return new TypeVar(name, tyVarBound)
                // Built-in lattice bounds
                if (name === "Any") return Any
                if (name === "Nothing") return Nothing
                // Resolve type name from registry
                const resolved = this.registry.lookup(name)
                if (resolved) return resolved
                // Unknown type name — return as a TypeVar (for type variables)
                return new TypeVar(name, Any)
            }),
        )
    }

    // Ident
    @rule
    protected get typeName(): Parser<string> {
        return seq(this.typeIdentFirst, this.typeIdentRest)
            .map(([h, t]) => h + t)
    }

    protected get typeIdentFirst(): Parser<string> {
        return pred((c) => c >= "A" && c <= "Z", "<Type-letter>")
    }

    // identRest
    @rule
    protected get typeIdentRest(): Parser<string> {
        return or(
            seq(this.typeIdentChar, this.typeIdentRest).map(([c, cs]) => c + cs),
            epsilon(""),
        )
    }

    protected get typeIdentChar(): Parser<string> {
        return pred(
            (c) =>
                (c >= "A" && c <= "Z") || (c >= "a" && c <= "z") || (c >= "0" && c <= "9") ||
                c === "_",
            "<type-char>",
        )
    }

    // ── Term productions ──────────────────────────────────────────────────────

    @rule
    exprProd(ctx: unknown): Parser<S["expr"]> {
        return or(
            this.lambdaProd(ctx),
            this.typeAbsProd(ctx),
            this.letProd(ctx),
            this.foldProd(ctx),
            this.unfoldProd(ctx),
            this.cofoldProd(ctx),
            this.obsProd(ctx),
        )
    }

    // λx:σ. t  (or \x:σ. t)
    @rule
    protected lambdaProd(ctx: unknown): Parser<S["expr"]> {
        return seq(
            this.lambdaHead,
            this.ident,
            this.ws,
            char(":"),
            this.ws,
            this.typeProd(this.typeVarCtx(ctx)),
            this.ws,
            char("."),
            this.ws,
        ).bind(([, param, , , , ty]) => {
            assert(typeof param === "string", "lambda param must be a string")
            assert(ty !== undefined, "lambda type must be defined")
            return this.exprProd(this.extendCtx(ctx, param, ty))
                .map((body) => this.lam(param, ty, body))
        })
    }

    protected get lambdaHead(): Parser<string> {
        return or(char("λ"), char("\\"))
    }

    // Λα <: σ. t  (type abstraction — ^ or Λ)
    //
    // The type-variable binder uses `typeName` (uppercase-first), matching the
    // type-position grammar (`atomType` resolves via `typeName`). This lets a
    // bound type variable be referenced in a type annotation: `^A <: Any. \x:A. x`.
    // The bound type variable is added to Δ (type-variable context) so that
    // references inside the body resolve to a `TypeVar` carrying the declared
    // bound. The bound σ is parsed under the *outer* Δ (the variable is not in
    // scope in its own bound).
    //
    // The binder is validated: it must not be a built-in type name (`Any`,
    // `Nothing`, `Token`) or a registered type name. Binding such a name would
    // shadow a real type inside the body, which is misleading even with
    // lexical scoping. The term is rejected (empty parse forest) instead.
    @rule
    protected typeAbsProd(ctx: unknown): Parser<S["expr"]> {
        const delta = this.typeVarCtx(ctx)
        return seq(
            or(char("^"), literal("Λ")),
            this.typeName,
            this.ws,
            this.kw("<:"),
            this.ws,
            this.typeProd(delta),
            this.ws,
            char("."),
            this.ws,
        ).bind(([, tyVar, , , , bound]) => {
            assert(typeof tyVar === "string", "type var must be a string")
            assert(bound !== undefined, "type bound must be defined")
            if (this.isReservedTypeName(tyVar)) {
                return empty<S["expr"]>()
            }
            const bodyDelta = delta.extend(tyVar, bound)
            return this.exprProd(this.extendTypeVarCtx(ctx, bodyDelta))
                .map((body) => this.typeAbs(tyVar, bound, body))
        })
    }

    /**
     * Check whether `name` is a reserved type name — one of the lattice bounds
     * or a registered type. Binding such a name as a type variable would shadow a
     * real type, which is misleading even with lexical scoping.
     *
     * `@Token` is not listed: it is not a `typeName` at all, so it can never be
     * bound as a variable in the first place.
     */
    protected isReservedTypeName(name: string): boolean {
        return name === "Any" || name === "Nothing" ||
            this.registry.lookup(name) !== undefined
    }

    // cofold [T] e { o₁(x₁) → t, ... }
    @rule
    protected cofoldProd(ctx: unknown): Parser<S["expr"]> {
        return seq(
            this.kw("cofold"),
            this.ws1,
            char("["),
            this.ws,
            this.typeProd(this.typeVarCtx(ctx)),
            this.ws,
            char("]"),
            this.ws,
        ).bind(([, , , , ty]) => {
            assert(ty instanceof CodataType, "cofold type must be a CodataType")
            const codataType = ty as CodataType
            return this.exprProd(ctx)
                .bind((scrutinee) =>
                    seq(this.ws, char("{"), this.ws)
                        .bind(() =>
                            this.cofoldHandler(codataType, ctx)
                                .bind((handler) =>
                                    seq(this.ws, char("}"))
                                        .map(() => this.cofold(codataType, scrutinee, handler, Any))
                                )
                        )
                )
        })
    }

    // oⱼ(xⱼ) → t  (cofold handler)
    @rule
    protected cofoldHandler(
        codataType: CodataType,
        ctx: unknown,
    ): Parser<{ observerName: string; bindings: string[]; body: S["expr"] }> {
        return seq(
            this.ident,
            this.ws,
            char("("),
            this.ws,
            sepBy(this.ident, this.ws1),
            this.ws,
            char(")"),
            this.ws,
            this.arrow,
            this.ws,
        ).bind(([obsName, , , , bindings]) => {
            const observer = codataType.findObserver(obsName)
            if (!observer) {
                return empty<
                    { observerName: string; bindings: string[]; body: S["expr"] }
                >()
            }
            const bindingList = (bindings as string[] | undefined) ?? []
            let extendedCtx = ctx
            for (let i = 0; i < bindingList.length; i++) {
                extendedCtx = this.extendCtx(extendedCtx, bindingList[i]!, Any)
            }
            return this.exprProd(extendedCtx)
                .map((body) => ({ observerName: obsName, bindings: bindingList, body }))
        })
    }

    // let x:σ = t in t
    @rule
    protected letProd(ctx: unknown): Parser<S["expr"]> {
        return seq(
            this.kw("let"),
            this.ws1,
            this.ident,
            this.ws,
            char(":"),
            this.ws,
            this.typeProd(this.typeVarCtx(ctx)),
            this.ws,
            char("="),
            this.ws,
        ).bind(([, , name, , , , ty]) => {
            return this.exprProd(ctx)
                .map((def) => ({ name, ty, def }))
                .bind(({ name, ty, def }) =>
                    seq(this.ws1, this.kw("in"), this.ws1)
                        .bind(() =>
                            this.exprProd(this.extendCtx(ctx, name, ty))
                                .map((body) => this.let_(name, ty, def, body))
                        )
                )
        })
    }

    // fold [T] e { C(x₁ x₂) → t, ... }
    @rule
    protected foldProd(ctx: unknown): Parser<S["expr"]> {
        return seq(
            this.kw("fold"),
            this.ws1,
            char("["),
            this.ws,
            this.typeProd(this.typeVarCtx(ctx)),
            this.ws,
            char("]"),
            this.ws,
        ).bind(([, , , , ty]) => {
            // The annotation must be a DataType (ONE fold form — the merged
            // production owns both member kinds via the handler alternation).
            // A wrong-kind annotation (e.g. `fold [Stream] ...` — codata)
            // REJECTS the branch like any other failed premise — an `assert`
            // here would throw out of the parse instead of rejecting it (the
            // caller-bug guard lives on the checker's/evaluator's action
            // overrides, where the premise is formally owned).
            if (!(ty instanceof DataType)) {
                return empty<S["expr"]>()
            }
            const dataType = ty
            return this.exprProd(ctx)
                .bind((scrutinee) =>
                    seq(this.ws, char("{"), this.ws)
                        .bind(() =>
                            this.foldHandlers(dataType, ctx)
                                .bind((handlers) =>
                                    seq(this.ws, char("}"))
                                        .map(() => this.fold(dataType, scrutinee, handlers, Any))
                                )
                        )
                )
        })
    }

    // Fold handlers: C(x₁ x₂) → t, ...
    // Fold handlers — ONE alternation over both member kinds (the merged
    // fold form, lc.md §5.2): a variant head `C(x₁ x₂) → t` OR a pattern head
    // `match("pᵢ") → t`. The two heads are lexically disjoint (PascalCase+
    // paren vs `match`+paren), so an `or` is unambiguous. Each head produces
    // its OWN discriminated record — the `kind` tag is the action's
    // dispatch, per-arm premises live on the heads (exactly the per-arm
    // premise shape the reviewer's thread Fc asks the merged rule to
    // enforce).

    @rule
    protected foldHandlers(
        dataType: DataType,
        ctx: unknown,
    ): Parser<
        (
            | { kind: "variant"; variantName: string; bindings: string[]; body: S["expr"] }
            | { kind: "pattern"; patternSource: string; body: S["expr"] }
        )[]
    > {
        return sepBy(
            this.foldHandler(dataType, ctx),
            seq(this.ws, char(","), this.ws),
        )
    }

    // C(x₁ x₂) → t  |  match("pᵢ") → tᵢ  (fold handler — the alternation)
    @rule
    protected foldHandler(
        dataType: DataType,
        ctx: unknown,
    ): Parser<
        { kind: "variant"; variantName: string; bindings: string[]; body: S["expr"] } | {
            kind: "pattern"
            patternSource: string
            body: S["expr"]
        }
    > {
        return or(
            // The variant head: PascalCase + tight paren + bindings. Ordered
            // FIRST — a variant name can never be `match` (reserved-shape:
            // `match` is camelCase), so the order is documentation, not
            // correctness.
            seq(
                this.variantName,
                this.ws,
                char("("),
                this.ws,
                sepBy(this.ident, this.ws1),
                this.ws,
                char(")"),
                this.ws,
                this.arrow,
                this.ws,
            ).bind(([vName, , , , bindings]): Parser<
                { kind: "variant"; variantName: string; bindings: string[]; body: S["expr"] } | {
                    kind: "pattern"
                    patternSource: string
                    body: S["expr"]
                }
            > => {
                const variant = dataType.findVariant(vName)
                if (!variant) {
                    return empty<
                        {
                            kind: "variant"
                            variantName: string
                            bindings: string[]
                            body: S["expr"]
                        }
                    >()
                }
                const bindingList = (bindings as string[] | undefined) ?? []
                // Extend context with bindings
                let extendedCtx = ctx
                for (let i = 0; i < bindingList.length; i++) {
                    const field = variant.fields[i]
                    if (field) {
                        extendedCtx = this.extendCtx(
                            extendedCtx,
                            bindingList[i]!,
                            this.foldFieldType(field, dataType),
                        )
                    }
                }
                return this.exprProd(extendedCtx)
                    .map((body) => ({
                        kind: "variant" as const,
                        variantName: vName,
                        bindings: bindingList,
                        body,
                    }))
            }),
            // The pattern head: the CONSTRUCTOR (T-Pattern's premise: `input
            // matches pₖ ∈ {pᵢ}`) spelled exactly as the introduction form —
            // the same `match` + tight paren + quoted pattern shape, and the
            // SAME gate walk (`patternTypeName`: parses, anchored, declared
            // on a registered pattern carrier, references resolve). One
            // additional premise: the pattern is declared on THIS fold's
            // carrier — through the LINEAGE, not just the index owner (the
            // same rule `findVariant` gives the variant head; a pattern owned
            // by an unrelated registered type is unmatchable and rejects).
            // The body parses under `match : Token` (lc.md §5.2b: `tᵢ :
            // Token → σ`) — the fixed binding, extended through the binding
            // hook exactly as a variant head's field bindings are.
            seq(
                this.kw("match"),
                char("("), // tight paren — the pattern form's discipline
                this.ws,
                this.patternString,
                this.ws,
                char(")"),
                this.ws,
                this.arrow,
                this.ws,
            ).bind(([, , , patternSource]) => {
                const resolved = this.patternTypeName(patternSource as string)
                if (
                    resolved === undefined ||
                    !this.registry.declaresPattern(dataType, resolved.source)
                ) {
                    return empty<{ kind: "pattern"; patternSource: string; body: S["expr"] }>()
                }
                return this.exprProd(
                    this.patternFoldBinding(ctx, dataType.name, resolved.source),
                ).map((body) => ({
                    kind: "pattern" as const,
                    patternSource: resolved.source,
                    body,
                }))
            }),
        )
    }

    // unfold [T] s { o → t, ... }
    @rule
    protected unfoldProd(ctx: unknown): Parser<S["expr"]> {
        return seq(
            this.kw("unfold"),
            this.ws1,
            char("["),
            this.ws,
            this.typeProd(this.typeVarCtx(ctx)),
            this.ws,
            char("]"),
            this.ws,
        ).bind(([, , , , ty]) => {
            assert(ty instanceof CodataType, "unfold type must be a CodataType")
            const codataType = ty as CodataType
            return this.exprProd(ctx)
                .bind((seed) =>
                    seq(this.ws, char("{"), this.ws)
                        .bind(() =>
                            this.unfoldGenerators(codataType, ctx)
                                .bind((generators) =>
                                    seq(this.ws, char("}"))
                                        .map(() => this.unfold(codataType, seed, generators, Any))
                                )
                        )
                )
        })
    }

    // o → t, ...  (unfold generators)
    @rule
    protected unfoldGenerators(
        codataType: CodataType,
        ctx: unknown,
    ): Parser<{ observerName: string; body: S["expr"] }[]> {
        return sepBy(
            this.unfoldGenerator(codataType, ctx),
            seq(this.ws, char(","), this.ws),
        )
    }

    // o → t  (unfold generator)
    @rule
    protected unfoldGenerator(
        codataType: CodataType,
        ctx: unknown,
    ): Parser<{ observerName: string; body: S["expr"] }> {
        return seq(
            this.ident,
            this.ws,
            this.arrow,
            this.ws,
        ).bind(([obsName]) => {
            const observer = codataType.findObserver(obsName)
            if (!observer) {
                return empty<{ observerName: string; body: S["expr"] }>()
            }
            // Extend context with self: seed type
            const extendedCtx = this.extendCtx(ctx, "self", Any)
            return this.exprProd(extendedCtx)
                .map((body) => ({ observerName: obsName, body }))
        })
    }

    // e.o (observation — postfix dot, zero or more)
    @rule
    protected obsProd(ctx: unknown): Parser<S["expr"]> {
        return seq(
            this.appProd(ctx),
            seq(this.ws, char("."), this.ws, this.ident)
                .map(([, , , obsName]) => obsName)
                .many(),
        ).map(([scrut, obsNames]) =>
            obsNames.reduce(
                (s, obsName) => this.obs(s as unknown as S["atom"], obsName),
                scrut,
            )
        )
    }

    // Application (left-associative, zero or more) + type application t[τ]
    @rule
    protected appProd(ctx: unknown): Parser<S["expr"]> {
        return seq(
            this.typeAppProd(ctx),
            seq(this.ws1, this.typeAppProd(ctx))
                .map(([, arg]) => arg)
                .many(),
        ).map(([first, args]) =>
            args.reduce(
                (fn, arg) => this.app(fn as unknown as S["atom"], arg),
                first,
            )
        )
    }

    // Type application: atom [τ]* (postfix, binds tighter than application)
    @rule
    protected typeAppProd(ctx: unknown): Parser<S["expr"]> {
        return seq(
            this.atomProd(ctx),
            seq(
                this.ws,
                char("["),
                this.ws,
                this.typeProd(this.typeVarCtx(ctx)),
                this.ws,
                char("]"),
            )
                .map(([, , , ty]) => ty)
                .many(),
        ).map(([atom, types]) =>
            types.reduce(
                (s, ty) => this.typeApp(s, ty),
                atom,
            )
        )
    }

    // ( expr )  |  #Owner Variant(args)  |  Ident(args)  |  ident(args)  |  Ident  |  patternToken
    @rule
    protected atomProd(ctx: unknown): Parser<S["atom"]> {
        return or(
            // ( expr )
            seq(char("("), this.ws, this.exprProd(ctx), this.ws, char(")"))
                .map(([, , e]) => this.paren(e)),
            // Qualified variant construction: `#` `Type ␣ Variant(args)`
            this.variantQualifiedProd(ctx),
            // Named operation application: ident(args) — registry-gated, tight paren
            this.opProd(ctx),
            // Variant construction: Ident(args)
            this.variantProd(ctx),
            // Matched token: Ident — gated on the registry (a DataType
            // name) and on the term context (a bound name is a variable)
            this.patternTokenProd(ctx),
            // Pattern-matched construction: match("p") — gated on the registry
            // (a registered type declares the pattern) and the anchoredness
            // premise
            this.patternMatchProd(ctx),
            // Variable
            this.varProd(ctx),
        )
    }

    // Ident — matched token (registry-gated, variable-binding-aware)
    //
    // A bare PascalCase atom whose name resolves to a registered
    // `DataType` is a matched token: the sole inhabitant of a
    // pattern-matched type (T-Token, lc.md §2.3 — the bare atom is the token
    // introduction the abstract notation writes as `match(pₖ)`). Gated on the registry —
    // like `opProd`'s Ω gate — and on the term context via `nameBound`: a
    // name bound as a term variable (Γ/ρ) is a VARIABLE reference, not a
    // token — the branch falls through to `varProd` so T-Var/E-Var stays
    // reachable for PascalCase names (a bound `NatPat` variable must type as
    // its Γ type, not as the pattern type the registry happens to hold).
    // An unresolved name also falls through, keeping the grammar's ambiguity
    // surface unchanged.
    //
    // Ordered AFTER `variantProd`: `Ident(args)` is tried first, so a
    // pattern-typed name used as a constructor attempt fails here rather
    // than being mis-lexed as a token.
    @rule
    protected patternTokenProd(ctx: unknown): Parser<S["atom"]> {
        return this.variantName.bind((name) => {
            if (this.nameBound(name, ctx)) {
                return empty<S["atom"]>()
            }
            const resolved = this.registry.lookup(name)
            // The dual-accept gate: a registered DataType, or a data
            // type whose declaration (through its parent chain — comb
            // inheritance) carries pattern members (a mixed carrier's token
            // atom reads as its token — the same reading DataType's
            // atoms took). A variant-only carrier is not a token type. The
            // shared guard is the ONE member-shape definition.
            if (!isPatternCarrierType(resolved)) {
                return empty<S["atom"]>()
            }
            // The carrier INSTANCE rides along, not its name: a value answers
            // which type it inhabits (`design-decisions.md`, "A value carries
            // the identity of the type it inhabits").
            return epsilon(name).map(() => this.matchedToken(resolved as DataType, name))
        })
    }

    // match("p") — pattern-matched construction (T-Pattern, lc.md §5.1)
    //
    // The explicit introduction form for a pattern-matched data type: the
    // constructor is the PATTERN ITSELF (lc.md §5.1 — `input matches pₖ ∈
    // {pᵢ}`), carried as a quoted pattern source. The bare `Ident` token atom
    // (`patternTokenProd`) is the lexer's registry-gated reading (any name the
    // registry holds); this form additionally PROVES its pattern is one of the
    // type's declared constructor patterns.
    //
    // `match` is camelCase + a tight paren — the op-application shape — but Ω
    // can never hold the name (`BUILTIN_CALL_FORMS` reserves it, `ops.ts`), so
    // the branch is unambiguous: the op gate declines and this branch owns the
    // form. The tight paren keeps it positionally disjoint from variable
    // application (`match ("…")` is a variable applied, not the pattern form),
    // and a λ-bound `match` variable remains an ordinary variable reference.
    //
    // The branch is ordered AFTER `patternTokenProd` — the two are lexically
    // disjoint (camelCase-then-`(` vs PascalCase-then-anything), so the order
    // is for documentation, not correctness.
    @rule
    protected patternMatchProd(_ctx: unknown): Parser<S["atom"]> {
        return seq(
            this.kw("match"),
            char("("), // tight paren — no whitespace (the op form's discipline)
            this.ws,
            this.patternString,
            this.ws,
            char(")"),
        ).bind(([, , , patternSource]) => {
            const source = patternSource as string
            const resolved = this.patternTypeName(source)
            if (resolved === undefined) {
                return empty<S["atom"]>()
            }
            // The CANONICAL source rides along: the token's text (its size,
            // its equality, its cost variable) is the DECLARED pattern's
            // identity — two spellings of one AST (`[0123456789]` and
            // `[0-9]`) introduce EQUAL tokens, whichever spelling the term
            // carried. The raw spelling stays available for diagnostics.
            return epsilon(this.matchedPattern(resolved.type, resolved.source, source))
        })
    }

    /**
     * Resolve a pattern source to the registered `DataType` that
     * declares it — the owner's name AND the pattern's canonical source. The
     * source parses through `parsePattern` (the SAME parse the declaration
     * machinery uses) and compares canonically — `patternToString`
     * normalization — against the registry's pattern index.
     *
     * Premises checked here (the T-Pattern gate, lc.md §5.1):
     * 1. the source parses as a pattern (a malformed source is a REJECTION —
     *    empty parse forest, the term is ill-typed — never a thrown error out
     *    of the parse),
     * 2. the parsed pattern is DECLARED on a registered `DataType`
     *    (canonical comparison — `patternToString` normalization — so two
     *    spellings of one AST agree),
     * 3. the pattern is ANCHORED (surface-syntax.md §1.3: it must start with a
     *    specific literal or class — a leading `.`/`*`/`+`/`?`-driven shape
     *    would match from any position; the explicit form names its pattern,
     *    so the lexer-side premise is checkable at parse time),
     * 4. every TYPE REFERENCE in the pattern resolves to a registered
     *    pattern type (recursively — a `<Missing>` reference produces a
     *    token whose language the registry cannot enumerate, and a reference
     *    chain that is itself anchored only passes when each target's own
     *    declared patterns are anchored — the declaration machinery's
     *    obligation, enforced at the gate because the registry's own
     *    registration accepts parsed ASTs as given).
     *
     * `undefined` — any failed premise; the caller rejects the branch.
     */
    protected patternTypeName(
        patternSource: string,
    ): { type: DataType; source: string } | undefined {
        let ast: ReturnType<typeof parsePattern>
        try {
            ast = parsePattern(patternSource)
        } catch {
            // A malformed pattern is a REJECTION (empty parse forest — the
            // term is ill-typed), never a thrown error out of the parse.
            return undefined
        }
        // The combined gate walk: every type reference resolves AND the
        // anchoring propagates through references transitively (a reference
        // is anchored iff its target's declared patterns are). Cycle-safe
        // via the seen set.
        if (!this.isResolvableAndAnchored(ast, new Set())) {
            return undefined
        }
        const canonical = patternToString(ast)
        const resolved = this.registry.lookupPatternSource(canonical)
        if (!resolved) {
            return undefined
        }
        return { type: resolved, source: canonical }
    }

    /**
     * The gate's combined walk: RESOLVABILITY (every type reference names a
     * registered pattern type — the registry can enumerate the pattern's
     * language) and TRANSITIVE ANCHORING (the pattern's first atom is a
     * literal or class, through the postfix wrappers AND through type
     * references — a reference's language is its target's, so a reference to
     * a type declaring an unanchored pattern is unanchored itself). The two
     * premises share one walk because they share the same structure and the
     * same cycle guard (surface-syntax.md §1.3 — both are lexer-side
     * obligations the declaration machinery may have skipped: the registry
     * accepts parsed ASTs as given, so the term gate owns them).
     */
    private isResolvableAndAnchored(
        ast: ReturnType<typeof parsePattern>,
        seen: Set<string>,
    ): boolean {
        switch (ast.kind) {
            case "char":
            case "class":
                return true
            case "any":
                // A leading `.` matches any character from any position —
                // the shape the spec rejects (surface-syntax.md §1.3).
                return false
            case "concat": {
                // The first part decides where the match must start. The
                // parser never produces an empty concat (a concat node
                // requires at least one parsed atom — an exhausted source
                // throws in `parseAtom` first), but the arm treats empty as
                // unanchored (a pattern matching NOTHING anchors nothing)
                // rather than trusting the cross-module invariant blindly.
                const first = ast.parts[0]
                return first === undefined ? false : this.isResolvableAndAnchored(first, seen)
            }
            case "star":
            case "plus":
            case "opt":
            case "repeat":
                // A postfix wrapper is transparent for anchoring: the
                // pattern starts at its inner's first atom (`[0-9]+` anchors
                // at the class; `".*"` anchors at the quote) — a counted
                // repetition `{n,m}` is transparent the same way (`#[A-F0-9]
                // {6}` anchors at the class).
                return this.isResolvableAndAnchored(ast.inner, seen)
            case "typeref": {
                if (seen.has(ast.name)) return true
                seen.add(ast.name)
                const resolved = this.registry.lookup(ast.name)
                if (!isPatternCarrierType(resolved)) {
                    // An unresolvable reference: no registered type owns the
                    // name (or the named type declares no patterns — a
                    // variant-only carrier's name is not a pattern language)
                    // — the language is unknowable (the constructor
                    // would be accepted with a language the registry cannot
                    // enumerate). The shared guard is the ONE member-shape
                    // definition.
                    return false
                }
                // The reference's language is the target's: anchored iff the
                // target's declared patterns all are (the transitive
                // obligation — a chain ending in `.` is unanchored). The walk
                // reads the PARENT CHAIN (allPatterns — a comb child's
                // inherited patterns anchor through it too).
                const declared = resolved.allPatterns()
                return declared.every((p) => this.isResolvableAndAnchored(p, seen))
            }
        }
    }

    // The quoted pattern string: "…" with `\` escapes.
    //
    // The payload is a PATTERN (the constructor) — the one deliberate string
    // literal in the LC concrete syntax. A `"` inside the payload is escaped
    // (`\"`) and a `\\` as `\\\\`: the DELIMITER's escapes, undone here so
    // the pattern language reads its own raw source (a pattern's own `\`
    // escapes — `\+`, `\.` — are payload characters, carried through
    // unescaped, because only `"` and `\\` are special to the string form).
    @rule
    protected get patternString(): Parser<string> {
        return seq(char('"'), this.patternChars, char('"'))
            .map(([, chars]) => chars)
    }

    // The payload: patternChar* (zero or more pieces, collected into an
    // array and joined ONCE). A pattern is never empty (parsePattern rejects
    // the empty pattern), so a zero-length payload still parses here and is
    // rejected by the declared-pattern check — the gate, not the lexeme,
    // owns that premise.
    //
    // `many`, not right-recursion: the identRest-style `seq(char, rest)` +
    // `.or(epsilon(""))` shape builds the string by one concatenation PER
    // character (O(n²) in the payload length) and one recursion frame PER
    // character — a long pattern payload would pay quadratic string work
    // and stack depth linear in the payload. `.many()` (the combinator
    // `obsProd`'s observation chains already use) collects the pieces into
    // an array first; the single `join` keeps the lexeme linear and flat.
    @rule
    protected get patternChars(): Parser<string> {
        return this.patternChar.many().map((chars) => chars.join(""))
    }

    // One payload piece: an escaped delimiter char (`\"` or `\\` → the raw
    // char), or a plain character (not a delimiter, not a backslash).
    @rule
    protected get patternChar(): Parser<string> {
        return or(
            seq(char("\\"), pred((c) => c === '"' || c === "\\", "<escaped-delim>"))
                .map(([, c]) => c),
            pred((c) => c !== '"' && c !== "\\", "<pattern-char>"),
        )
    }

    // Ident(args)  — variant construction
    //
    // Factored out of atomProd so subclasses can enforce premises on the
    // production path (T-Variant's field checks). The default action is the
    // semantic action itself; subclasses override to reject failed premises.
    @rule
    protected variantProd(ctx: unknown): Parser<S["atom"]> {
        return seq(
            this.variantName,
            this.ws,
            char("("),
            this.ws,
            sepBy(this.atomProd(ctx), seq(this.ws, char(","), this.ws)),
            this.ws,
            char(")"),
        )
            .map(([name, , , , args]) =>
                this.variantCon(name as string, (args as S["atom"][]) ?? [])
            )
    }

    // #Owner Variant(args)  — qualified variant construction
    //
    // The bare form above resolves its carrier by NAME, through the registry's
    // variant index. That index is keyed by name alone, so when two types
    // declare one variant name it answers with whichever registered last — and
    // a construction that named its type cannot be distinguished from one that
    // did not. This production carries the carrier in the term, which is what
    // T-Variant's premise already requires: the rule is applied AT a `T`, and
    // the term should say which.
    //
    // Disjoint from `#op(args)` by one lookahead: `#` followed by an uppercase
    // letter starts a type name (`variantName` is `[A-Z]`-initial) while
    // `opIdent` starts with `[a-z_]` or a symbolic run. The two never compete,
    // so no registry read is needed to choose the reading — the same property
    // `#op` relies on.
    //
    // The owner needs `ws1` after it: with the empty-separator `ws`, a type
    // named `AW` makes `#AW(args)` readable two ways — owner `A` + variant `W`
    // with no separator, or the owner-less `#` form — and the first wins, which
    // silently constructs `A`. Requiring one whitespace character keeps the
    // owner and the variant lexically separate. The registry gates the branch
    // before the arguments are parsed, for the reason `opCall` documents:
    // replaying a rejected argument list at every enclosing alternative is a
    // combinatorial blowup.
    @rule
    protected variantQualifiedProd(ctx: unknown): Parser<S["atom"]> {
        return this.variantOwnerCall(ctx).map(([owner, variant, args]) =>
            this.variantConOwner(owner, variant, args)
        )
    }

    /**
     * `# Owner ␣ Variant "(" args ")"` — see `variantQualifiedProd`.
     *
     * Not a `@rule`, for the reason `opCall` gives: it declares no judgment and
     * holds no recursion of its own, so the memoizable unit is `atomProd`.
     */
    protected variantOwnerCall(
        ctx: unknown,
    ): Parser<[DataType, string, S["atom"][]]> {
        return seq(
            char(OP_NAME_SIGIL),
            this.ws,
            this.variantName,
            this.ws1,
            this.variantName,
            this.ws,
            char("("),
            this.ws,
        ).bind(([, , ownerName, , variantName]) => {
            const owner = this.registry.lookup(ownerName as string)
            // A qualifier must name a declared data type that declares the
            // variant. Anything else is not this production's reading, so the
            // branch is empty and the parse falls through.
            if (!(owner instanceof DataType)) return empty<[DataType, string, S["atom"][]]>()
            if (owner.findVariant(variantName as string) === undefined) {
                return empty<[DataType, string, S["atom"][]]>()
            }
            return sepBy(this.atomProd(ctx), seq(this.ws, char(","), this.ws))
                .bind((args) =>
                    seq(this.ws, char(")")).map(() =>
                        [
                            owner,
                            variantName as string,
                            (args as S["atom"][]) ?? [],
                        ] as [DataType, string, S["atom"][]]
                    )
                )
        })
    }

    // Ident  — variable reference
    //
    // Factored out of atomProd so subclasses can enforce the T-Var premise
    // (`x : σ ∈ Γ`) on the production path — the contracted `varRef` action
    // returns `undefined` on a failed `@requires`, which would surface in the
    // parse forest instead of rejecting the branch.
    @rule
    protected varProd(ctx: unknown): Parser<S["atom"]> {
        return this.ident.map((name) => this.varRef(name, ctx))
    }

    // ── Named operation application (lc.md §2.2) ─────────────────────────────

    /**
     * `#op(t₁, ..., tₙ)` — named operation application.
     *
     * The sigil is what makes this production unambiguous without consulting
     * `Ω`: an operation application is the *only* form in the grammar that
     * begins with `#`, so no registry read is needed to select the reading.
     * Variable application requires whitespace (`f x`, never `f(a)`).
     *
     * `opName` is likewise sigil-free in the action: the lexeme carries the
     * sigil, the registry is keyed by the name, and `renderOperationName` /
     * `parseOperationName` are the one pair that converts.
     *
     * Arguments are atoms (like variant construction), evaluated leftmost by
     * the one-pass grammar (E-OpArg).
     */
    @rule
    protected opProd(ctx: unknown): Parser<S["atom"]> {
        return this.opCall(ctx).map(([candidates, args]) => this.opApp(candidates[0]!.name, args))
    }

    /**
     * The shape every op-bearing grammar shares: `# name "(" args ")"`,
     * resolved against `Ω`.
     *
     * Factored out so the type checker and evaluator specialize only the
     * conclusion — one lexeme definition, not three copies that can drift.
     *
     * **The registry gate sits before the arguments are parsed.** The sigil
     * already makes an application syntactically identifiable, so the gate no
     * longer selects the reading — but it still must not be deferred until
     * after `args`: parsing an argument list the registry will reject is work
     * the backtracking engine repeats at every enclosing alternative, which is
     * a combinatorial blowup on exactly the terms law screening generates
     * (`#op(#op(a))`). The gate is a cheap prefix test, so it stays a prefix.
     *
     * Not a `@rule`: it declares no judgment and holds no recursion of its
     * own — the memoizable unit is `atomProd`. Registering it with the engine
     * made the engine memoize an intermediate that each of the two
     * subclasses instantiates separately, re-exploring the same parse space at
     * every enclosing alternative.
     */
    protected opCall(ctx: unknown): Parser<[CheckedOpSig[], S["atom"][]]> {
        return seq(
            char(OP_NAME_SIGIL),
            this.opIdent,
            char("("),
            this.ws,
        ).bind(([, lexeme]) => {
            const name = parseOperationName(`${OP_NAME_SIGIL}${lexeme}`)
            if (name === undefined) return empty<[CheckedOpSig[], S["atom"][]]>()
            // The gate admits a name that *some* owner declares; the receiver's
            // type is not known here (arguments are unparsed), so the owner is
            // selected later by T-Op/E-Op (`lc.md` §2.5).
            const candidates = this.opRegistry.ownersOf(name)
            if (candidates.length === 0) return empty<[CheckedOpSig[], S["atom"][]]>()
            return sepBy(this.atomProd(ctx), seq(this.ws, char(","), this.ws))
                .bind((args) =>
                    seq(this.ws, char(")"))
                        .map(() => [candidates, args] as [CheckedOpSig[], S["atom"][]])
                )
        })
    }

    // ── Lexemes ───────────────────────────────────────────────────────────────

    // PascalCase
    @rule
    protected get variantName(): Parser<string> {
        // PascalCase identifier — no keyword check needed: every reserved word
        // is lowercase (ident-first is [a-z_]), so a PascalCase lexeme can
        // never equal one.
        return seq(this.pascalFirst, this.identRest)
            .map(([h, t]) => h + t)
    }

    protected get pascalFirst(): Parser<string> {
        return pred((c) => c >= "A" && c <= "Z", "<Pascal-letter>")
    }

    // lowercase
    @rule
    protected get ident(): Parser<string> {
        return seq(this.identFirst, this.identRest)
            .map(([h, t]) => h + t)
            .bind((name) => {
                if (LC_RESERVED_WORDS.includes(name)) {
                    return empty<string>()
                }
                return epsilon(name)
            })
    }

    /**
     * The operation-name lexeme — the characters between the sigil and the
     * application's tight paren.
     *
     * Two disjoint classes (`isOperationName`, `ops.ts`):
     *
     * - camelCase — keyword-permissive, because the application form's sigil
     *   and tight paren are positionally disjoint from every keyword position
     *   (all whitespace-delimited: `fold [T] e {...}`, `let x:σ = ...`,
     *   `... in u`), so an operation may be named `fold` (`#fold(a, b)`).
     * - symbolic — a maximal run of `SYMBOLIC_OP_CHARS`, so `#+(a, b)` and
     *   `#<+>(a, b)` read the same way.
     *
     * The sigil carries no class information: one rule, `#name(args)`, for
     * every operation (`renderOperationName`, `ops.ts`).
     */
    @rule
    protected get opIdent(): Parser<string> {
        return or(
            seq(this.identFirst, this.identRest).map(([h, t]) => h + t),
            this.symbolicOpRun,
        )
    }

    /**
     * A maximal run of symbolic operation characters (`#+`, `#<=`, `#<+>`).
     *
     * Maximal munch, and the character class excludes every core delimiter
     * (whitespace, brackets, `:`, `,`, `\`), so the run always stops at the
     * application's `(` rather than swallowing it.
     */
    @rule
    protected get symbolicOpRun(): Parser<string> {
        return pred(isSymbolicOpChar, "<symbolic-op>")
            .many()
            .bind((cs) => cs.length === 0 ? empty<string>() : epsilon(cs.join("")))
    }

    protected get identFirst(): Parser<string> {
        return pred((c) => (c >= "a" && c <= "z") || c === "_", "<ident-head>")
    }

    // identRest
    @rule
    protected get identRest(): Parser<string> {
        return or(
            seq(this.identChar, this.identRest).map(([c, cs]) => c + cs),
            epsilon(""),
        )
    }

    protected get identChar(): Parser<string> {
        return pred(
            (c) =>
                (c >= "a" && c <= "z") || (c >= "A" && c <= "Z") || (c >= "0" && c <= "9") ||
                c === "_",
            "<ident-char>",
        )
    }

    protected kw(word: string): Parser<string> {
        return literal(word)
    }

    // ── Whitespace ────────────────────────────────────────────────────────────

    // ws
    @rule
    protected override get ws(): Parser<string> {
        return or(
            seq(this.wsChar, this.ws).map(([c, cs]) => c + cs),
            epsilon(""),
        )
    }

    // ws1
    @rule
    protected get ws1(): Parser<string> {
        return seq(this.wsChar, this.ws).map(([c, cs]) => c + cs)
    }

    protected get wsChar(): Parser<string> {
        return pred(
            (c) => c === " " || c === "\t" || c === "\n" || c === "\r",
            "<ws>",
        )
    }
}
