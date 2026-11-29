/**
 * LC Values — the value forms of the Lapis Core Calculus.
 *
 * See _docs/theory/lc.md §2.3 for the formal specification.
 *
 *   v ::= λx:σ. t                           closure
 *       | Cᵢ(v₁, ..., vₙ)                   constructed variant (eager: fields are values)
 *       | match("p")                        matched token (a value of pattern-matched type)
 *       | unfold [T] s {oⱼ → gⱼ}            codata value (lazy: seed stored, generators deferred)
 */

import type { DataType, Type } from "./types.ts"
import type { Span } from "@lapis-lang/lang-forma"

// ── Value ─────────────────────────────────────────────────────────────────────

/**
 * The free-function surface for the virtuals (compatibility exports): the
 * ladders live on the subclasses as `Value.equals`/`Value.size` — these are
 * the same-signature delegates the original API carried, so existing
 * consumers keep importing them. New code calls the methods directly.
 */

/**
 * Structural equality on data values — the virtual `Value.equals` (the
 * per-kind contracts live on the subclasses). Free-function surface.
 */
export function valueEquals(a: Value, b: Value): boolean {
    return a.equals(b)
}

/**
 * The structural size of a value — the virtual `Value.size`. Free-function
 * surface.
 */
export function valueSize(value: Value): number {
    return value.size()
}

/**
 * The root of the LC value hierarchy.
 *
 * Equality, size, and source rendering are intrinsic representation concerns
 * (the same tier as `Type.equals` and `toString` in `types.ts`), so they live
 * here as virtual methods, owned by the subclasses.
 */
export abstract class Value {
    abstract readonly kind: string

    /**
     * Structural equality on data values — the runtime `=` primitive's
     * equality on data (semantics.md §7): two values are equal when they
     * have the same constructor and equal fields, recursively.
     *
     * Scope (first cut): finite data values. Function values (closures) and
     * codata values have no structural equality: closures are code, codata
     * equality is bisimulation, and both are outside the first cut —
     * comparing a value containing one returns `false` unless it is
     * literally the same reference (identical closures ARE equal, which
     * keeps `idempotent` on a closure-valued argument well-defined at the
     * reference level). Law checking (law_checking.ts) restricts itself to
     * operations whose parameter types are data or pattern types, so its
     * comparisons observe the `VariantVal` and `TokenVal` parts.
     *
     * The base implementation is the REFERENCE rule every subclass shares
     * unless it overrides: two distinct values of kinds without structural
     * equality are unequal.
     */
    equals(other: Value): boolean {
        return this === other
    }

    /**
     * The structural size of a value: its node count (one per variant
     * constructor; tokens count as their TEXT LENGTH — the language-equation
     * reading counts per-length strings, so a token's size is the length of
     * its raw matched text).
     *
     * This is the monotone measure the ∂T shrinker minimizes (a filler is a
     * candidate only when STRICTLY smaller than the subtree it replaces) and
     * the size the certified screen's prefix is stated in (size-≤ k classes).
     * One definition keeps the two mechanisms agreeing on what "smaller" and
     * "the prefix" mean.
     *
     * The token arm: a token's size is `text.length`. The language
     * equation counts strings of exactly length n (`Nat = [0-9]+` gives
     * cₙ = 10ⁿ — 10 strings of length 1), so the certificate's c₁ counts
     * single-CHARACTER tokens; the size measure must agree or the enumeration
     * and the coefficients disagree. (The empty string matches `[^"]*`-style
     * patterns — size 0, honest.) The shrinker's contract is unaffected: a
     * shorter token is still strictly smaller than a longer one.
     *
     * The base implementation is the conservative fallback (1 — the
     * atomic-node measure); the data subclasses override with their own
     * structure's measure.
     */
    size(): number {
        return 1
    }

    /**
     * Render this value as LC source — the concrete syntax an evaluator
     * parses — or `undefined` when the value has NO valid source form.
     * The result must always re-parse (a malformed candidate would be
     * reported as a falsification the evaluator cannot even run), so a
     * value whose source form cannot be reconstructed declines rather than
     * emitting a partial render.
     *
     * This is the ROUND-TRIP judgment: the property harness's domain is
     * source strings, so plugged shrink candidates render back to source
     * and re-parse to the same value. The law checker's display renderer
     * (`law_checking.ts`) is a SEPARATE judgment — quoting tokens
     * (`Type"text"`) for readable counterexamples — and stays there.
     *
     * The base implementation declines: kinds without an LC source form
     * (closures are code, codata values are lazy generators, error
     * sentinels are not terms) return `undefined` — the caller either
     * skips this candidate or falls back to regeneration.
     */
    renderSource(): string | undefined {
        return undefined
    }

    /**
     * Render this value for DISPLAY — the law checker's counterexample
     * text: a variant renders as `Name(field, …)` recursively, a token
     * renders as `Type"text"` (quoted — the type name disambiguates two
     * pattern types whose tokens carry the same text, and the quotes make
     * whitespace/boundary characters visible), and kinds without a term
     * reading fall back to `<kind>` — a display NEVER declines where the
     * source form would.
     *
     * This is the DISPLAY judgment (the counterpart of `renderSource`'s
     * round-trip judgment): its output is human-readable LawError text
     * AND the dedup key the exhaustion sweep uses (each distinct value
     * seen once — the quoted-token form keeps two same-named pattern
     * types' tokens distinct, mirroring `TokenVal.equals`'s identity).
     * The base implementation is the `<kind>` fallback (closures are
     * code, codata values are lazy generators, error sentinels are not
     * terms — none has a term reading, all have a kind tag).
     */
    renderDisplay(): string {
        return `<${this.kind}>`
    }
}

// ── SpanClosure ───────────────────────────────────────────────────────────────

/**
 * A closure that captures the body's **input span** (not a pre-evaluated body
 * term). Used by the grammar-based evaluator (`LCEval`): the body is
 * re-evaluated on demand by re-parsing its source substring under the
 * extended environment via `_forward` — the higher-order attribute mechanism.
 *
 * `input` is the source text the span indexes into. For closures captured
 * during the main parse it is the parse input; for closures captured while
 * evaluating an operation definition (E-Op — the definition lives in the
 * `OpRegistry`, not the parse input) it is the definition source. Carrying
 * it on the closure keeps an escaping closure (e.g. an op returning a
 * function) applicable after the definition-evaluation window closes.
 */
export class SpanClosure extends Value {
    readonly kind = "closure"
    constructor(
        readonly param: string,
        readonly paramType: Type,
        readonly bodySpan: Span,
        readonly env: ValueEnv,
        /** The source text that `bodySpan` indexes into. */
        readonly input: string = "",
    ) {
        super()
    }

    /** Alias for `paramType`, for duck-typing compatibility with lang-forma's `inferValueType`. */
    get type(): Type {
        return this.paramType
    }
}

// ── Variant value ─────────────────────────────────────────────────────────────

/**
 * `Cᵢ(v₁, ..., vₙ)` — a constructed variant. Eager: fields are already values.
 */
export class VariantVal extends Value {
    readonly kind = "variantVal"
    constructor(
        readonly variantName: string,
        readonly dataType: DataType,
        readonly fields: Map<string, Value>,
    ) {
        super()
    }
    /**
     * Structural equality: same constructor, same carrier NAME, equal fields
     * (same key sets, recursively equal values). The carrier's NAME — not
     * its instance identity — is the comparison: values evaluated under
     * distinct registries that declare the same-named type shape are
     * structurally equal (the law checker renders and compares rendered
     * source; the name is the structural identity the evaluator's instances
     * are checked against).
     */
    override equals(other: Value): boolean {
        if (this === other) return true
        return other instanceof VariantVal &&
            this.variantName === other.variantName &&
            this.dataType.name === other.dataType.name &&
            fieldsEqual(this.fields, other.fields)
    }

    /** The node count: 1 (this constructor) + each field's size. */
    override size(): number {
        let size = 1
        for (const field of this.fields.values()) size += field.size()
        return size
    }

    /**
     * LC source form: `Name(field, …)` — recursively through the fields;
     * a field subtree with no source form declines the WHOLE candidate
     * (decline propagates: a partial render is never emitted). Field order
     * follows the value's construction order (`fields` is insertion-ordered
     * by field declaration).
     */
    override renderSource(): string | undefined {
        const fields: string[] = []
        for (const field of this.fields.values()) {
            const rendered = field.renderSource()
            if (rendered === undefined) return undefined
            fields.push(rendered)
        }
        return fields.length > 0
            ? `${this.variantName}(${fields.join(", ")})`
            : `${this.variantName}()`
    }

    /**
     * Display form: `Name(field, …)` recursively (fields in construction
     * order). A non-displayable field falls back to its `<kind>` tag —
     * display never declines (the LawError text must always be readable).
     */
    override renderDisplay(): string {
        const fields = [...this.fields.values()].map((f) => f.renderDisplay())
        return fields.length > 0
            ? `${this.variantName}(${fields.join(", ")})`
            : `${this.variantName}()`
    }
}

// ── Token value ───────────────────────────────────────────────────────────────

/**
 * `match("p")` — a matched token: the sole inhabitant of a pattern-matched
 * data type (`DataType`). The raw matched text IS the value — there is
 * no structure beneath it (lc.md §2.1: the token is introduced by the lexer,
 * an axiom of the operational semantics, with no evaluation rule producing
 * it). In this grammar-based evaluator the "lexer" is the term grammar
 * itself, with two introduction routes: a bare atom whose name resolves to a
 * registered `DataType` (`patternTokenProd` — text = the name) and the
 * explicit `match("p")` form (E-Pattern — text = the pattern source). Both
 * yield the same value shape; the text convention differs by route. The
 * route also decides the value's LC source form (`renderSource`): the bare
 * name for the atom, the `match("…")` form for the explicit form — so a
 * rendered source always re-parses through the route that produced it.
 *
 * Two tokens are equal (structurally, like `equals`) iff they inhabit
 * the SAME pattern type AND their raw text is equal. The type name is part
 * of the identity because cross-type token collisions are plausible (two
 * pattern types can share the token atom's name-lexed form) and a law's
 * schema operands range over a typed carrier — a `PatA` token and a `PatB`
 * token with identical text are distinct values, as distinct as two variants
 * of different data types with the same constructor shape.
 */
export class TokenVal extends Value {
    readonly kind = "tokenVal"
    /** How this token was introduced — "token" (the bare atom) or "pattern" (match("p")). */
    readonly route: "token" | "pattern"
    constructor(
        /**
         * The pattern-matched type this token inhabits — the **instance**, not
         * its name.
         *
         * A value answers which type instance it belongs to, because two
         * instances of one generic module share a name (`Lists Num` and
         * `Lists String` both export `List`) and a name cannot tell them apart.
         * `VariantVal` already holds its `DataType`; this kind is the one that
         * used to hold only the name. `dataTypeName` remains as a display
         * projection (below) and must not be used for identity.
         */
        readonly dataType: DataType,
        /** The raw matched text — the token's entire content. */
        readonly text: string,
        /** The introduction route (the bare atom by default — the E-Token shape). */
        route: "token" | "pattern" = "token",
    ) {
        super()
        this.route = route
    }

    /** The carrier's name — a DISPLAY projection, never an identity. */
    get dataTypeName(): string {
        return this.dataType.name
    }

    /**
     * Two tokens are equal (structurally, like `equals`) iff they
     * inhabit the SAME pattern type AND their raw text is equal. The carrier is
     * part of the identity because cross-type token collisions are plausible (two
     * pattern types can share the token atom's name-lexed form) and a law's
     * schema operands range over a typed carrier — a `PatA` token and a `PatB`
     * token with identical text are distinct values, as distinct as two variants
     * of different data types with the same constructor shape.
     *
     * The comparison is on the carrier INSTANCE, not its name: `DataType.equals`
     * is name-based, which would make two module instances of one generic type
     * (both named `List`) indistinguishable — exactly the case the name could
     * not settle.
     */
    override equals(other: Value): boolean {
        if (this === other) return true
        return other instanceof TokenVal &&
            this.dataType === other.dataType &&
            this.text === other.text
    }

    /** A token's size is its TEXT LENGTH (the per-length-class reading). */
    override size(): number {
        return this.text.length
    }

    /**
     * LC source form: whichever introduction route reconstructs this value.
     *
     * - The bare token atom (route = "token"): the name itself —
     *   `patternTokenProd` emits `matchedToken(name, name)`, so the name-lexed
     *   source re-evaluates to this token.
     * - The explicit form (route = "pattern"): `match("<text>")` with the
     *   delimiter quotes escaped — the E-Pattern reading, which re-parses the
     *   pattern source and re-checks it against the type's declared patterns.
     *   The route, not the text, decides: a token carrying pattern text must
     *   have come from the pattern form (the bare atom's text is the name), so
     *   the render is always the form that produced the value.
     * - The default route ("token") with text ≠ the type name has no source
     *   form and declines — a direct-constructed token whose text is not its
     *   type name (e.g. a law checker's enumerated matched text, `42`) would
     *   render `match("42")`, a source the evaluator REJECTS (`42` is not a
     *   declared pattern) — the round-trip judgment never emits a partial
     *   render.
     */
    override renderSource(): string | undefined {
        if (this.route === "pattern") {
            // The match-form reading: escape the delimiter characters ("
            // and \) so the source is re-parsable — the payload is re-quoted
            // as written.
            const escaped = this.text.replace(/["\\]/g, "\\$&")
            return `match("${escaped}")`
        }
        return this.text === this.dataTypeName ? this.dataTypeName : undefined
    }

    /**
     * Display form: `Type"text"` (quoted). The type name disambiguates
     * two pattern types whose tokens carry the same text, and the quotes
     * make whitespace/boundary characters visible — a counterexample must
     * be readable unambiguously (mirrors `equals`'s type+text identity).
     */
    override renderDisplay(): string {
        return `${this.dataTypeName}(${JSON.stringify(this.text)})`
    }
}

// ── Value environment ─────────────────────────────────────────────────────────

/**
 * Capture-phase counterparts of ambient environments, keyed by identity.
 *
 * A capture is a parser ARGUMENT, and the engine memoizes a production per
 * `(instance, rule, arguments)` — an argument's identity is what makes two
 * visits the same visit. Deriving a fresh environment per capture would hand
 * every visit a new argument and defeat the memo, so a body would be re-parsed
 * unmemoized on each visit: a whole extra sweep of the parse space.
 */
const CAPTURE_OF = new WeakMap<ValueEnv, ValueEnv>()

/**
 * The value environment `ρ` — maps names to values.
 * Used during evaluation (the inherited attribute for the evaluator).
 */
export class ValueEnv {
    private readonly bindings: Map<string, Value>

    /**
     * Whether this environment belongs to a body being parsed only to learn its
     * SPAN (the evaluator's capture phase).
     *
     * A parser is a description built before it runs, and a capture parses a
     * body before replaying it, so a phase cannot be a field on the grammar: it
     * would be cleared before the actions fire. The environment is the one
     * value the engine threads into every production's `ctx`, so the phase
     * rides here instead. `extend` inherits it — a binder inside a captured
     * body is still inside that body — and lookup ignores it.
     */
    readonly capturing: boolean

    constructor(entries?: Map<string, Value>, capturing: boolean = false) {
        this.bindings = entries ?? new Map()
        this.capturing = capturing
    }

    lookup(name: string): Value | undefined {
        return this.bindings.get(name)
    }

    extend(name: string, value: Value): ValueEnv {
        const next = new Map(this.bindings)
        next.set(name, value)
        return new ValueEnv(next, this.capturing)
    }

    /** This environment, marked as a capture-phase environment. */
    asCapture(): ValueEnv {
        if (this.capturing) return this
        const cached = CAPTURE_OF.get(this)
        if (cached) return cached
        const capture = new ValueEnv(this.bindings, true)
        CAPTURE_OF.set(this, capture)
        return capture
    }

    /**
     * This environment as an AMBIENT one — the form a closure or handler
     * records for its later replay.
     *
     * A body is replayed outside the capture that parsed it, so the
     * environment it carries must not still be marked: a replay under a
     * capture-phase environment would treat every application as inert and
     * produce no value.
     */
    asAmbient(): ValueEnv {
        return this.capturing ? new ValueEnv(this.bindings, false) : this
    }

    /** Create a ValueEnv from a raw Map. */
    static from(map: Map<string, Value>): ValueEnv {
        return new ValueEnv(map)
    }

    /** Export to a raw Map. */
    toMap(): Map<string, Value> {
        return new Map(this.bindings)
    }
}

// ── Structural value equality ─────────────────────────────────────────────────

/**
 * Equality is the virtual `Value.equals` (documented there — the closure
 * reference rule, the token type+text identity, the VariantVal contract
 * all live on the subclasses). Field-wise equality on a variant's fields
 * (same key sets, recursively equal values).
 */
function fieldsEqual(a: Map<string, Value>, b: Map<string, Value>): boolean {
    if (a.size !== b.size) return false
    for (const [name, value] of a) {
        const other = b.get(name)
        if (other === undefined || !value.equals(other)) return false
    }
    return true
}
