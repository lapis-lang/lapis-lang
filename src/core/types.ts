/**
 * LC Types — the type system of the Lapis Core Calculus (F_{<:μν}).
 *
 * See _docs/theory/lc.md §2.1 for the formal specification.
 *
 *   σ, τ ::= α                  type variable
 *          | σ → τ              function type
 *          | μ α. Σᵢ mᵢ          data type (sum of named variants and/or
 *                                 pattern constructors — a MIXED carrier
 *                                carries both member kinds)
 *          | ν α. Πⱼ oⱼ(σⱼ)      corecursive codata type (product of named observers)
 *          | Token               raw matched text
 *          | Any                 top
 *          | Nothing             bottom
 *          | σ ∧ τ              intersection type
 *
 * The μ-bound α occurring at a field's recursive position is spelled as the
 * `Family` singleton (`FamilyType`) — the same bound-variable mechanism as
 * ∀-quantification: a binder (the μ) and an occurrence (the field type). A
 * field whose type is `Family` IS the recursion; there is no parallel flag.
 *
 * ## Construction protocol (persistent builders)
 *
 * `DataType`/`CodataType` are immutable VALUES built through persistent
 * builders: `define(name, parent?)` returns a builder handle;
 * `addVariant`/`addObserver` return a NEW builder (the receiver is
 * unchanged); `build()` publishes a fresh frozen instance. A field may
 * reference the builder to name the type being built — the direct
 * self-reference knot (`Self = Base | Wrap(inner: Self)`), resolved at
 * `build()` time. The knot was chosen over a lazy type reference because a
 * thunk cannot be initialized before `build()` consumes it without a
 * post-build fixup pass; the builder handle is inert until publication, so
 * one resolution walk suffices and no construction-phase mutator survives
 * on the type. Identity tracks shape by construction — every `addVariant`
 * and every `build()` produces a distinct object — so instance-keyed
 * caches are sound with no precondition and no invalidation path. Mutually
 * referencing definitions build as a group (`DataType.buildAll`);
 * `Variant`/`Field`/`Observer` are frozen at their own construction; the
 * `Family` μ-bound singleton is orthogonal to the protocol. */

// The pattern AST type — pattern_lang.ts owns the language; this import is
// type-only on the AST (a cycle-free edge: pattern_lang.ts imports the
// pattern TYPE here — a type-only import, erased at runtime, so the value
// import of `patternToString` below does not close a runtime cycle).
import type { PatternAST } from "./pattern_lang.ts"
import { patternToString } from "./pattern_lang.ts"

/**
 * The nominal brand symbol for the Type universe — MODULE-PRIVATE. An outside
 * module can neither create an equal symbol (Symbol equality is by reference)
 * nor copy the property onto a forged object, so the membership check is a
 * genuine identity test, not a forgeable tag. Exposed only through
 * `isDeclaredTypeKind` (below), which consults the private symbol.
 */
const TYPE_BRAND = Symbol("lapis-lang/Type")

/**
 * Nominal membership in the Type universe: consults the module-private brand
 * symbol. The property lives on `Type.prototype` (an instance field on the
 * abstract root), so only declared subclasses' instances carry it — and a
 * caller cannot COPY it onto a plain object without possessing the private
 * symbol, which this module does not export. This is the boundary
 * `isTypeValue` (subtyping.ts) validates before the `dispatch` protocol.
 */
export function isDeclaredTypeKind(t: unknown): boolean {
    return t !== null && typeof t === "object" &&
        (t as { [TYPE_BRAND]?: true })[TYPE_BRAND] === true
}

// ── Type ──────────────────────────────────────────────────────────────────────
/** The root of the LC type hierarchy. Every type is a subtype of this. */
export abstract class Type {
    /**
     * The closed-universe brand: every instance of a declared Type subclass
     * carries this marker through the prototype chain, so nominal membership
     * is checkable WITHOUT relying on the structural `dispatch` protocol (any
     * object with a compatible `dispatch` method would otherwise pass a
     * duck-typed test). The brand is a module-private symbol — outside
     * modules cannot forge it.
     */
    readonly [TYPE_BRAND]: true = true

    /** Structural equality (not subtyping — use `isSubtype` for that). */
    abstract equals(other: Type): boolean

    /** Human-readable representation for debugging. */
    abstract toString(): string

    /**
     * Dispatch this type's shape to a case table WITHOUT structural recursion —
     * the classification-style fold: the narrowed `this` and, for the composite
     * kinds, the immediate sub-types are handed to the matching case, and
     * whatever the analysis computes (a tag, a summary, a count) comes back.
     *
     * Implemented per subclass (each kind knows its own arm — the same
     * polymorphism `equals`/`toString` already exercise); the closed universe is
     * the class hierarchy itself, so an undeclared subclass reaching a generic
     * consumer throws loudly from the root default.
     *
     * **A kind the table does not name falls to `cases.default`**, and an absent
     * `default` yields `undefined`. Every arm is optional on purpose: naming one
     * kind must not oblige an analysis to name the other nine. A table that must
     * answer for every kind passes `ExhaustiveCases<T>`, which makes omission a
     * compile error at the call site — the check is opt-in, not imposed.
     *
     * Contrast with `map` (bottom-up, defaultable cases, rebuilds types):
     * `dispatch` is for consumers that reduce a type to a value; `map` is for
     * consumers that transform it.
     */
    abstract dispatch<T>(cases: TypeCases<T>): T

    /**
     * Map this type bottom-up: every sub-type is mapped first, then the node's
     * case handler sees the mapped children. A handler returning `undefined`
     * keeps the structurally-defaulted node (children substituted, shape
     * rebuilt, unchanged when no child moved) — so a substitution only spells
     * the kinds it transforms.
     *
     * Implemented per subclass, like `dispatch`: atom kinds have no traversable
     * sub-types (their arm runs the optional handler, keeping the node unchanged
     * when it yields `undefined`); the composite kinds (`FunType`,
     * `IntersectionType`, `PolymorphicType`) override to map their children
     * first. A pass-local marker outside the universe throws from both virtuals
     * — there is no structural reading of it.
     *
     * Shadowing note: at a `PolymorphicType` node the handler runs AFTER the
     * children are mapped; a shadowing handler returns the ORIGINAL node
     * (discarding the mapped children), so a substitution's no-descend rule is
     * expressed by returning the original binder.
     */
    abstract map(cases: TypeCases<Type>): Type

    /**
     * Resolve the μ-bound occurrence against a carrier: a `Family`-typed
     * field IS the recursion, so its type is the carrier it recurses
     * through; every other kind is itself.
     *
     * The μ-bound is a TYPE (the same binder/occurrence mechanism as a
     * ∀-bound variable), so the resolution is intrinsic and lives on the
     * subclasses, the same tier `equals`/`toString` exercise. Each pass
     * resolves the binder against the carrier it is analyzing (the
     * context, not the singleton, makes it that carrier) — exactly as a
     * bound variable resolves against its context.
     */
    /**
     * Whether this type is uninhabited — `Nothing` alone.
     *
     * An intrinsic, unary property: a type knows whether it has no values, and
     * no consumer needs the kind list to ask. Every other kind answers `false`
     * by inheriting this, so a new kind is uninhabited only if it says so.
     *
     * The typing rules read this once per elimination site. Spelling it as
     * `t instanceof NothingType` instead would restate the same rule at every
     * call site and make each one responsible for the whole kind list — the
     * duplication this method removes.
     */
    isUninhabited(): boolean {
        return false
    }

    /**
     * Whether this type is the lattice top — `Any` alone, the type every type
     * is a subtype of (`S-Top`).
     *
     * Intrinsic and unary for the same reason `isUninhabited` is: the answer is
     * a fact about this type, not a comparison between two.
     */
    isTop(): boolean {
        return false
    }

    /**
     * Resolve the μ-bound occurrence against a carrier: a `Family`-typed
     * field IS the recursion, so its type is the carrier it recurses
     * through; every other kind is itself.
     *
     * The base implementation is the identity — only the μ-bound occurrence
     * itself resolves differently, so only `FamilyType` overrides. The
     * μ-bound is a TYPE (the same binder/occurrence mechanism as a
     * ∀-bound variable), so the resolution is intrinsic and lives on the
     * subclasses, the same tier `equals`/`toString` exercise. Each pass
     * resolves the binder against the carrier it is analyzing (the
     * context, not the singleton, makes it that carrier) — exactly as a
     * bound variable resolves against its context. A pass-local marker
     * outside the universe throws (no μ-bound to resolve).
     */
    resolveFamily(_carrier: DataType): Type {
        return this
    }
}

// ── Type variable ─────────────────────────────────────────────────────────────

/** `α` — a type variable, used for bounded quantification (F<:). */
export class TypeVar extends Type {
    constructor(
        readonly name: string,
        readonly bound: Type,
    ) {
        super()
    }

    /** The bound is part of the binder: two same-named variables with
     * different bounds are different binders. */
    equals(other: Type): boolean {
        return other instanceof TypeVar &&
            this.name === other.name &&
            this.bound.equals(other.bound)
    }

    toString(): string {
        return this.name
    }

    override dispatch<T>(cases: TypeCases<T>): T {
        return resolveCase("typeVar", this, cases.typeVar, cases.default)
    }

    /** An atom: no traversable sub-types; the base `map` default applies. */
    override map(cases: TypeCases<Type>): Type {
        return cases.typeVar?.(this) ?? this
    }
}

// ── Family (the μ-bound reference) ───────────────────────────────────────────

/**
 * `α` at a recursive position — the μ-bound self-reference (surface: Family).
 *
 * A field typed `Family` inside a `DataType`'s variant is an occurrence of
 * the μ-bound: the same mechanism as a ∀-bound variable occurring in a
 * polymorphic type's body. The singleton carries no carrier reference — the
 * μ it belongs to is resolved by the traversal consuming it (the carrier
 * under analysis), exactly as a bound variable is resolved by the context.
 *
 * A field typed as the carrier's DataType instance (without `Family`) is a
 * genuine data field that happens to name the same type — a distinct,
 * non-recursive position (the re-entrancy case the enumerators handle): the
 * type says which one it is.
 */
export class FamilyType extends Type {
    equals(other: Type): boolean {
        return other instanceof FamilyType
    }

    toString(): string {
        return "Family"
    }

    override dispatch<T>(cases: TypeCases<T>): T {
        return resolveCase("family", this, cases.family, cases.default)
    }

    /** An atom: no traversable sub-types; the base `map` default applies. */
    override map(cases: TypeCases<Type>): Type {
        return cases.family?.(this) ?? this
    }

    /**
     * THE μ-bound occurrence: resolved against the analyzing carrier —
     * the context (the traversal consuming this singleton) supplies the
     * carrier, exactly as a bound variable resolves against its context.
     */
    override resolveFamily(carrier: DataType): Type {
        return carrier
    }
}

/** Singleton instance of the μ-bound reference. */
export const Family = new FamilyType()

// ── Function type ─────────────────────────────────────────────────────────────

/** `σ → τ` — function type (blocks, predicates, transforms). */
export class FunType extends Type {
    constructor(
        readonly param: Type,
        readonly result: Type,
    ) {
        super()
    }

    equals(other: Type): boolean {
        return other instanceof FunType &&
            this.param.equals(other.param) &&
            this.result.equals(other.result)
    }

    toString(): string {
        return `(${this.param} → ${this.result})`
    }

    override dispatch<T>(cases: TypeCases<T>): T {
        return resolveCase(
            "fun",
            this,
            cases.fun === undefined
                ? undefined
                : (t: FunType) => cases.fun!(t, this.param, this.result),
            cases.default,
        )
    }

    /**
     * Bottom-up: both children mapped first, then the handler sees the
     * mapped param/result. `undefined` keeps the structurally-defaulted
     * node — the ORIGINAL when neither child moved (no allocation), a
     * rebuilt `FunType` when one did.
     */
    override map(cases: TypeCases<Type>): Type {
        const p = this.param.map(cases)
        const r = this.result.map(cases)
        return cases.fun?.(this, p, r) ??
            (p === this.param && r === this.result ? this : new FunType(p, r))
    }
}

// ── Data type (μ) ─────────────────────────────────────────────────────────────

/**
 * A variant constructor: `Cᵢ(field₁: σ₁, field₂: σ₂, ...)`.
 *
 * A field's type may be `Family` at the recursive position (the μ-bound α).
 * The fields array is frozen AT CONSTRUCTION: a variant is an immutable
 * value from the moment it exists, so a retained alias cannot mutate any
 * definition that carries it.
 */
export class Variant {
    readonly fields: readonly Field[]

    constructor(
        readonly name: string,
        fields: Field[],
    ) {
        this.fields = Object.freeze(fields)
        Object.freeze(this)
    }

    findField(name: string): Field | undefined {
        return this.fields.find((f) => f.name === name)
    }

    /**
     * Whether any field recurses — i.e. is typed at the μ-bound (`Family`).
     *
     * A variant knows this about itself; every consumer asking it otherwise has
     * to restate `fields.some(f => f.type instanceof FamilyType)` and take
     * responsibility for the `Family` kind test. This is the variant-level
     * counterpart of `Type.isUninhabited`.
     */
    isRecursive(): boolean {
        return this.fields.some((f) => f.isRecursive())
    }

    /** The recursive fields, in declaration order. */
    recursiveFields(): Field[] {
        return this.fields.filter((f) => f.isRecursive())
    }
}

/**
 * The type slot during construction: a resolved `Type`, or an unresolved
 * builder reference — the self-reference knot (a field may name the type
 * being built through its builder, resolved by `build()`).
 *
 * The union exists at CONSTRUCTION time only: `build()` rewrites builder
 * slots to the built instances, so every published `Field`/`Observer`
 * carries a genuine `Type` behind its getter. Reading the type of a
 * retained pre-build field throws loudly — nothing unresolved can leak
 * into the closed `Type` universe.
 */
export type TypeSlot = Type | DataTypeBuilder | CodataBuilder

/**
 * The read side of a type slot: a builder reference reaching a consumer is
 * a caller bug (a field that never went through `build()`) — rejected
 * loudly, never silently read as a type.
 */
function resolvedSlotType(slot: TypeSlot, what: string): Type {
    if (slot instanceof DataTypeBuilder || slot instanceof CodataBuilder) {
        throw new TypeError(
            `${what} is unresolved — its builder reference was never resolved by build()`,
        )
    }
    return slot
}

/** A field within a variant: `fieldName: Type` — frozen AT CONSTRUCTION. */
export class Field {
    #slot: TypeSlot

    constructor(
        readonly name: string,
        type: TypeSlot,
    ) {
        this.#slot = type
        Object.freeze(this)
    }

    /** The field's type — always a resolved `Type` on a published definition. */
    get type(): Type {
        return resolvedSlotType(this.#slot, `field "${this.name}"`)
    }

    /**
     * Whether this field is typed at the μ-bound (`Family`) — the recursion.
     *
     * The unary, intrinsic form of "is this a recursive field": the field asks
     * its own type rather than each consumer naming `FamilyType`. A slot still
     * held as a builder reference is unresolved and not a μ-bound occurrence.
     */
    isRecursive(): boolean {
        return this.#slot instanceof FamilyType
    }

    /**
     * Resolve an unresolved builder slot against a build group: the original
     * field when the slot is already a resolved type, a NEW field carrying
     * the built instance when the slot's lineage is in the group, a loud
     * rejection when the reference cannot resolve (a foreign lineage, or the
     * other construction kind — mixed data/codata groups are not supported).
     */
    resolveBuild(group: BuildGroup): Field | undefined {
        if (this.#slot instanceof DataTypeBuilder || this.#slot instanceof CodataBuilder) {
            const resolved = group.get(this.#slot.lineage)
            if (resolved === undefined) {
                throw new TypeError(
                    `field "${this.name}" references a builder outside the build group — ` +
                        `every unresolved reference must resolve within the same build call`,
                )
            }
            return new Field(this.name, resolved)
        }
        return undefined
    }
}

/**
 * The build-time resolution map: a lineage token (shared by every builder
 * derived from one `define()` call) → the instance publishing for it.
 */
export type BuildGroup = Map<object, DataType | CodataType>

/**
 * Resolve a parent **lineage** to the instance the group published for it.
 *
 * A lineage parent is the surface's form: `data P3 <: P2` may be written before
 * `data P2`, and `buildAll` orders the group so the parent is constructed first
 * (see `buildOrder`). The instance must already be in the group — a lineage that
 * is not is a reference outside the build call, which is a caller bug and is
 * rejected loudly rather than silently producing a parentless type.
 */
function parentFromGroup(lineage: object, group: BuildGroup): DataType {
    const resolved = group.get(lineage)
    if (resolved === undefined) {
        throw new TypeError(
            "a declared parent names no builder in the build group — a parent " +
                "reference must resolve within the same build call",
        )
    }
    if (!(resolved instanceof DataType)) {
        throw new TypeError(
            "a data type's parent must be a data type — the build group " +
                "resolved the parent lineage to a codata publication",
        )
    }
    return resolved
}

/**
 * The order to construct a group in: every parent lineage before the builder
 * that names it.
 *
 * Only a **lineage** parent imposes an order. A builder whose parent is an
 * already-published instance needs nothing constructed first, and a parentless
 * builder depends on nothing, so both keep their declaration position — which is
 * what makes the existing fixtures and same-group field references unchanged.
 * A cycle would leave no valid first element; it is rejected here rather than
 * looping, with resolution owning the diagnostic that points at the declaration
 * (`data A <: B` / `data B <: A`).
 */
function buildOrder(builders: readonly DataTypeBuilder[]): DataTypeBuilder[] {
    const byLineage = new Map<object, DataTypeBuilder>()
    for (const b of builders) byLineage.set(b.lineage, b)

    const ordered: DataTypeBuilder[] = []
    const placed = new Set<object>()
    const visiting = new Set<object>()

    const place = (b: DataTypeBuilder): void => {
        if (placed.has(b.lineage)) return
        if (visiting.has(b.lineage)) {
            throw new TypeError(
                `buildAll: the parent chain of "${b.name}" is a cycle — a ` +
                    `declaration cannot be its own ancestor`,
            )
        }
        visiting.add(b.lineage)
        const parent = b.parentLineage !== null ? byLineage.get(b.parentLineage) : undefined
        if (parent !== undefined) place(parent)
        visiting.delete(b.lineage)
        placed.add(b.lineage)
        ordered.push(b)
    }

    for (const b of builders) place(b)
    return ordered
}

/**
 * `μ α. Σᵢ Cᵢ(σᵢ)` — a recursive data type (initial algebra).
 *
 * The bound `α` is the recursive self-reference (`Family` in the surface syntax).
 * `variants` is the sum (tagged union). `parent` is the supertype for comb
 * inheritance (null for base types).
 *
 * Persistent construction (see the module doc): instances are immutable on
 * publication — the constructor is private, `define(name, parent?)` returns
 * a builder, and `build()` publishes a fresh frozen instance. Identity
 * tracks shape: two builds (or two builder derivations) are distinct
 * objects, which is what makes instance-keyed caches sound with no
 * precondition.
 */
export class DataType extends Type {
    // The variants array is swapped exactly once, inside `buildAll` (before
    // publication): instances are constructed with the raw variants, then
    // the resolved (knotted) variants replace them. A published instance
    // never changes again — `private` keeps the swap module-internal.
    private _variants: readonly Variant[]
    // The patterns array is frozen in the constructor (it never resolves
    // through the build group — a pattern is an AST, not a type reference).
    readonly patterns: readonly PatternAST[]
    readonly parent: DataType | null
    // The parent-chain pattern cache, computed AT CONSTRUCTION: the parent
    // must be a published (already cached) instance before any child can
    // reference it, so the chain walk reads only primed caches and the
    // whole instance freezes over the completed memo at `buildAll`. The
    // parse/typecheck/eval gates consult the pattern predicates per token —
    // the walk must not re-allocate per call.
    private readonly _allPatternsCache: readonly PatternAST[]

    private constructor(
        readonly name: string,
        variants: readonly Variant[],
        patterns: readonly PatternAST[],
        parent: DataType | null,
    ) {
        super()
        this._variants = Object.freeze(variants)
        this.patterns = Object.freeze([...patterns])
        this.parent = parent
        // The chain walk reads the PARENT's already-primed cache (a parent
        // is always a published, frozen instance — `define(name, parent)`
        // takes a built `DataType`, never a builder), so each comb link's
        // array is computed exactly once, at its own construction.
        this._allPatternsCache = Object.freeze([
            ...patterns,
            ...(parent?._allPatternsCache ?? []),
        ])
    }

    /** Begin construction: a builder handle for a data type definition. */
    static define(name: string, parent: DataType | null = null): DataTypeBuilder {
        return DataTypeBuilder.initial(name, parent)
    }

    /**
     * Build a mutually referencing group in one pass: every builder in the
     * group may reference every other (through the builder handle), and all
     * references resolve simultaneously at publication. Duplicate lineages
     * in one group reject.
     */
    static buildAll(...builders: DataTypeBuilder[]): DataType[] {
        if (builders.length === 0) return []
        const group: BuildGroup = new Map<object, DataType | CodataType>()
        for (const b of builders) {
            if (group.has(b.lineage)) {
                throw new TypeError(
                    `buildAll: the builder for ${b.name} appears twice — one lineage, one slot`,
                )
            }
            group.set(b.lineage, undefined as unknown as DataType | CodataType)
        }
        // Construction order: the instances exist first (nothing reads their
        // fields yet), the group fills with THOSE instances, then each
        // definition's variants resolve against the completed map and are
        // installed — the returned instances ARE the map's values, so a
        // knotted field names the final instance of its lineage. A mixed-kind
        // group (a data builder reaching a codata publication) rejects with a
        // message naming both kinds — the group is single-kind, never mixed.
        //
        // ONE slot cannot be knotted that way: the parent. The constructor reads
        // the parent's primed pattern cache, and that cache is computed at the
        // parent's own construction, so the parent must be CONSTRUCTED first.
        // A lineage parent therefore imposes an order (see `buildOrder`); a
        // published parent is already primed and imposes none.
        const order = buildOrder(builders)
        const instances = new Map<object, DataType>()
        for (const b of order) {
            const parent = b.parentLineage !== null
                ? parentFromGroup(b.parentLineage, group)
                : b.parent
            instances.set(
                b.lineage,
                new DataType(b.name, b.variants, b.patterns, parent),
            )
            group.set(b.lineage, instances.get(b.lineage)!)
        }
        builders.forEach((b) => {
            const instance = instances.get(b.lineage)!
            instance._variants = Object.freeze(resolveVariantFields(b.variants, group))
        })
        // Publication closes the definition: the freeze covers the whole
        // carrier (name, parent, the variants slot) — not just the arrays —
        // so a retained alias cannot mutate a published instance through
        // ordinary property writes. The last step of buildAll, after the
        // knot resolution has installed the final variants.
        const published = builders.map((b) => instances.get(b.lineage)!)
        for (const t of published) Object.freeze(t)
        return published
    }

    /**
     * The variants — a frozen array: the definition is immutable from the
     * moment it exists (post-construction mutation is impossible, not
     * merely rejected).
     */
    get variants(): readonly Variant[] {
        return this._variants
    }

    equals(other: Type): boolean {
        return other instanceof DataType && this.name === other.name
    }

    toString(): string {
        return this.name
    }

    override dispatch<T>(cases: TypeCases<T>): T {
        return resolveCase("data", this, cases.data, cases.default)
    }

    /** An atom: the base `map` default applies (no traversable sub-types). */
    override map(cases: TypeCases<Type>): Type {
        return cases.data?.(this) ?? this
    }

    /**
     * All variants from this type and its parent chain (comb inheritance) — a
     * **set**, own slot first.
     *
     * `surface-syntax.md` §4.1: "The child's variant set is the parent's variant
     * set plus its own." A re-declared variant is therefore ONE member, not two:
     * the child's declaration is the parent's narrowed (§4.1 "Field narrowing"),
     * so it *replaces* the inherited entry at that name. Returning both would
     * make the union a multiset, and every consumer that treats it as a sum
     * double-counts the variant — `finiteInhabitants` reports one inhabitant too
     * many per re-declaration, and `samplesFor`/`enumerateValues` draw the same
     * value twice.
     *
     * Order is the child's declarations first, then each ancestor's in chain
     * order, so a `.find` still answers with the most specific declaration.
     */
    allVariants(): Variant[] {
        const result = [...this.variants]
        if (this.parent) {
            const own = new Set(result.map((v) => v.name))
            for (const inherited of this.parent.allVariants()) {
                if (!own.has(inherited.name)) result.push(inherited)
            }
        }
        return result
    }

    /** Find a variant by name, searching the parent chain. */
    findVariant(name: string): Variant | undefined {
        return this.allVariants().find((v) => v.name === name)
    }

    /**
     * All patterns from this type and its parent chain (comb inheritance,
     * mirroring `allVariants`). The identity is the CANONICAL source
     * (`patternToString` — the round-trip normalization): callers key by
     * the canonical form, the same identity the registry's reverse index
     * and the token introduction carry.
     *
     * The result is CACHED at construction (`_allPatternsCache` — see the
     * field): the parent must be a published, already-cached instance before
     * any child references it, so the chain walk runs once per carrier at
     * its own construction. The parse/typecheck/eval gates consult the
     * pattern predicates per token, so the walk must not re-allocate per
     * call: a repeated call is an array read, not a chain traversal. The
     * cached array is frozen — a caller cannot mutate the carrier's view of
     * its own lineage.
     */
    allPatterns(): readonly PatternAST[] {
        return this._allPatternsCache
    }

    /**
     * Find a declared pattern by its CANONICAL source, searching the parent
     * chain. The canonical comparison (a parsed spelling vs the declared
     * AST's rendering) makes two spellings of one AST agree.
     */
    findPattern(canonicalSource: string): PatternAST | undefined {
        return this.allPatterns().find((p) => patternToString(p) === canonicalSource)
    }

    /** Whether this carrier (through its parent chain) declares variants. */
    get hasVariants(): boolean {
        // Short-circuit WITHOUT allocation: the own slot first, then the
        // parents' precomputed answer — no intermediate arrays. The same
        // memo discipline `allPatterns` applies (the variants walk runs at
        // publication through buildAll's freeze, so the answer is stable).
        if (this.variants.length > 0) return true
        return this.parent?.hasVariants ?? false
    }

    /**
     * Whether this carrier (through its parent chain) declares patterns.
     *
     * The hot-path predicate (every token gate consults it), short-circuited
     * WITHOUT allocation: the own slot's length check first, then the
     * parents' precomputed answer. No intermediate arrays — a variant-only
     * carrier's gate check costs one property read.
     */
    get hasPatterns(): boolean {
        if (this.patterns.length > 0) return true
        return this.parent?.hasPatterns ?? false
    }
}

/**
 * The persistent builder for a `DataType`: `define` starts one, every
 * `addVariant` derives a NEW builder (the receiver's lineage is unchanged),
 * and `build()` publishes a fresh frozen instance carrying the accumulated
 * variants — the self-reference knot resolving on the way.
 */
export class DataTypeBuilder {
    /** The lineage token shared by every builder derived from one `define()`. */
    readonly lineage: object

    private constructor(
        readonly name: string,
        readonly parent: DataType | null,
        readonly variants: readonly Variant[],
        readonly patterns: readonly PatternAST[],
        lineage: object,
        /**
         * The parent this builder's group must construct first, when the parent
         * is another declaration in the same group rather than a published
         * instance. `define(name, parent)` sets `parent`; `withParent(parent)`
         * sets this slot, so a surface child declared before its parent still
         * links to it.
         */
        readonly parentLineage: object | null = null,
    ) {
        this.lineage = lineage
    }

    static initial(name: string, parent: DataType | null): DataTypeBuilder {
        return new DataTypeBuilder(name, parent, [], [], {}, null)
    }

    /**
     * Declare this builder's parent as **another builder in the same group**.
     *
     * The surface has no declaration-ordering rule, so a child may be written
     * before its parent; a published instance cannot be passed because it does
     * not exist yet. The lineage is resolved at construction, once `buildAll`
     * has ordered the group so the parent is built first (the parent's pattern
     * cache must already be primed — see `DataType`'s constructor).
     */
    withParent(parent: DataTypeBuilder): DataTypeBuilder {
        return new DataTypeBuilder(
            this.name,
            this.parent,
            this.variants,
            this.patterns,
            this.lineage,
            parent.lineage,
        )
    }

    /** Derive a builder carrying these variants in addition to the current ones. */
    addVariant(...variants: Variant[]): DataTypeBuilder {
        return new DataTypeBuilder(
            this.name,
            this.parent,
            [...this.variants, ...variants],
            this.patterns,
            this.lineage,
            this.parentLineage,
        )
    }

    /**
     * Derive a builder carrying these pattern members in addition to the
     * current ones. Patterns are given as PARSED ASTs (the same shape the
     * declaration machinery produces — `parsePattern` at the source edge); a
     * source string is spelled through `parsePattern` first. The pattern
     * slot freezes at publication exactly as the variants slot does — a
     * registered type's declared patterns cannot mutate after the fact (the
     * registry's reverse index would otherwise drift from the declaration).
     */
    addPattern(...patterns: PatternAST[]): DataTypeBuilder {
        return new DataTypeBuilder(
            this.name,
            this.parent,
            this.variants,
            [...this.patterns, ...patterns],
            this.lineage,
            this.parentLineage,
        )
    }

    /** Publish a fresh immutable instance (two builds are distinct objects). */
    build(): DataType {
        return DataType.buildAll(this)[0]!
    }
}

/**
 * A group's variants with the knot resolved: fields whose slots are already
 * resolved types keep their ORIGINAL objects (no allocation); unresolved
 * builder references produce NEW fields carrying the built instance.
 */
function resolveVariantFields(
    variants: readonly Variant[],
    group: BuildGroup,
): Variant[] {
    return variants.map((variant) => {
        const mapped = variant.fields.map((f) => f.resolveBuild(group))
        return mapped.some((f) => f !== undefined)
            ? new Variant(variant.name, mapped.map((f, i) => f ?? variant.fields[i]!))
            : variant
    })
}

/** The observers' counterpart of `resolveVariantFields` (one slot per observer). */
function resolveObserverFields(
    observers: readonly Observer[],
    group: BuildGroup,
): Observer[] {
    return observers.map((observer) => observer.resolveBuild(group) ?? observer)
}

/**
 * The PATTERN-CARRIER type guard: a `DataType` whose declaration (through
 * its parent chain — comb inheritance) carries pattern members. A carrier
 * with pattern members is the ONE pattern-carrying shape — a carrier whose
 * members are pattern constructors is a `DataType` with a patterns slot, the
 * same class the variant dispatches read, so both member kinds flow through
 * one type.
 *
 * As a type predicate it narrows `Type` to `DataType` — the checker's
 * `matchedToken`/`matchedPattern` premise checks and every grammar gate
 * consult the same shape test the action's return type trusts.
 */
export function isPatternCarrierType(t: Type | undefined): t is DataType {
    return t instanceof DataType && t.hasPatterns
}

// ── Codata type (ν) ───────────────────────────────────────────────────────────

/**
 * `ν α. Πⱼ oⱼ(σⱼ)` — a corecursive codata type (final coalgebra).
 *
 * The bound `α` is the corecursive self-reference (`Self` in the surface syntax).
 * `observers` is the product (record of observations). `parent` is the supertype.
 *
 * Persistent construction mirrors `DataType` exactly: `define` returns a
 * builder, `addObserver` derives a new builder, `build()` publishes a fresh
 * frozen instance — immutable on publication, identity tracking shape.
 */
export class CodataType extends Type {
    // The observers array's pre-publication swap (see `DataType._variants`).
    private _observers: readonly Observer[]
    readonly parent: CodataType | null

    private constructor(
        readonly name: string,
        observers: readonly Observer[],
        parent: CodataType | null,
    ) {
        super()
        this._observers = Object.freeze(observers)
        this.parent = parent
    }

    /** Begin construction: a builder handle for a codata type definition. */
    static define(name: string, parent: CodataType | null = null): CodataBuilder {
        return CodataBuilder.initial(name, parent)
    }

    /**
     * Build a mutually referencing group in one pass (see
     * `DataType.buildAll`): the ν-side of a mutual knot — an observer may
     * name the codata type being built through any builder of the group.
     */
    static buildAll(...builders: CodataBuilder[]): CodataType[] {
        if (builders.length === 0) return []
        const group: BuildGroup = new Map<object, DataType | CodataType>()
        for (const b of builders) {
            if (group.has(b.lineage)) {
                throw new TypeError(
                    `buildAll: the builder for ${b.name} appears twice — one lineage, one slot`,
                )
            }
            group.set(b.lineage, undefined as unknown as DataType | CodataType)
        }
        const instances = builders.map((b) => new CodataType(b.name, b.observers, b.parent))
        builders.forEach((b, i) => group.set(b.lineage, instances[i]!))
        builders.forEach((b, i) => {
            instances[i]!._observers = Object.freeze(resolveObserverFields(b.observers, group))
        })
        // Publication closes the definition (see `DataType.buildAll`): the
        // freeze covers the whole carrier, the last step of buildAll.
        for (const t of instances) Object.freeze(t)
        return instances
    }

    /**
     * The observers — a frozen array (see `DataType.variants`): immutable
     * from the moment the definition exists.
     */
    get observers(): readonly Observer[] {
        return this._observers
    }

    equals(other: Type): boolean {
        return other instanceof CodataType && this.name === other.name
    }

    toString(): string {
        return this.name
    }

    override dispatch<T>(cases: TypeCases<T>): T {
        return resolveCase("codata", this, cases.codata, cases.default)
    }

    /** An atom: the base `map` default applies (no traversable sub-types). */
    override map(cases: TypeCases<Type>): Type {
        return cases.codata?.(this) ?? this
    }

    /**
     * All observers from this type and its parent chain — a **set**, own slot
     * first, mirroring `allVariants`. A re-declared observer replaces the
     * inherited entry at that name rather than appearing twice, so a consumer
     * treating the result as a product does not count the slot twice.
     */
    allObservers(): Observer[] {
        const result = [...this.observers]
        if (this.parent) {
            const own = new Set(result.map((o) => o.name))
            for (const inherited of this.parent.allObservers()) {
                if (!own.has(inherited.name)) result.push(inherited)
            }
        }
        return result
    }

    /** Find an observer by name, searching the parent chain. */
    findObserver(name: string): Observer | undefined {
        return this.allObservers().find((o) => o.name === name)
    }
}

/**
 * The persistent builder for a `CodataType` (see `DataTypeBuilder`):
 * `define` starts one, `addObserver` derives a new builder, `build()`
 * publishes a fresh frozen instance with the knot resolved.
 */
export class CodataBuilder {
    /** The lineage token shared by every builder derived from one `define()`. */
    readonly lineage: object

    private constructor(
        readonly name: string,
        readonly parent: CodataType | null,
        readonly observers: readonly Observer[],
        lineage: object,
    ) {
        this.lineage = lineage
    }

    static initial(name: string, parent: CodataType | null): CodataBuilder {
        return new CodataBuilder(name, parent, [], {})
    }

    /** Derive a builder carrying these observers in addition to the current ones. */
    addObserver(...observers: Observer[]): CodataBuilder {
        return new CodataBuilder(
            this.name,
            this.parent,
            [...this.observers, ...observers],
            this.lineage,
        )
    }

    /** Publish a fresh immutable instance (two builds are distinct objects). */
    build(): CodataType {
        return CodataType.buildAll(this)[0]!
    }
}

/**
 * An observer declaration: `oⱼ: σⱼ`. A continuation observer's type names
 * the codata type itself (the ν-side self-reference — a data field, not a
 * flag; `allObservers` reads it like any other observer type).
 *
 * The type slot follows `Field`'s discipline: a builder reference is
 * accepted at construction (the self-reference knot) and resolved by
 * `build()`; the public `type` getter always hands back a genuine `Type`.
 */
export class Observer {
    private readonly slot: TypeSlot

    constructor(
        readonly name: string,
        type: TypeSlot,
        readonly isContinuation: boolean = false,
    ) {
        this.slot = type
    }

    /** The observer's type — always a resolved `Type` on a published definition. */
    get type(): Type {
        return resolvedSlotType(this.slot, `observer "${this.name}"`)
    }

    /**
     * Resolve an unresolved builder slot against a build group (see
     * `Field.resolveBuild`): the original observer when already resolved, a
     * NEW observer carrying the built instance when the reference resolves,
     * a loud rejection otherwise.
     */
    resolveBuild(group: BuildGroup): Observer | undefined {
        if (this.slot instanceof DataTypeBuilder || this.slot instanceof CodataBuilder) {
            const resolved = group.get(this.slot.lineage)
            if (resolved === undefined) {
                throw new TypeError(
                    `observer "${this.name}" references a builder outside the build group — ` +
                        `every unresolved reference must resolve within the same build call`,
                )
            }
            return new Observer(this.name, resolved, this.isContinuation)
        }
        return undefined
    }
}

// ── Token type ────────────────────────────────────────────────────────────────

/** `Token` — raw matched text from the lexer. The one non-μ/ν primitive. */
/**
 * `@Token` — the raw matched text (`lc.md` §2.1).
 *
 * The type belongs to Lapis Core alone: a pattern fold's handler binds the
 * matched token under the fixed name `match`, and a program consumes that
 * binding rather than writing the type.
 *
 * **The `@` is load-bearing.** `typeName` is `[A-Z][A-Za-z0-9_]*`, so no
 * declaration can be spelled `@Token` — which means the type and a user's `data
 * Token` are now two different names rather than one contested one. The
 * sigil marks a *core-owned* type at the site where the name is written, the
 * same role `#name` plays for an operation reference.
 */
export class TokenType extends Type {
    equals(other: Type): boolean {
        return other instanceof TokenType
    }

    toString(): string {
        return "@Token"
    }

    override dispatch<T>(cases: TypeCases<T>): T {
        return resolveCase("token", this, cases.token, cases.default)
    }

    /** An atom: the base `map` default applies (no traversable sub-types). */
    override map(cases: TypeCases<Type>): Type {
        return cases.token?.(this) ?? this
    }
}

/** Singleton instance of the Token type. */
export const Token = new TokenType()

// ── Lattice bounds ────────────────────────────────────────────────────────────

/** `Any` — the top of the subtyping lattice. Every type is a subtype of Any. */
export class AnyType extends Type {
    equals(other: Type): boolean {
        return other instanceof AnyType
    }

    /** `Any` is the lattice top (`S-Top`). */
    override isTop(): boolean {
        return true
    }

    toString(): string {
        return "Any"
    }

    override dispatch<T>(cases: TypeCases<T>): T {
        return resolveCase("any", this, cases.any, cases.default)
    }

    /** An atom: the base `map` default applies (no traversable sub-types). */
    override map(cases: TypeCases<Type>): Type {
        return cases.any?.(this) ?? this
    }
}

/** `Nothing` — the bottom of the subtyping lattice. Subtype of every type. */
export class NothingType extends Type {
    equals(other: Type): boolean {
        return other instanceof NothingType
    }

    /** `Nothing` is the uninhabited type (`S-Bot`). */
    override isUninhabited(): boolean {
        return true
    }

    toString(): string {
        return "Nothing"
    }

    override dispatch<T>(cases: TypeCases<T>): T {
        return resolveCase("nothing", this, cases.nothing, cases.default)
    }

    /** An atom: the base `map` default applies (no traversable sub-types). */
    override map(cases: TypeCases<Type>): Type {
        return cases.nothing?.(this) ?? this
    }
}

/** Singleton instances of the lattice bounds. */
export const Any = new AnyType()
export const Nothing = new NothingType()

// ── Intersection type ─────────────────────────────────────────────────────────

/** `σ ∧ τ` — intersection type. A value of type `σ ∧ τ` satisfies both. */
export class IntersectionType extends Type {
    constructor(
        readonly left: Type,
        readonly right: Type,
    ) {
        super()
    }

    equals(other: Type): boolean {
        return other instanceof IntersectionType &&
            this.left.equals(other.left) &&
            this.right.equals(other.right)
    }

    toString(): string {
        return `(${this.left} ∧ ${this.right})`
    }

    override dispatch<T>(cases: TypeCases<T>): T {
        return resolveCase(
            "intersection",
            this,
            cases.intersection === undefined
                ? undefined
                : (t: IntersectionType) => cases.intersection!(t, this.left, this.right),
            cases.default,
        )
    }

    /**
     * Bottom-up: both children mapped first, then the handler sees the
     * mapped left/right. `undefined` keeps the structurally-defaulted
     * node — the ORIGINAL when neither child moved, rebuilt otherwise.
     */
    override map(cases: TypeCases<Type>): Type {
        const l = this.left.map(cases)
        const r = this.right.map(cases)
        return cases.intersection?.(this, l, r) ??
            (l === this.left && r === this.right ? this : new IntersectionType(l, r))
    }
}

// ── Polymorphic type (F<:) ────────────────────────────────────────────────────

/**
 * `∀α <: σ. τ` — a bounded polymorphic type (universal quantification).
 *
 * The bound `σ` constrains the type variable `α`. The body `τ` may reference `α`.
 * This is distinct from `FunType(σ, τ)` — a function type `σ → τ` is not
 * polymorphic. `T-TApp` requires a `PolymorphicType`, not a `FunType`.
 */
export class PolymorphicType extends Type {
    constructor(
        readonly typeVarName: string,
        readonly bound: Type,
        readonly body: Type,
    ) {
        super()
    }

    equals(other: Type): boolean {
        return other instanceof PolymorphicType &&
            this.typeVarName === other.typeVarName &&
            this.bound.equals(other.bound) &&
            this.body.equals(other.body)
    }

    toString(): string {
        return `∀${this.typeVarName} <: ${this.bound}. ${this.body}`
    }

    override dispatch<T>(cases: TypeCases<T>): T {
        return resolveCase(
            "polymorphic",
            this,
            cases.polymorphic === undefined
                ? undefined
                : (t: PolymorphicType) => cases.polymorphic!(t, this.bound, this.body),
            cases.default,
        )
    }

    /**
     * Bottom-up: the bound and body mapped first, then the handler sees
     * the mapped children. `undefined` keeps the structurally-defaulted
     * node — the ORIGINAL when neither child moved, rebuilt otherwise.
     *
     * Shadowing note: the handler runs AFTER the children are mapped; a
     * shadowing handler returns the ORIGINAL node (discarding the mapped
     * children), so a substitution's no-descend rule is expressed by
     * returning the original binder.
     */
    override map(cases: TypeCases<Type>): Type {
        const b = this.bound.map(cases)
        const body = this.body.map(cases)
        return cases.polymorphic?.(this, b, body) ??
            (b === this.bound && body === this.body
                ? this
                : new PolymorphicType(this.typeVarName, b, body))
    }
}

// ── Type context (Δ) ──────────────────────────────────────────────────────────

/**
 * `Δ` — the type variable context, mapping type variable names to their bounds.
 * Used for bounded quantification (F<:).
 */
export class TypeVarEnv {
    private readonly bindings: Map<string, Type>

    constructor(entries?: Map<string, Type>) {
        this.bindings = entries ?? new Map()
    }

    lookup(name: string): Type | undefined {
        return this.bindings.get(name)
    }

    extend(name: string, bound: Type): TypeVarEnv {
        const next = new Map(this.bindings)
        next.set(name, bound)
        return new TypeVarEnv(next)
    }
}

// ── Term variable context (Γ) ─────────────────────────────────────────────────

/**
 * `Γ` — the term variable context, mapping term names to their types.
 * This is the inherited attribute threaded through the typing rules.
 */
export class TypeEnv {
    private readonly bindings: Map<string, Type>

    constructor(entries?: Map<string, Type>) {
        this.bindings = entries ?? new Map()
    }

    lookup(name: string): Type | undefined {
        return this.bindings.get(name)
    }

    extend(name: string, type: Type): TypeEnv {
        const next = new Map(this.bindings)
        next.set(name, type)
        return new TypeEnv(next)
    }

    /** Check if a name is bound. */
    has(name: string): boolean {
        return this.bindings.has(name)
    }
}

// ── Structural dispatch (the TypeCases protocol) ─────────────────────────────

/**
 * The case protocol over the Type universe — the one dispatch every pass
 * shares. Each case handler receives the type (narrowed) and, for the
 * composite kinds, its recursive sub-types.
 *
 * Consumers invoke the dispatch polymorphically: `t.dispatch(cases)` (the
 * classification fold) and `t.map(cases)` (the bottom-up transformation) are
 * virtual methods on `Type`, implemented per subclass — a new Type subclass
 * implements its own arm, so the closed universe is enforced by the class
 * hierarchy itself. The case tables stay external: per-judgment actions are
 * supplied per call.
 *
 * **Every arm is optional, and every arm defaults.** Omitting a kind is not a
 * caller bug but the normal case: an analysis states the kinds it distinguishes
 * and says nothing about the rest. `dispatch` defaults an unmatched kind to
 * `cases.default(this)`; `map` defaults to the identity (the node unchanged for
 * atoms, rebuilt from mapped children for composites). This is what keeps a new
 * Type subclass from forcing an edit in every consumer — the defect the
 * all-required table carried. A consumer that genuinely must see every kind
 * asks for that explicitly with `exhaustive`.
 *
 * The handler returns are optional-result (`T | undefined`) so an arm can
 * decline for a *value* reason (e.g. "this field carrier contributes no
 * context"), which `map` reads as "keep the structural default".
 *
 * Composite arms receive the children as **`Type`, not `T`**: dispatch does not
 * recurse, so the sub-types handed to `fun`/`intersection`/`polymorphic` are the
 * node's own children, not case results. Typing them `T` would be a lie the old
 * `RequiredCases` laundered through `any`; a consumer that wants case results at
 * the children calls `child.dispatch(cases)` itself (which is what `map` does).
 */
export interface TypeCases<T> {
    typeVar?: (t: TypeVar) => T | undefined
    family?: (t: FamilyType) => T | undefined
    fun?: (t: FunType, param: Type, result: Type) => T | undefined
    data?: (t: DataType) => T | undefined
    codata?: (t: CodataType) => T | undefined
    token?: (t: TokenType) => T | undefined
    any?: (t: AnyType) => T | undefined
    nothing?: (t: NothingType) => T | undefined
    intersection?: (t: IntersectionType, left: Type, right: Type) => T | undefined
    polymorphic?: (t: PolymorphicType, bound: Type, body: Type) => T | undefined
    /**
     * The fallback: every kind this table does not name. Receives the type at
     * the root's narrowest declared form (`Type`), which is what an analysis
     * lumping kinds together actually uses.
     */
    default?: (t: Type) => T | undefined
}

/**
 * Whether `type` is `ancestor` or descends from it through `<:`.
 *
 * The directional form the registry's pattern re-claim needs: only a
 * *descendant* re-claims an inherited name, so a caller that reached for the
 * symmetric test here would silently re-point an ancestor's entry at its child.
 *
 * Chain identity is object identity — `parent` links are published instances.
 * That is the right test for the *chain*, and it is not the declaration test:
 * two builds that share a declaration are `equals` (see `inSameFamily`), but
 * neither is in the other's chain.
 *
 * Cycle-guarded, because a malformed hierarchy must not hang the lattice.
 */
export function descendsFrom(
    type: DataType | CodataType,
    ancestor: DataType | CodataType,
): boolean {
    const seen = new Set<DataType | CodataType>()
    let current: DataType | CodataType | null = type
    while (current !== null) {
        if (current === ancestor) return true
        if (seen.has(current)) return false
        seen.add(current)
        current = current.parent
    }
    return false
}

/**
 * Whether two carriers are related by `<:` — one is the other, or one descends
 * from the other through a declared chain.
 *
 * This is the family premise of `S-Data-Width`/`S-Data-Depth` and
 * `S-Codata-Width`/`S-Codata-Depth` (`lc.md` §4.2–§4.3): width and depth relate
 * carriers *within* one family and never relate two declarations, however alike
 * their member sets are.
 *
 * **The declared chain only, by construction.** The test is instance identity,
 * because a `parent` link really is a link between two published types. The
 * `equals` case — two builds that share one declaration — is *not* included
 * here, and deliberately: `isSubtype` runs `S-Refl` **before** it dispatches on
 * kind, so a pair of the same type is already admitted by `equals` and never
 * reaches this premise. Repeating the test here would be a second, unreachable
 * definition of the same judgement — the "stated in two places, enforced in one"
 * shape this repository tracks.
 *
 * That also means the reading of `~`'s reflexive case is unobservable through
 * the subtype relation: `equals`-by-name and identity agree on every pair that
 * reaches this function, because a pair they disagree on is admitted earlier.
 * The one caller that *can* see the difference is the registry's pattern
 * re-claim, which needs the strict, directional form — see `descendsFrom`.
 */
export function inSameFamily(
    a: DataType | CodataType,
    b: DataType | CodataType,
): boolean {
    return descendsFrom(a, b) || descendsFrom(b, a)
}

/**
 * A case table that must name every kind — the opt-in exhaustive form.
 *
 * `TypeCases` with `default` removed and every remaining arm required. It is
 * assignable to `TypeCases`, so it passes anywhere a case table is accepted;
 * the value of the alias is at the *declaration* site — annotate a local as
 * `ExhaustiveCases<T>` and a missing kind becomes a compile error, so adding a
 * Type subclass breaks exactly the tables that asked to be broken.
 */
export type ExhaustiveCases<T> = {
    // deno-lint-ignore no-explicit-any
    [K in Exclude<keyof TypeCases<T>, "default">]-?: (t: any, ...rest: any[]) => T
}

/**
 * A `default` arm that accepts every kind — the "yes, this is a Type" answer.
 *
 * A consumer that does not care which kind it received (a membership test, a
 * tag that lumps kinds together) uses this as its `default:` instead of
 * enumerating all ten arms. It cannot go stale: a kind added later falls here
 * too. The name is the semantic one, so the call site reads as what it means.
 *
 * The parameter is deliberately unused — the answer is the same for every kind,
 * which is precisely why no arm is needed.
 */
export function isTypeKind(): true {
    return true
}

/**
 * The shared tail of every `dispatch` arm: the named arm, else the table's
 * `default`, else a loud caller bug.
 *
 * Presence of the handler decides, not its result. That distinction matters
 * because `T` may itself include `undefined` (`dispatch<Ctx | undefined>`): an
 * arm that is *present* and yields `undefined` has answered "nothing here",
 * whereas an *absent* arm has not been asked at all. Testing `!== undefined`
 * on the function rather than on its return is what keeps those two apart, and
 * it is why `??` on the results would be wrong.
 *
 * The `as T` asserts only that a present handler's result conforms to the table's
 * declared `T | undefined`; when `T` excludes `undefined` a handler yielding it
 * is a caller bug, which `ExhaustiveCases` rules out at the declaration site.
 */
function resolveCase<T>(
    kind: string,
    self: Type,
    arm: ((t: never) => T | undefined) | undefined,
    fallback: ((t: Type) => T | undefined) | undefined,
): T {
    const handler = arm ?? fallback
    if (handler === undefined) {
        throw new TypeError(
            `Type.dispatch: no "${kind}" arm and no default — a case table must ` +
                `answer for every kind it is asked about`,
        )
    }
    return handler(self as never) as T
}

/**
 * The free-function surface for the virtuals (compatibility exports): the
 * dispatch itself lives on the subclasses as `Type.dispatch`/`Type.map` —
 * these are the same-signature entry points the original API carried, so
 * existing consumers keep importing them. New code calls the methods
 * directly.
 */

/**
 * The classification-style fold — the virtual `Type.dispatch`. Free-function
 * surface.
 */
export function foldType<T>(t: Type, cases: TypeCases<T>): T {
    return t.dispatch(cases)
}

/**
 * The bottom-up transformation — the virtual `Type.map`. Free-function
 * surface.
 */
export function mapType(t: Type, cases: TypeCases<Type>): Type {
    return t.map(cases)
}
