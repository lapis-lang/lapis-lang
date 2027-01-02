/**
 * LC Type Checker — a grammar subclass that type-checks LC terms during parsing.
 *
 * Following the stlc.ts pattern from lang-forma: the typing judgment
 * `Γ ⊢ t : σ` becomes a parameterised production `exprProd(Γ): Parser<Type>`.
 * `bind` threads the extended Γ through sub-productions.
 * `@requires` encodes premises (graceful failure = ill-typed).
 * `@ensures` encodes conclusions (throws on violation = compiler bug).
 * Rejection (empty parse forest) = type error.
 *
 * Typing rules (lc.md §5):
 *
 *   T-Var:      x:σ ∈ Γ  ⟹  Γ ⊢ x : σ
 *   T-Abs:      Γ, x:σ ⊢ t : τ  ⟹  Γ ⊢ λx:σ.t : σ → τ
 *   T-App:      Γ ⊢ t : σ→τ  ∧  Γ ⊢ u : σ  ⟹  Γ ⊢ t u : τ
 *   T-Let:      Γ ⊢ t : σ  ∧  σ <: τ  ∧  Γ, x:τ ⊢ u : τ'  ⟹  Γ ⊢ let x:τ=t in u : τ'
 *   T-Variant:  Γ ⊢ tⱼ : Fₖ(T)[α:=T]  ⟹  Γ ⊢ Cₖ(tⱼ) : T
 *   T-Fold:     Γ ⊢ e : T (variant arm) ∨ e : match(pₖ) (pattern arm)
 *               ∧ every declared member has a handler  ⟹  σ (the joined
 *               arm types — variant arms via the fixpoint, pattern arms
 *               σ-CONSTANT for ONE COMMON σ: divergence is a rejected
 *               branch; the pattern bodies bind `match : Token`, no σ
 *               recirculation)
 *   T-Obs:      Γ ⊢ e : T  ⟹  Γ ⊢ e.oₖ : Gₖ(T)[α:=T]
 *   T-Unfold:   Γ ⊢ s : Σ  ∧  Γ ⊢ gⱼ : Σ→Gⱼ(Σ)[α:=Σ]  ⟹  Γ ⊢ unfold [T] s {...} : T
 *   T-Cofold:   Γ ⊢ e : T  ∧  Γ ⊢ t : Πⱼ(Gⱼ(σ)[α:=σ])→σ  ⟹  Γ ⊢ cofold [T] e {...} : σ
 *   T-TAbs:     Δ, α<:σ ⊢ t : τ  ⟹  Δ ⊢ Λα<:σ.t : ∀α<:σ.τ
 *   T-TApp:     Γ ⊢ t : ∀α<:σ.τ  ∧  Δ ⊢ T₂<:σ  ⟹  Γ ⊢ t[T₂] : τ[α:=T₂]
 *   T-Op:       Ω(op) = σ₁→...→σₙ→τ  ∧  Γ ⊢ tᵢ : σᵢ  ⟹  Γ ⊢ op(t₁,...,tₙ) : τ
 *   T-Sub:      Γ ⊢ t : σ  ∧  σ <: τ  ⟹  Γ ⊢ t : τ  (applied at use sites via isSubtype)
 *
 * T-Fold uses parseToFixpoint for circular attribute flow: σ is refined
 * iteratively until convergence (σ₀ = DataType, σₙ₊₁ = join of handler body types).
 *
 * See _docs/theory/lc.md §5 for the formal specification.
 * See _docs/theory/grammar-as-semantics.md for the architecture.
 */

import {
    char,
    empty,
    ensures,
    epsilon,
    or,
    type Parser,
    requires,
    rule,
    sepBy,
    seq,
    type Span,
} from "@lapis-lang/lang-forma"

import {
    Any,
    CodataType,
    DataType,
    FamilyType,
    FunType,
    isPatternCarrierType,
    Nothing,
    PolymorphicType,
    Token,
    type Type,
    TypeEnv,
    TypeVarEnv,
} from "./types.ts"

import { AbstractLC, type LCShape } from "./grammar.ts"

import { type OpSig, OpWellFormedness } from "./ops.ts"

import { isSubtype, isTypeValue, join, typeEquals } from "./subtyping.ts"

import { patternToString } from "./pattern_lang.ts"

// ── Shape for type checking ───────────────────────────────────────────────────

interface TypeCheckShape extends LCShape {
    expr: Type
    atom: Type
    type: Type
}

// ── Combined typing context (Γ + Δ) ──────────────────────────────────────────

/**
 * The inherited context for type checking bundles the term-variable context
 * `Γ` (TypeEnv) and the type-variable context `Δ` (TypeVarEnv). The base
 * grammar's `ctx` is `unknown`; the type checker uses this pair so that
 * `typeVarCtx` can extract Δ and `extendCtx`/`extendTypeVarCtx` can extend
 * the correct half.
 */
class TypeCheckCtx {
    constructor(
        readonly gamma: TypeEnv,
        readonly delta: TypeVarEnv = new TypeVarEnv(),
        /**
         * The **seed type** whose recursive positions are being filled, if this
         * context is an unfold arm's body.
         *
         * **A recursive position in a generator holds a SEED, not a carrier.** The
         * surface writes `rest: pred`, and `pred` is the next seed — the
         * evaluation rule descends through it (`evalDataUnfold`) rather than
         * storing a built layer there. So inside this mode a `Family`-typed field
         * accepts the seed type, which is what `T-Unfold-Data`'s
         * `gᵢ : Π(fields of cᵢ) → Πⱼ Fⱼ(Σ)` premise says: the position's type is
         * the seed, not the carrier.
         */
        readonly unfoldSeed: DataType | undefined = undefined,
    ) {}

    /** True if `ctx` is a `TypeCheckCtx`. */
    static is(ctx: unknown): ctx is TypeCheckCtx {
        return ctx instanceof TypeCheckCtx
    }
}

// ── Well-formedness check for @ensures ────────────────────────────────────────

/**
 * Substitute `replacement` for type variable `varName` in `type`.
 * Used by T-TApp to compute τ[α := T₂]. The binder scopes over its BODY
 * only: a polymorphic type binding `varName` stops the substitution inside
 * the body (α is shadowed) — but the BOUND is parsed under the outer
 * type-variable context (the binder does not scope over its own bound), so
 * an occurrence of the variable there must still be substituted
 * (`∀A <: A. A` under `A := Any` becomes `∀A <: Any. A`).
 *
 * Routed through `type.map` — the type universe's one structural traversal;
 * only the kinds that can hold the variable are spelled. The polymorphic
 * handler composes the shadowing rule explicitly (bound mapped, body
 * original — identity-reused when nothing moved); the non-shadowing case
 * returns `undefined`, delegating to the structural default: the
 * original binder is reused when no child moved (no allocation), rebuilt
 * only when a child moved.
 */
function substituteTypeVar(type: Type, varName: string, replacement: Type): Type {
    return type.map({
        typeVar: (tv) => (tv.name === varName ? replacement : tv),
        polymorphic: (pt, bound) => {
            if (pt.typeVarName !== varName) return undefined
            // Shadowed body — but the bound still carries the substitution
            // (it is under the OUTER context): rebuild when the mapped bound
            // moved, reuse the original binder when it did not.
            if (bound === pt.bound) return pt
            return new PolymorphicType(pt.typeVarName, bound, pt.body)
        },
    })
}

/**
 * Check that a type is well-formed (a proper Type instance, not undefined or
 * a broken value). Used by @ensures contracts to verify the conclusion of
 * each typing rule produces a valid type.
 *
 * Progress follows from @requires premises + grammar structure, not from
 * this check. This check catches implementation bugs (returning undefined
 * or non-Type values from a typing rule).
 */
function isWellFormedType(t: Type | undefined): boolean {
    // The shared closed-universe membership test (subtyping.ts's
    // `isTypeValue` — the ONE definition both the lattice boundary and
    // this grammar-edge check read): a new Type subclass cannot satisfy
    // one consumer while being refused by the other. The undefined/null
    // pre-check is the grammar edge's own shape (a failed premise can
    // leave the slot empty); the nullability is exactly what
    // `isTypeValue` rejects.
    return t !== undefined && t !== null && isTypeValue(t)
}

/**
 * One span-captured pattern-fold handler record (the pattern arm's handler
 * shape): the pattern's CANONICAL source (the gate's resolution — the same
 * key the exhaustiveness check and the evaluator's dispatch read), the
 * body's source span (the evaluator replays it under the fold's ambient
 * environment), and the body's TYPE (checked once under `match : Token` —
 * the checker needs no re-parse, there is no σ to refine).
 */
/**
 * A fold handler arm — ONE discriminated record for both member kinds (the
 * merged fold form): a VARIANT arm carries the constructor's bindings
 * (rebound to the fixpoint's current σ); a PATTERN arm carries the pattern's
 * CANONICAL source and its σ-CONSTANT body type (the body never mentions σ,
 * so it enters the join every round at no cost). Exactly one payload is
 * present — the `kind` tag is the record's discriminant.
 */
type SpanFoldRecord =
    | {
        readonly kind: "variant"
        readonly variantName: string
        readonly bindings: string[]
        readonly bodySpan: Span
        readonly ctx: TypeCheckCtx
    }
    | {
        readonly kind: "pattern"
        readonly patternSource: string
        readonly bodySpan: Span
        readonly bodyType: Type
    }

// ── The type-checking grammar ─────────────────────────────────────────────────

/**
 * One-pass type checker. Parses LC text and produces types.
 *
 *   parseWith("\\x:Int. x", TypeEnv.empty()) → Set { FunType(Int, Int) }
 *   parseWith("\\x:Int. x x", TypeEnv.empty()) → Set {} (ill-typed — empty forest)
 *
 * Inference rules encoded as semantic actions:
 *
 *   T-Var:  Γ(x) = σ  ⟹  Γ ⊢ x : σ          (@requires: x must be in Γ)
 *   T-Abs:  Γ, x:σ ⊢ t : τ  ⟹  Γ ⊢ λx:σ.t : σ → τ
 *   T-App:  Γ ⊢ t : σ→τ  ∧  Γ ⊢ u : σ  ⟹  Γ ⊢ t u : τ  (@requires: domain match)
 *   T-Let:  Γ ⊢ t : σ  ∧  σ <: τ  ∧  Γ, x:τ ⊢ u : τ'  ⟹  Γ ⊢ let x:τ=t in u : τ'
 */
export class LCTypeCheck extends AbstractLC<TypeCheckShape> {
    /**
     * Parse and type-check input under `gamma`.
     * Returns the set of possible types (usually one; empty = ill-typed).
     */
    parseWith(input: string, gamma: TypeEnv): Set<Type> {
        return this._parseWith(input, this.exprProd(new TypeCheckCtx(gamma)))
    }

    override start(): Parser<Type> {
        return this.exprProd(new TypeCheckCtx(new TypeEnv()))
    }

    // ── Context extension: extend Γ with x:σ ─────────────────────────────────

    protected override extendCtx(ctx: unknown, name: string, type: Type): unknown {
        if (TypeCheckCtx.is(ctx)) {
            return new TypeCheckCtx(
                ctx.gamma.extend(name, type),
                ctx.delta,
                ctx.unfoldSeed,
            )
        }
        return ctx
    }

    /** Extract Δ (type-variable context) from the inherited context. */
    protected override typeVarCtx(ctx: unknown): TypeVarEnv {
        return TypeCheckCtx.is(ctx) ? ctx.delta : new TypeVarEnv()
    }

    /** Extend the inherited context with an updated Δ. */
    protected override extendTypeVarCtx(ctx: unknown, delta: TypeVarEnv): unknown {
        if (TypeCheckCtx.is(ctx)) {
            return new TypeCheckCtx(ctx.gamma, delta, ctx.unfoldSeed)
        }
        return ctx
    }

    // NOTE: foldFieldType is NOT overridden here. The foldProd override below
    // uses spanFoldHandler (which binds Family fields to the carrier and
    // other fields to field.type) and parseToFixpoint for circular attribute
    // flow. The base foldProd (which calls foldFieldType) is never reached
    // because foldProd is overridden.

    // ── T-Abs: Γ, x:σ ⊢ t : τ  ⟹  Γ ⊢ λx:σ.t : σ → τ ─────────────────────────

    /**
     * @ensures Progress: a lambda is always a value (closure), so it trivially
     * satisfies Progress — no step needed.
     */
    @ensures(
        (_self: LCTypeCheck, _args: [string, Type, Type], _old, result: Type) =>
            result instanceof FunType,
        { rule: "T-Abs", role: "conclusion", formula: "result : σ → τ" },
    )
    protected lam(_param: string, type: Type, body: Type): Type {
        // The body type τ was computed by parsing the body under Γ + x:σ.
        // The result is σ → τ.
        return new FunType(type, body)
    }

    // ── T-App: Γ ⊢ t : σ→τ  ∧  Γ ⊢ u : σ  ⟹  Γ ⊢ t u : τ ─────────────────────

    /**
     * Application typing rule. The premise (fn must be a function type whose
     * domain matches arg's type) is enforced by the `appProd` override: it
     * checks the premise inline and returns `empty()` on failure, so the
     * ill-typed branch is rejected. The `@requires` decorator is declarative
     * metadata for the rule model; this action is bypassed on the production
     * path (the override computes the conclusion directly).
     */
    @requires(
        (_self: LCTypeCheck, fn: Type, arg: Type) =>
            fn instanceof FunType && isSubtype(arg, fn.param),
        { rule: "T-App", role: "premise", formula: "fn : σ → τ  ∧  arg <: σ" },
    )
    @ensures(
        (_self: LCTypeCheck, _args: [Type, Type], _old, result: Type) => isWellFormedType(result),
        { rule: "T-App", role: "conclusion", formula: "result : τ" },
    )
    protected app(fn: Type, _arg: Type): Type {
        // Premise enforced by @requires; body is the conclusion.
        return (fn as FunType).result
    }

    // ── T-Let: Γ ⊢ t : σ  ∧  σ <: τ  ∧  Γ, x:τ ⊢ u : τ'  ⟹  Γ ⊢ let x:τ=t in u : τ' ───

    /**
     * Let-binding typing rule. Premise 1 (def type <: declared type) is
     * enforced in the `letProd` override: if the definition's type is not a
     * subtype of the declared annotation, the override returns `empty<Type>()`
     * (empty parse forest — ill-typed). This method is only reached after
     * the premise check passes.
     *
     * This is the subsumption site for let-bindings: `let x:τ = (e : σ)`
     * where `σ <: τ` is accepted (the body sees `x : τ`, the widened type).
     * Subsumption is implicit — no standalone T-Sub production is needed;
     * each consumer site checks `isSubtype` in its own premise.
     *
     * @ensures Progress: let can always step (E-Let) if the value is not yet a
     * value, or is a value after evaluation. The result type is the body type.
     */
    @requires(
        (_self: LCTypeCheck, _name: string, type: Type, def: Type, _body: Type) =>
            isSubtype(def, type),
        { rule: "T-Let", role: "premise", formula: "def : σ  ∧  σ <: τ" },
    )
    @ensures(
        (_self: LCTypeCheck, _args: [string, Type, Type, Type], _old, result: Type) =>
            isWellFormedType(result),
        { rule: "T-Let", role: "conclusion", formula: "result : τ'" },
    )
    protected let_(_name: string, _type: Type, _def: Type, body: Type): Type {
        // Premise 1 is enforced in the `letProd` override (returns empty on
        // failure). The body type τ was computed under Γ + x:τ (the declared
        // type, widened via subsumption from the def's actual type σ).
        return body
    }

    // ── T-Var: Γ(x) = σ  ⟹  Γ ⊢ x : σ ────────────────────────────────────────

    /**
     * Variable typing rule. The premise (name must be bound in Γ) is
     * declarative metadata for the rule model: `varRef` is called from
     * `varProd`, and the production-path check lives in the `varProd`
     * override below, which rejects the branch (`empty<Type>()`) before the
     * contracted action is ever reached.
     *
     * @ensures Progress: a variable in a closed term is always substituted
     * before evaluation, so it can always step (or is already a value).
     */
    @requires(
        (_self: LCTypeCheck, name: string, ctx: unknown) =>
            TypeCheckCtx.is(ctx) && ctx.gamma.lookup(name) !== undefined,
        { rule: "T-Var", role: "premise", formula: "x : σ ∈ Γ" },
    )
    @ensures(
        (_self: LCTypeCheck, _args: [string, unknown], _old, result: Type) =>
            isWellFormedType(result),
        { rule: "T-Var", role: "conclusion", formula: "result : σ" },
    )
    protected varRef(name: string, ctx: unknown): Type {
        return (ctx as TypeCheckCtx).gamma.lookup(name) as Type
    }

    /**
     * Override the variable production to enforce T-Var's premise in the
     * production path: `x : σ ∈ Γ`. A name not bound in Γ fails the premise —
     * the branch is rejected (`empty<Type>()`, empty parse forest — ill-typed).
     * On success the conclusion is computed directly from Γ and committed via
     * `epsilon`, the same shape as the `appProd`/`typeAppProd` overrides: the
     * contracted `varRef` action is only called on the verified path, so a
     * failed `@requires` can never leak `undefined` into the parse forest (and
     * the `@ensures` safety net still runs, because the action is reached).
     */
    // Ident  — T-Var via bind (type-checks Γ(x) ≠ undefined)
    @rule
    protected override varProd(ctx: unknown): Parser<Type> {
        return this.ident.bind((name) => {
            if (!TypeCheckCtx.is(ctx) || ctx.gamma.lookup(name) === undefined) {
                return empty<Type>()
            }
            return epsilon<Type>(this.varRef(name, ctx))
        })
    }

    protected paren(e: Type): Type {
        return e
    }

    /**
     * Γ membership for the token gate: a name bound in Γ is a term variable
     * (`patternTokenProd` falls through to `varProd`), so a PascalCase
     * variable always types by its Γ binding — the registry's pattern-type
     * entry never shadows it.
     */
    protected override nameBound(name: string, ctx: unknown): boolean {
        return TypeCheckCtx.is(ctx) && ctx.gamma.lookup(name) !== undefined
    }

    /**
     * @ensures Progress: a variant construction with value args is a value;
     * with non-value args, it can step (E-VariantArg). Either way, Progress holds.
     */
    protected variantCon(name: string, args: Type[]): Type {
        // T-Variant: Γ ⊢ tⱼ : Fₖ(T)[α:=T] ⟹ Γ ⊢ Cₖ(tⱼ) : T
        return this.construct(name, undefined, args)
    }

    /**
     * A qualified construction — `#Owner Variant(args)` — checked against the
     * carrier its term names, never the registry's by-name answer.
     *
     * The two entry points share ONE judgment: `construct` below is the single
     * implementation, with the carrier supplied (`undefined` = look it up by
     * name). `T-Variant` therefore stays one rule with one conclusion, and the
     * qualified form differs only in WHERE its `T` comes from.
     */
    protected override variantConOwner(owner: DataType, name: string, args: Type[]): Type {
        return this.construct(name, owner, args)
    }

    /**
     * T-Variant's conclusion at a carrier.
     *
     * `owner` is the carrier the term named, or `undefined` when the
     * construction was bare and the registry's variant index must answer.
     * `Any` on a failed premise is the ill-typed sentinel; the productions
     * enforce the same premises before this action runs, so a well-typed
     * program never reaches the sentinel.
     */
    @ensures(
        (
            _self: LCTypeCheck,
            _args: [string, DataType | undefined, Type[], DataType?],
            _old,
            result: Type,
        ) => isWellFormedType(result),
        { rule: "T-Variant", role: "conclusion", formula: "result : T" },
    )
    private construct(
        name: string,
        owner: DataType | undefined,
        args: Type[],
        unfoldSeed?: DataType,
    ): Type {
        const dataType = owner ?? this.registry.lookupVariant(name)
        if (!dataType) return Any // unknown variant → ill-typed (Any won't match)
        const variant = dataType.findVariant(name)
        if (!variant) return Any
        // Arity must match exactly — extra args are as ill-typed as missing ones.
        if (args.length !== variant.fields.length) return Any

        // Check each arg type is a subtype of the expected field type.
        // A Family-typed field (the μ-bound) expects the DataType itself.
        // (A Nothing arg satisfies the premise via S-Bot; it is tracked and
        // propagated after the loop so a genuine premise violation on a
        // later arg is not silently subsumed by Nothing.)
        let hasNothingArg = false
        for (let i = 0; i < variant.fields.length; i++) {
            const field = variant.fields[i]!
            const argType = args[i]
            if (argType === undefined) return Any
            if (argType.isUninhabited()) hasNothingArg = true
            // In an unfold arm a recursive position holds the NEXT SEED, so the
            // position's expected type is the seed rather than the carrier
            // (`TypeCheckCtx.unfoldSeed`). Everywhere else it is the carrier.
            const expected = field.type instanceof FamilyType &&
                    unfoldSeed !== undefined
                ? unfoldSeed
                : field.type.resolveFamily(dataType)
            if (!isSubtype(argType, expected)) return Any
        }

        // Nothing propagation: an eagerly-evaluated arg of type Nothing makes
        // the construction uninhabited (principle of explosion).
        if (hasNothingArg) return Nothing

        return dataType
    }

    /**
     * Override the variant-construction production to enforce T-Variant's
     * premises in the production path: the variant is declared in the
     * registry, the arity matches, and every field argument type is a subtype
     * of the declared field type. Any failed premise rejects the branch
     * (`empty<Type>()` — empty parse forest, ill-typed) before the contracted
     * `variantCon` action is reached, closing the `let x:Any =
     * UnknownVariant() in x` absorption hole: the permissive-`Any` sentinel
     * inside `variantCon` was sound only where `Any` is not a legal type, but
     * under an `Any` annotation the sentinel *is* the declared type and the
     * ill-typed def was accepted via S-Refl.
     */
    // Ident(args)  — T-Variant via bind (type-checks registry + field premises)
    @rule
    protected override variantProd(ctx: unknown): Parser<Type> {
        return seq(
            this.variantName,
            this.ws,
            char("("),
            this.ws,
            sepBy(this.atomProd(ctx), seq(this.ws, char(","), this.ws)),
            this.ws,
            char(")"),
        )
            .bind(([name, , , , args]) => {
                const argTypes = (args as Type[]) ?? []
                if (
                    !this.variantPremisesHold(
                        name as string,
                        argTypes,
                        this.seedModeOf(ctx),
                    )
                ) {
                    return empty<Type>()
                }
                return epsilon<Type>(this.variantCon(name as string, argTypes))
            })
    }

    /**
     * Check the T-Variant premises on already-parsed argument types. Returns
     * `true` iff the variant is declared, the arity matches, and every
     * argument is a subtype of its declared field type (recursive fields
     * against the DataType itself).
     */
    private variantPremisesHold(
        name: string,
        args: Type[],
        unfoldSeed?: DataType,
    ): boolean {
        const dataType = this.registry.lookupVariant(name)
        if (!dataType) return false // unknown variant
        return this.variantPremisesHoldOn(dataType, name, args, unfoldSeed)
    }

    /** The seed whose recursive positions this context is filling, if any. */
    private seedModeOf(ctx: unknown): DataType | undefined {
        return TypeCheckCtx.is(ctx) ? ctx.unfoldSeed : undefined
    }

    /**
     * Override the qualified production to enforce its premises before the
     * action runs, exactly as `variantProd` does for the bare form: the
     * permissive-`Any` sentinel inside the construction action is sound only
     * where `Any` is not a legal type, and under an `Any` annotation the
     * sentinel is the declared type.
     */
    // #Owner Variant(args) — T-Variant at the named carrier
    @rule
    protected override variantQualifiedProd(ctx: unknown): Parser<Type> {
        return this.variantOwnerCall(ctx).bind(([owner, name, args]) => {
            const argTypes = (args as Type[]) ?? []
            if (
                !this.variantPremisesHoldOn(owner, name, argTypes, this.seedModeOf(ctx))
            ) {
                return empty<Type>()
            }
            return epsilon<Type>(this.variantConOwner(owner, name, argTypes))
        })
    }

    /**
     * T-Variant's premises at a GIVEN carrier: the variant is declared by it,
     * the arity matches, and every argument is a subtype of its declared field
     * type (a recursive field against the carrier itself).
     */
    private variantPremisesHoldOn(
        dataType: DataType,
        name: string,
        args: Type[],
        unfoldSeed?: DataType,
    ): boolean {
        const variant = dataType.findVariant(name)
        if (!variant) return false
        // Arity must match exactly — extra args are as ill-typed as missing ones.
        if (args.length !== variant.fields.length) return false
        for (let i = 0; i < variant.fields.length; i++) {
            const field = variant.fields[i]!
            const argType = args[i]
            if (argType === undefined) return false
            // A recursive position holds the NEXT SEED inside an unfold arm, and
            // the carrier everywhere else — the one place the two rules differ.
            const expected = field.type instanceof FamilyType &&
                    unfoldSeed !== undefined
                ? unfoldSeed
                : field.type.resolveFamily(dataType)
            if (!isSubtype(argType, expected)) return false
        }
        return true
    }

    /**
     * @ensures Progress: an observation on a codata value can step (E-Obs);
     * on a non-value, it can step (E-ObsArg). Progress holds.
     */
    @ensures(
        (_self: LCTypeCheck, _args: [Type, string], _old, result: Type) => isWellFormedType(result),
        { rule: "T-Obs", role: "conclusion", formula: "result : Gₖ(T)[α:=T]" },
    )
    protected obs(scrutinee: Type, observerName: string): Type {
        // T-Obs: Γ ⊢ e : T ⟹ Γ ⊢ e.oₖ : Gₖ(T)[α:=T]
        // The SCRUTINEE selects the carrier: `Γ ⊢ e : T` is the rule's own
        // premise, so the type of `e` is the `T` the conclusion substitutes
        // into. Premises are enforced in the `obsProd` override below; this
        // action is only reached on the verified path, so it computes the
        // conclusion for the same carrier the premise was checked against.
        const codataType = this.selectObserverCarrier(scrutinee, observerName)
        if (!codataType) return Any // no carrier the scrutinee inhabits → ill-typed
        // Present by construction: the carrier answered because its own
        // lineage declares the name (`selectObserverCarrier`), and
        // `findObserver` searches the same lineage.
        const observer = codataType.findObserver(observerName)!

        // Nothing propagation: observing an uninhabited scrutinee yields an
        // uninhabited result (principle of explosion). Checked after the
        // premises so a genuine type error is never masked.
        if (scrutinee.isUninhabited()) return Nothing

        // Result: Gₖ(T)[α := T]. A continuation observer is the recursive
        // position, so its `Gₖ(T)` is `T` — the SCRUTINEE's type, not the type
        // that declared the observer. An inherited `next : Self` on a child
        // therefore answers the child (`lc.md` §5.3).
        if (observer.isContinuation) {
            return scrutinee
        }
        return observer.type
    }

    // e.o  — T-Obs via bind (type-checks observer + scrutinee premises per observation)
    @rule
    protected override obsProd(ctx: unknown): Parser<Type> {
        return this.appProd(ctx)
            .bind((scrutineeType) =>
                seq(this.ws, char("."), this.ws, this.ident)
                    .map(([, , , obsName]) => obsName)
                    .many()
                    .bind((obsNames) => {
                        // Each observation in the chain e.o₁.o₂ is checked
                        // individually: the scrutinee of the next observation
                        // is the previous observation's result type.
                        let current: Type = scrutineeType
                        for (const obsName of obsNames) {
                            if (!this.obsPremiseHolds(current, obsName)) {
                                return empty<Type>()
                            }
                            current = this.obs(current, obsName)
                        }
                        return epsilon<Type>(current)
                    })
            )
    }

    /**
     * Check the T-Obs premises for one observation: a carrier the scrutinee's
     * type inhabits declares the observer.
     */
    private obsPremiseHolds(scrutinee: Type, observerName: string): boolean {
        return this.selectObserverCarrier(scrutinee, observerName) !== undefined
    }

    /**
     * The carrier an observation denotes: the codata type `T-Obs` reads
     * `observerName` out of, given that the scrutinee has type `scrutinee`.
     *
     * `T = ν α. Πⱼ oⱼ(Gⱼ(α))` binds `T` to the scrutinee's own type, so that
     * type is asked first — a narrowed child's observer is its own, not its
     * parent's — and a type declaring no observer of that name falls back to a
     * carrier the SCRUTINEE inhabits (`lookupObserverOf`).
     *
     * Both T-Obs sites go through here, so the premise and the conclusion can
     * never disagree about which carrier an observation is written against.
     */
    private selectObserverCarrier(
        scrutinee: Type,
        observerName: string,
    ): CodataType | undefined {
        return this.registry.lookupObserverOf(
            scrutinee,
            observerName,
            (carrier) => isSubtype(scrutinee, carrier),
        )
    }

    /**
     * @ensures Progress: a fold on a variant value can step (E-Fold); on a
     * token scrutinee the pattern arm fires (single step). Progress holds.
     * @ensures Preservation: the result type σ is the join of the arms' body
     * types (pattern arms are σ-constant — they enter every join round).
     */
    @requires(
        (
            _self: LCTypeCheck,
            _dataType: DataType,
            _scrutinee: Type,
            _handlers: unknown[],
            _resultType: Type,
        ) => // The merged fold's scrutinee premise, per arm: a variant arm
        // requires `scrutinee : T` (the variant value's carrier); a
        // pattern arm requires `scrutinee : match(pₖ)` (the token's
        // carrier). The kind dispatch the merged rule applies per arm.
        true,
        {
            rule: "T-Fold",
            role: "premise",
            formula: "scrutinee : T (variant arm) ∨ scrutinee : match(pₖ) (pattern arm)",
        },
    )
    @ensures(
        (_self: LCTypeCheck, _args: [DataType, Type, unknown[], Type], _old, result: Type) =>
            isWellFormedType(result),
        { rule: "T-Fold", role: "conclusion", formula: "result : σ (the joined arm types)" },
    )
    protected fold(
        dataType: DataType,
        scrutinee: Type,
        handlers: (
            | { kind: "variant"; variantName: string; bindings: string[]; body: Type }
            | { kind: "pattern"; patternSource: string; body: Type }
        )[],
        _resultType: Type,
    ): Type {
        // The MERGED fold's premises, kind-dispatched per arm:
        //
        // T-Fold (variant arms): Γ ⊢ e : T ∧ Γ ⊢ tᵢ : Fᵢ(σ)[α:=σ]→σ ⟹ σ
        // The pattern arms' premises (kind-dispatched): scrutinee : T; every declared
        // pattern has a handler (CANONICAL source key); ONE COMMON σ per
        // pattern-arm group — the strict typeEquals, NOT a join (a divergent
        // pattern arm rejects the fold; never a laundered `Any`).
        //
        // The scrutinee premise applies ONCE: a TokenVal scrutinee can only
        // fire a pattern arm (E-Fold's token route), a VariantVal scrutinee can only
        // fire a variant arm (E-Fold's variant route) — the value-kind disjointness makes the
        // per-kind premise sets independent, and BOTH sets hold when both
        // arm kinds are present.
        if (!isSubtype(scrutinee, dataType)) return Any // ill-typed

        // The variant arms' premise: exhaustiveness — every variant has a
        // handler (when ANY variant arm exists, all variants must be covered —
        // the structural-exhaustion contract is all-or-nothing).
        const variantArms = handlers.filter((h) => h.kind === "variant")
        const patternArms = handlers.filter((h) => h.kind === "pattern")
        const allVariants = dataType.allVariants()
        if (variantArms.length > 0) {
            for (const variant of allVariants) {
                const handler = variantArms.find((h) =>
                    h.kind === "variant" && h.variantName === variant.name
                )
                if (!handler) return Any // missing handler → ill-typed
            }
        }

        // The pattern arms' premise: exhaustiveness over the DECLARED
        // patterns (CANONICAL source key — the same normalization the
        // registry's reverse index and the evaluator's dispatch read).
        //
        // The TOKEN-SPECIFIC scrutinee premise (Progress at the value-kind
        // dispatch): a pattern arm fires ONLY on a TokenVal scrutinee, so a
        // fold whose handler list has pattern arms must be able to step for
        // EVERY value its scrutinee's type admits. A variant value fires a
        // variant arm (E-Fold's variant route) — so when the carrier has
        // variants, the variant arm set must cover every variant; a carrier
        // with NO variants has only token values (its sole introduction is
        // the match form), so pattern arms alone are sufficient. Without
        // this, a well-typed program (a variant value of a mixed carrier,
        // pattern arms only) would fail only at evaluation — the checker
        // would admit a fold the evaluator necessarily rejects.
        //
        // Concretely: `fold [Color] Red() { match("…") → … }` on a MIXED
        // carrier is REJECTED here — `Red()` may be a variant value, and no
        // variant arm can fire on it. The member set is LINEAGE-WIDE
        // (allVariants — a comb child inherits its parent's variants; its
        // local slot alone would wrongly call it patterns-only).
        if (patternArms.length > 0 && allVariants.length > 0 && variantArms.length === 0) {
            return Any // a variant value cannot fire any arm
        }
        if (patternArms.length > 0) {
            const declared = dataType.allPatterns().map((p) => patternToString(p))
            const handlerSources = new Set(
                patternArms.flatMap((h) => h.kind === "pattern" ? [h.patternSource] : []),
            )
            for (const source of declared) {
                if (!handlerSources.has(source)) return Any // missing handler
            }
            // The pattern-arm group's ONE COMMON σ (typeEquals — divergent
            // bodies reject; the preservation argument reads that σ).
            const first = patternArms[0]!
            if (first.kind !== "pattern") return Any
            const patternSigma = first.body
            for (const h of patternArms) {
                if (h.kind !== "pattern" || !typeEquals(h.body, patternSigma)) {
                    return Any
                }
            }
            // The pattern group's common σ joins the variant fixpoint's σ —
            // but the join only makes sense when BOTH routes are live; a
            // scrutinee of one kind fires only its own arms. The conservative
            // join keeps the result sound for either scrutinee shape.
            const variantSigma = variantArms.length > 0
                ? variantArms.reduce<Type>(
                    (s, h) => h.kind === "variant" ? join(s, h.body) : s,
                    first.body,
                )
                : patternSigma
            if (scrutinee.isUninhabited()) return Nothing
            return variantSigma
        }

        // Variant arms only (or none — the empty handler list on a
        // pattern-less carrier is ill-typed: nothing to eliminate).
        if (handlers.length === 0) return Any

        // Nothing propagation: an eagerly-evaluated scrutinee of type Nothing
        // makes the fold uninhabited (principle of explosion). Checked after
        // the premises so a genuine type error is never masked.
        if (scrutinee.isUninhabited()) return Nothing

        let sigma = handlers[0]!.body
        for (let i = 1; i < handlers.length; i++) {
            sigma = join(sigma, handlers[i]!.body)
        }

        return sigma
    }

    // ── Fold with parseToFixpoint for circular attribute flow ─────────────────
    //
    // Override foldProd to capture handler body spans and use parseToFixpoint
    // to iteratively refine σ (the fold result type): recursive fields are
    // bound to the current σ estimate, and σ is refined until convergence.

    // fold [T] e {Cᵢ(xⱼ) → tᵢ}  — T-Fold with parseToFixpoint
    @rule
    protected override foldProd(ctx: unknown): Parser<Type> {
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
            // Premise: the annotation must be a DataType. A wrong-kind
            // annotation (e.g. `fold [Stream] ...`) rejects the branch
            // (`empty<Type>()`) like any other failed premise — an `assert`
            // here would throw out of the parse instead of rejecting it.
            if (!(ty instanceof DataType)) {
                return empty<Type>()
            }
            const dataType = ty
            return this.exprProd(ctx)
                .bind((scrutineeType) =>
                    seq(this.ws, char("{"), this.ws)
                        .bind(() =>
                            this.spanFoldHandlers(dataType, ctx as TypeCheckCtx)
                                .bind((spanHandlers) =>
                                    seq(this.ws, char("}"))
                                        .map(() =>
                                            this.evalFoldFixpoint(
                                                dataType,
                                                scrutineeType,
                                                spanHandlers,
                                            )
                                        )
                                        // T-Fold premises are checked inside
                                        // evalFoldFixpoint; a failure is
                                        // `undefined` — reject the branch.
                                        .bind((result) =>
                                            result === undefined
                                                ? empty<Type>()
                                                : epsilon<Type>(result)
                                        )
                                )
                        )
                )
        })
    }

    /** Parse fold handlers, capturing body spans for fixpoint iteration. */
    // Cᵢ(xⱼ) → tᵢ  |  match("pᵢ") → tᵢ  — fold handlers (span-captured for fixpoint)
    @rule
    protected spanFoldHandlers(
        dataType: DataType,
        ctx: TypeCheckCtx,
    ): Parser<SpanFoldRecord[]> {
        return sepBy(
            this.spanFoldHandler(dataType, ctx),
            seq(this.ws, char(","), this.ws),
        )
    }

    // Cᵢ(xⱼ) → tᵢ  |  match("pᵢ") → tᵢ  — single fold handler (the alternation)
    //
    // The variant head's body parses under the FIELD bindings (the fixpoint
    // rebinds Family fields to σ); the pattern head's body parses under
    // `match : Token` (lc.md §5.2b) — its TYPE is σ-constant, computed once
    // here and carried in the record for the fixpoint's join.
    @rule
    protected spanFoldHandler(
        dataType: DataType,
        ctx: TypeCheckCtx,
    ): Parser<SpanFoldRecord> {
        return or(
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
            ).bind(([vName, , , , bindings]): Parser<SpanFoldRecord> => {
                const variant = dataType.findVariant(vName)
                if (!variant) {
                    return empty<SpanFoldRecord>()
                }
                const bindingList = (bindings as string[] | undefined) ?? []
                // Build the handler context for the CAPTURE parse: a
                // non-recursive field binds at its declared type, and a
                // Family field binds at ⊥.
                //
                // The capture parse exists only to locate the body's span; its
                // resulting type is discarded, and `evalFoldFixpoint` re-parses
                // the body under the real σ. A scan that binds the field to the
                // CARRIER decides the fold's shape: it requires every use of a
                // recursive field to already be the carrier (`Succ(rest)` is
                // rejected because `Succ` expects a number and the scan handed
                // it a List), which is the fixpoint's question, not the scan's.
                //
                // ⊥ is what makes the scan non-deciding: `S-Bot` puts ⊥ below
                // every type, so any premise the converged σₙ could satisfy is
                // satisfiable during the scan. `Any` fails the reverse
                // direction — `Succ(Any)` is not a `Nat` — so it would reject
                // the very arms whose recursive field σₙ later types.
                let handlerCtx = ctx
                for (let i = 0; i < bindingList.length; i++) {
                    const field = variant.fields[i]
                    if (field) {
                        handlerCtx = new TypeCheckCtx(
                            handlerCtx.gamma.extend(
                                bindingList[i]!,
                                field.type instanceof FamilyType ? Nothing : field.type,
                            ),
                            handlerCtx.delta,
                        )
                    }
                }
                // Parse the body to capture the span. The type is discarded:
                // it was computed under the placeholder binding above, not
                // under the fixpoint's σ.
                return this.exprProd(handlerCtx)
                    .map((_body, span) => ({
                        kind: "variant" as const,
                        variantName: vName,
                        bindings: bindingList,
                        bodySpan: {
                            ...this.absoluteSpan(span),
                        },
                        ctx: handlerCtx,
                    }))
            }),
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
            ).bind(([, , , patternSource]): Parser<SpanFoldRecord> => {
                const resolved = this.patternTypeName(patternSource as string)
                // The handler-head premise reads the LINEAGE (the same rule
                // the variant fold's `findVariant` applies): a comb child's
                // fold handles a pattern its parent declared.
                if (
                    resolved === undefined ||
                    !this.registry.declaresPattern(dataType, resolved.source)
                ) {
                    return empty<SpanFoldRecord>()
                }
                // The body's context: `match : Token` (the fixed binding,
                // lc.md §5.2b's `tᵢ : Token → σ`).
                const handlerCtx = this.extendCtx(ctx, "match", Token) as TypeCheckCtx
                return this.exprProd(handlerCtx)
                    .map((bodyType, span) => ({
                        kind: "pattern" as const,
                        patternSource: resolved.source,
                        bodySpan: {
                            ...this.absoluteSpan(span),
                        },
                        bodyType,
                    }))
            }),
        )
    }

    /**
     * Use parseToFixpoint to iteratively refine σ:
     * 1. Start with σ₀ = DataType (recursive fields' declared type)
     * 2. Re-parse each handler body under σₙ (recursive fields bound to σₙ)
     * 3. Compute σₙ₊₁ = join of all body types
     * 4. Repeat until σₙ₊₁ = σₙ
     *
     * State is passed as parameters (not instance fields) to support nested folds.
     */
    private evalFoldFixpoint(
        dataType: DataType,
        scrutineeType: Type,
        spanHandlers: SpanFoldRecord[],
    ): Type | undefined {
        // Premise 1: scrutinee : T
        if (!isSubtype(scrutineeType, dataType)) return undefined

        // Premise 2 (kind-dispatched exhaustiveness): a VARIANT arm set
        // must be all-or-nothing (every variant has a handler when any does);
        // a PATTERN arm set must cover every declared pattern (CANONICAL
        // source key — the same normalization the registry's reverse index
        // and the evaluator's dispatch read; a raw-spelling key would make
        // exhaustiveness depend on which spelling was registered). The
        // declared set reads the PARENT CHAIN (allPatterns — a comb child
        // whose parent declared a pattern owes it a handler too).
        const variantArms = spanHandlers.filter((h) => h.kind === "variant")
        const patternArms = spanHandlers.filter((h) => h.kind === "pattern")
        const allVariants = dataType.allVariants()
        if (variantArms.length > 0) {
            for (const variant of allVariants) {
                const handler = variantArms.find(
                    (h) => h.kind === "variant" && h.variantName === variant.name,
                )
                if (!handler) return undefined
            }
        }
        if (patternArms.length > 0) {
            // The TOKEN-SPECIFIC scrutinee premise (Progress at the
            // value-kind dispatch — the same rule the fold action applies):
            // pattern arms fire ONLY on tokens, so when the carrier has
            // variants the variant arm set must be present to fire on a
            // variant value. A patterns-only carrier's every value is a
            // token, so pattern arms alone suffice there. The member set is
            // LINEAGE-WIDE (allVariants — an inherited variant is a member).
            if (allVariants.length > 0 && variantArms.length === 0) {
                return undefined
            }
            const declared = dataType.allPatterns().map((p) => patternToString(p))
            const handlerSources = new Set(
                patternArms.flatMap((h) => h.kind === "pattern" ? [h.patternSource] : []),
            )
            for (const source of declared) {
                if (!handlerSources.has(source)) return undefined
            }
        }

        if (spanHandlers.length === 0) return undefined

        // Nothing propagation: an eagerly-evaluated scrutinee of type Nothing
        // makes the fold uninhabited (principle of explosion). Checked after
        // the premises so a genuine type error is never masked.
        if (scrutineeType.isUninhabited()) return Nothing

        // The PATTERN arms are σ-CONSTANT: their bodies never mention σ
        // (parsed under `match : Token`), so their types enter the join every
        // round unchanged. The pattern-arm group premise: all pattern arms share ONE
        // common σ (the strict typeEquals — a divergent arm rejects; never a
        // laundered join). The group's common σ seeds the join; the variant
        // arms' fixpoint refines around it.
        let patternSigma: Type | undefined
        for (const h of patternArms) {
            if (h.kind !== "pattern") continue
            if (patternSigma === undefined) {
                patternSigma = h.bodyType
            } else if (!typeEquals(h.bodyType, patternSigma)) {
                return undefined // divergent pattern arm — rejects the fold
            }
        }
        // Use parseToFixpoint to refine σ (variant arms only; the pattern
        // arms' constant types enter the join every round at no cost).
        //
        // The seed is NOT the carrier. parseToFixpoint's seed is a join
        // operand, not merely the initial estimate: round one joins the seed
        // with the arm bodies' types, so seeding at the carrier makes the
        // carrier an UPPER BOUND on the fold's result. `join(Nat, Bool)` is
        // `Any` (neither is a subtype of the other), and `Any` absorbs every
        // later round, so every fold whose result is not its carrier typed as
        // `Any` — which made every predicate fold (`isEmpty <out: Bool>`,
        // `size <out: Int>`) a definition that does not type-check its own
        // signature.
        //
        // `Nothing` is the identity of `join` (`join(Nothing, t) = t`), so
        // seeding there leaves the arm bodies' common type as the result
        // while still giving round one a value to bind recursive fields to —
        // the seed's only other job (a `Family` field is rebound to σ so the
        // arm body can be re-parsed). The carrier remains reachable: it is
        // what a recursive field's own arm sees when the fold's result IS the
        // carrier, which is now a consequence of the join rather than a
        // premise planted in the seed.
        //
        // A handler body that fails to re-parse under the refined σ is a
        // genuine ill-typedness: the recursion was valid under the previous
        // estimate but not under the refined one. A failed body poisons the
        // iteration (the failure flag below), and the fold is rejected after
        // the fixpoint converges — a failure must never be laundered into an
        // `Any` body type that silently satisfies the join.
        let reparseFailed = false
        const sigma = this.parseToFixpoint(
            // σ₀: the join's identity, so the first round's join yields the
            // arm bodies' own types. A patterns-only carrier is the one case
            // whose seed is also its RESULT — with no variant arms the
            // fixpoint's contribution is empty, so the pattern group's σ (a
            // strict `typeEquals` premise above) is what the fold types as.
            // Keep that special case: seeding it with `Nothing` would be
            // re-read as the result.
            variantArms.length === 0 && patternSigma !== undefined ? patternSigma : Nothing,
            (currentSigma: Type) => {
                // Re-parse each VARIANT arm's body under currentSigma
                // (recursive fields rebound to currentSigma); each PATTERN
                // arm's σ-constant body type enters the join unchanged.
                const bodyTypes: Type[] = []
                for (const handler of spanHandlers) {
                    if (handler.kind === "pattern") {
                        bodyTypes.push(handler.bodyType)
                        continue
                    }
                    // Rebuild context with recursive fields bound to currentSigma
                    const variant = dataType.findVariant(handler.variantName)
                    if (!variant) {
                        bodyTypes.push(Any)
                        continue
                    }
                    let handlerCtx = handler.ctx
                    for (let i = 0; i < handler.bindings.length; i++) {
                        const field = variant.fields[i]
                        if (field && field.type instanceof FamilyType) {
                            // Rebind Family fields to currentSigma
                            handlerCtx = new TypeCheckCtx(
                                handlerCtx.gamma.extend(handler.bindings[i]!, currentSigma),
                                handlerCtx.delta,
                            )
                        }
                    }
                    // Re-parse the handler body under the refined context.
                    // The body span is ABSOLUTE, so the re-parse's own spans
                    // are rebased by the offset it runs under: a fold nested in
                    // this body would otherwise slice the outer source at its
                    // own relative offsets and re-parse the wrong text.
                    const results: Type[] = this.withSource(
                        this.sourceText,
                        handler.bodySpan.start,
                        () => [
                            ...this._forward(
                                this.sourceText,
                                handler.bodySpan,
                                this.exprProd(handlerCtx),
                            ),
                        ],
                    )
                    if (results.length === 0) {
                        reparseFailed = true
                        // Keep the join well-defined for the remaining
                        // iterations (Any is absorbent, so the sequence
                        // still converges monotonically); the flag discards
                        // the converged σ below.
                        bodyTypes.push(Any)
                    } else {
                        bodyTypes.push(results[0]!)
                    }
                }
                return bodyTypes
            },
            (a: Type, b: Type) => join(a, b), // lattice join
            (a: Type, b: Type) => a.equals(b), // fixpoint detection
        )
        if (reparseFailed) return undefined

        return sigma
    }

    /**
     * @ensures Progress: an unfold is always a value (codata value).
     * @ensures Preservation: the result type is the codata type T.
     */
    @ensures(
        (_self: LCTypeCheck, _args: [CodataType, Type, unknown[], Type], _old, result: Type) =>
            isWellFormedType(result),
        { rule: "T-Unfold", role: "conclusion", formula: "result : T" },
    )
    protected unfold(
        codataType: CodataType,
        seed: Type,
        generators: { observerName: string; body: Type }[],
        _seedType: Type,
    ): Type {
        // T-Unfold: Γ ⊢ s : Σ ∧ Γ ⊢ gⱼ : Σ→Gⱼ(Σ)[α:=Σ] ⟹ Γ ⊢ unfold [T] s {...} : T
        //
        // Premise 1: seed type is already computed (passed as seed).
        //   The seed type Σ is whatever the seed expression typed as.
        //   We don't enforce a specific seed type here — the generators
        //   are checked in the extended context with self: Σ.
        //
        // Premise 2 (generator exhaustiveness) is enforced in the
        // `unfoldProd` override below — this action is only reached on the
        // verified path, so it computes the conclusion directly.
        const allObservers = codataType.allObservers()
        for (const observer of allObservers) {
            const generator = generators.find((g) => g.observerName === observer.name)
            if (!generator) return Any // missing generator → ill-typed
        }

        // Nothing propagation: an eagerly-evaluated seed of type Nothing makes
        // the unfold uninhabited (principle of explosion). Checked after the
        // premises so a genuine type error is never masked.
        if (seed.isUninhabited()) return Nothing

        // The result type is T (the codata type from the annotation).
        return codataType
    }

    // unfold [T] s { o → t, ... }  — T-Unfold via bind (type-checks exhaustiveness
    // and each generator body against its observer's result type)
    @rule
    protected override unfoldProd(ctx: unknown): Parser<Type> {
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
            // Premise: the annotation selects the rule. A `ν` carrier is
            // T-Unfold (arms keyed by observer); a `μ` carrier is
            // T-Unfold-Data (arms keyed by the SEED's variants). Anything else
            // rejects the branch (`empty<Type>()`) like any other failed
            // premise — an `assert` here would throw out of the parse instead
            // of rejecting it.
            if (ty instanceof DataType) {
                return this.typedDataUnfold(ty, ctx)
            }
            if (!(ty instanceof CodataType)) {
                return empty<Type>()
            }
            const codataType = ty
            return this.exprProd(ctx)
                .bind((seed) =>
                    seq(this.ws, char("{"), this.ws)
                        .bind(() =>
                            // The generator contexts are the base-shaped
                            // ones; the premise (body <: Gⱼ) is checked below
                            // via generatorBodiesHold.
                            this.typedUnfoldGenerators(codataType, ctx)
                                .bind((generators) => {
                                    if (!this.generatorsAreExhaustive(codataType, generators)) {
                                        return empty<Type>()
                                    }
                                    if (!this.generatorBodiesHold(codataType, generators)) {
                                        return empty<Type>()
                                    }
                                    return seq(this.ws, char("}"))
                                        .map(() => this.unfold(codataType, seed, generators, Any))
                                })
                        )
                )
        })
    }

    /**
     * T-Unfold-Data: `unfold [T] s {cᵢ(x⃗) → bᵢ}` where T is a μ-type.
     *
     * The arms are keyed by the **seed type's** variants, which is the whole
     * difference from T-Unfold and the reason this is a separate rule: a seed of
     * type Σ always *is* one of Σ's variants, so one arm per variant is defined
     * on every seed and the premise is a finite case analysis rather than a
     * question about an expression's value (`lc.md` §5.4).
     *
     * **The seed's type is only known after the seed is typed**, which is why
     * this cannot live in the abstract grammar: the arm heads name Σ's
     * constructs, and Σ is a result of parsing the seed. So the rule parses the
     * seed, reads its type, and then resolves the heads against it.
     *
     * The seed type must be a `DataType`: a carrier with no variants has no
     * case split to key on, so the construct could not be shown total. That is
     * the premise the surface also enforces, and it is stated here as the reason
     * the branch rejects rather than as an incidental guard.
     */
    /**
     * T-Unfold-Data's conclusion: the carrier is the annotation.
     *
     * The rule's premises are enforced by the production override (the seed must
     * be a data type and every variant of it must have an arm), so this action
     * only states the conclusion — the pattern T-Unfold and T-App already use,
     * where the override owns the premise and the action owns the metadata.
     *
     * @ensures Progress: the unfold reduces one step per layer (`E-Unfold-Data`).
     * @ensures Preservation: the result type is the carrier T.
     */
    @requires(
        (_self: LCTypeCheck, dataType: DataType) => dataType !== undefined,
        {
            rule: "T-Unfold-Data",
            role: "premise",
            formula: "seed : Σ (a data type)  ∧  every variant of Σ has an arm",
        },
    )
    @ensures(
        (_self: LCTypeCheck, _args: [DataType], _old, result: Type) => isWellFormedType(result),
        { rule: "T-Unfold-Data", role: "conclusion", formula: "result : T" },
    )
    protected unfoldData(dataType: DataType): Type {
        return dataType
    }

    @rule({ rule: "T-Unfold-Data", production: "unfoldProd" })
    private typedDataUnfold(dataType: DataType, ctx: unknown): Parser<Type> {
        return this.exprProd(ctx).bind((seed) => {
            const seedType = this.typeOfSeed(seed)
            if (!(seedType instanceof DataType)) {
                return empty<Type>()
            }
            return seq(this.ws, char("{"), this.ws)
                .bind(() =>
                    this.seedKeyedHandlers(seedType, ctx).bind((handlers) => {
                        if (!this.seedArmsAreExhaustive(seedType, handlers)) {
                            return empty<Type>()
                        }
                        return seq(this.ws, char("}")).map(() => {
                            // An uninhabited seed makes the unfold uninhabited,
                            // the same propagation T-Unfold applies.
                            if (seed.isUninhabited()) return Nothing
                            return this.unfoldData(dataType)
                        })
                    })
                )
        })
    }

    /**
     * The type the seed expression denotes, read back from the parser that
     * produced it.
     *
     * `exprProd` under this pass yields a `Type` rather than a term — the checker
     * is a parser whose semantic values are types — so the seed's type IS what
     * parsing it returned. Kept behind a method so the one place that assumption
     * lives is nameable, and so a later change to the pass's value type has one
     * site to update.
     */
    private typeOfSeed(seed: Type): Type {
        return seed
    }

    // c(x⃗) → b  — a seed-variant arm (the head names the SEED's variant)
    @rule
    protected seedKeyedHandlers(
        seedType: DataType,
        ctx: unknown,
    ): Parser<{ variantName: string; bindings: string[]; body: Type }[]> {
        return sepBy(
            this.seedKeyedArm(seedType, ctx),
            seq(this.ws, char(","), this.ws),
        )
    }

    @rule
    protected seedKeyedArm(
        seedType: DataType,
        ctx: unknown,
    ): Parser<{ variantName: string; bindings: string[]; body: Type }> {
        return seq(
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
            { variantName: string; bindings: string[]; body: Type }
        > => {
            const variant = seedType.findVariant(vName)
            if (!variant) {
                return empty<{ variantName: string; bindings: string[]; body: Type }>()
            }
            // The head binds one name per seed field, in declaration order —
            // `lc.md` §5.4's premise is a generator over the variant's fields.
            // A count mismatch is a rejected branch (the surface reports it as
            // `arity-mismatch`).
            if ((bindings as string[]).length !== variant.fields.length) {
                return empty<{ variantName: string; bindings: string[]; body: Type }>()
            }
            // The body's scope is those bindings, plus `in` for the whole seed —
            // the same scope the surface gives an arm.
            // **The arm body's scope is the variant's fields, and nothing more.**
            // A body that wants the WHOLE seed names it on the head as `@in`
            // (`surface-grammar.md` §4.1 — an arm declares there which machine
            // values its body may read), and the surface elaborates that name
            // rather than the core inventing a binding: `in` is in
            // `LC_RESERVED_WORDS`, so no core variable can be spelled that way,
            // and the seed is already an expression in the term. Binding it here
            // would give the rule a name the surface does not own.
            let extended = ctx
            for (let i = 0; i < variant.fields.length; i++) {
                // A recursive field's declared type is `Family`, the μ-bound
                // occurrence, so it must RESOLVE against the seed type before it
                // is a type anything can be bound at — binding the marker would
                // make every use read `Family`, which no value inhabits.
                extended = this.extendCtx(
                    extended,
                    (bindings as string[])[i]!,
                    variant.fields[i]!.type.resolveFamily(seedType),
                )
            }
            // While the body is read, a recursive position holds a SEED
            // (`TypeCheckCtx.unfoldSeed`), which is what makes `Cons(pred, pred)`
            // type: `head` is a `Nat` value and `rest` is the next seed, and the
            // two are the same expression playing two roles.
            const bodyCtx = TypeCheckCtx.is(extended)
                ? new TypeCheckCtx(extended.gamma, extended.delta, seedType)
                : extended
            return this.exprProd(bodyCtx)
                .map((body) => ({
                    variantName: vName as string,
                    bindings: bindings as string[],
                    body,
                }))
        })
    }

    /**
     * T-Unfold-Data's exhaustiveness premise: every variant of the seed type has
     * an arm.
     *
     * This is the property the rule exists for. A missing arm is a seed shape
     * with no result, which is a finite, detectable omission — unlike a `Bool`
     * guard, whose totality no checker can settle.
     */
    private seedArmsAreExhaustive(
        seedType: DataType,
        handlers: { variantName: string }[],
    ): boolean {
        return seedType.allVariants().every((variant) =>
            handlers.some((h) => h.variantName === variant.name)
        )
    }

    /**
     * Check T-Unfold's exhaustiveness premise: every observer of the codata
     * type must have a generator.
     */
    private generatorsAreExhaustive(
        codataType: CodataType,
        generators: { observerName: string; body: Type }[],
    ): boolean {
        return codataType.allObservers().every((observer) =>
            generators.some((g) => g.observerName === observer.name)
        )
    }

    /**
     * Check T-Unfold's generator premise on already-parsed bodies:
     * `Γ, self:T ⊢ gⱼ : Gⱼ(Σ)[α:=Σ]` — each generator body type must be a
     * subtype of its observer's result type. For a continuation observer the
     * result type is the codata type itself (the generator produces the next
     * codata value); for a plain observer it is the observer's declared type.
     */
    private generatorBodiesHold(
        codataType: CodataType,
        generators: { observerName: string; body: Type }[],
    ): boolean {
        return codataType.allObservers().every((observer) => {
            const generator = generators.find((g) => g.observerName === observer.name)
            if (!generator) return false // exhaustiveness handles this too
            return isSubtype(generator.body, observer.type)
        })
    }

    /**
     * Checker-local generator productions — mirror the base `unfoldGenerators`
     * pair (same signatures, so `unfoldProd` can call them from inside its
     * bind). They exist so the generator premise is enforceable: the result
     * premise (`body <: Gⱼ`) is enforced in `unfoldProd` via
     * `generatorBodiesHold`.
     *
     * `self` binds to the codata type being constructed — the corecursive
     * reading: a generator body's `self` refers to the codata value being
     * produced, so `tail -> self` (the canonical producer) types as the
     * codata type and satisfies the continuation-observer premise, while a
     * body producing a wrong-typed value (`tail -> Zero()`) fails the premise.
     */
    // o → t, ...  — T-Unfold generators (premise-checked in unfoldProd)
    @rule
    protected typedUnfoldGenerators(
        codataType: CodataType,
        ctx: unknown,
    ): Parser<{ observerName: string; body: Type }[]> {
        return sepBy(
            this.typedUnfoldGenerator(codataType, ctx),
            seq(this.ws, char(","), this.ws),
        )
    }

    // o → t  — single T-Unfold generator (self: the codata type under construction)
    @rule
    protected typedUnfoldGenerator(
        codataType: CodataType,
        ctx: unknown,
    ): Parser<{ observerName: string; body: Type }> {
        return seq(
            this.ident,
            this.ws,
            this.arrow,
            this.ws,
        ).bind(([obsName]) => {
            const observer = codataType.findObserver(obsName)
            if (!observer) {
                return empty<{ observerName: string; body: Type }>()
            }
            // self:T — the codata value this unfold constructs (corecursion).
            const extendedCtx = this.extendCtx(ctx, "self", codataType)
            return this.exprProd(extendedCtx)
                .map((body) => ({ observerName: obsName, body }))
        })
    }

    // ── T-TAbs: Δ, α <: σ ⊢ t : τ ⟹ Δ ⊢ Λα<:σ.t : ∀α<:σ.τ ────────────────────

    /**
     * Type abstraction. The body type τ is computed under the (unchanged) Γ.
     * The result is ∀α<:σ.τ, represented as FunType(bound, body) for now.
     */
    @ensures(
        (_self: LCTypeCheck, _args: [string, Type, Type], _old, result: Type) =>
            isWellFormedType(result),
        { rule: "T-TAbs", role: "conclusion", formula: "result : ∀α<:σ.τ" },
    )
    protected typeAbs(tyVar: string, bound: Type, body: Type): Type {
        // ∀α<:σ.τ — a bounded polymorphic type.
        return new PolymorphicType(tyVar, bound, body)
    }

    // ── T-Cofold: Γ ⊢ e : T ∧ Γ ⊢ t : Πⱼ(Gⱼ(σ)[α:=σ])→σ ⟹ Γ ⊢ cofold [T] e {...} : σ ─

    /**
     * Cofold (codata elimination). The handler receives all observations
     * and produces σ. For now, we return the handler body type as σ.
     */
    @ensures(
        (_self: LCTypeCheck, _args: [CodataType, Type, unknown, Type], _old, result: Type) =>
            isWellFormedType(result),
        { rule: "T-Cofold", role: "conclusion", formula: "result : σ" },
    )
    protected cofold(
        _codataType: CodataType,
        scrutinee: Type,
        handler: { observerName: string; bindings: string[]; body: Type },
        _resultType: Type,
    ): Type {
        // Premise (scrutinee <: codata type) is enforced in the `cofoldProd`
        // override below — this action is only reached on the verified path,
        // so it computes the conclusion directly.

        // Nothing propagation: an eagerly-evaluated scrutinee of type Nothing
        // makes the cofold uninhabited (principle of explosion). Checked after
        // the premises so a genuine type error is never masked.
        if (scrutinee.isUninhabited()) return Nothing

        // The handler body type is σ.
        return handler.body
    }

    // cofold [T] e { o(x) → t }  — T-Cofold via bind (type-checks scrutinee premise)
    @rule
    protected override cofoldProd(ctx: unknown): Parser<Type> {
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
            // Premise: the annotation must be a CodataType. A wrong-kind
            // annotation (e.g. `cofold [Nat] ...`) rejects the branch
            // (`empty<Type>()`) like any other failed premise — an `assert`
            // here would throw out of the parse instead of rejecting it.
            if (!(ty instanceof CodataType)) {
                return empty<Type>()
            }
            const codataType = ty
            return this.exprProd(ctx)
                .bind((scrutinee) => {
                    if (!isSubtype(scrutinee, codataType)) {
                        return empty<Type>()
                    }
                    return seq(this.ws, char("{"), this.ws)
                        .bind(() =>
                            this.cofoldHandler(codataType, ctx)
                                .bind((handler) =>
                                    seq(this.ws, char("}"))
                                        .map(() => this.cofold(codataType, scrutinee, handler, Any))
                                )
                        )
                })
        })
    }

    // ── T-TApp: Γ ⊢ t : ∀α<:σ.τ ∧ Δ ⊢ T₂<:σ ⟹ Γ ⊢ t[T₂] : τ[α:=T₂] ───────────

    /**
     * Type application. The premises (body is a polymorphic type; argument
     * type is a subtype of the bound) are enforced in the `typeAppProd`
     * override — `@requires` is declarative metadata for the rule model,
     * not a runtime check. The result is the body type with α := T₂
     * (type substitution).
     *
     * The `@requires` premise is therefore purely declarative: this method
     * is only reached after the `typeAppProd` override has checked the
     * premises, so the cast below is safe. The decorator is kept because it
     * feeds the rule model (`Grammar.rules`, asserted in
     * `test/metadata.test.ts`).
     */
    @requires(
        (_self: LCTypeCheck, body: Type, argType: Type) =>
            body instanceof PolymorphicType && isSubtype(argType, body.bound),
        { rule: "T-TApp", role: "premise", formula: "body : ∀α<:σ.τ  ∧  T₂ <: σ" },
    )
    @ensures(
        (_self: LCTypeCheck, _args: [Type, Type], _old, result: Type) => isWellFormedType(result),
        { rule: "T-TApp", role: "conclusion", formula: "result : τ[α:=T₂]" },
    )
    protected typeApp(body: Type, argType: Type): Type {
        // Substitute T₂ for α in τ. For now, this is type erasure —
        // the body type is already computed, so we return the body
        // with the type variable substituted.
        const poly = body as PolymorphicType
        return substituteTypeVar(poly.body, poly.typeVarName, argType)
    }

    // ── T-Op: Ω(op) = σ₁→...→σₙ→τ  ∧  Γ ⊢ tᵢ : σᵢ  ⟹  Γ ⊢ op(t₁,...,tₙ) : τ ────

    /**
     * The signature/definition well-formedness checker for `OpRegistry.declare`
     * (lc.md §2.5, well-formedness): an operation's definition must type as
     * `paramTypes → resultType` before it enters Ω.
     *
     * Injected by the caller because the registry cannot check this itself
     * (`ops.ts` importing this module would be a cycle through `grammar.ts`).
     * This is what makes T-Op's trust in `resultType` sound: E-Op executes the
     * raw `definition`, so an unvalidated mismatch would type-check as one
     * type and evaluate as another — a Preservation violation through Ω.
     * Every entry the grammar reads is a `CheckedOpSig`; this check is the
     * only producer of those.
     */
    readonly opWellFormedness: OpWellFormedness = {
        checkDefinition: (op: OpSig): string | undefined => {
            // No seed mode: a definition is checked as the closed term it is, and
            // an unfold's arm bodies are read with `unfoldSeed` set by
            // `typedDataUnfold`. The emitted text therefore must not depend on the
            // unqualified form — see `unfoldArmCtx` in `elaborate.ts`, which
            // avoids a qualifier so the term parses through `variantProd`
            // (unqualified) rather than `variantQualifiedProd`.
            // The definition must be a curried function over the declared
            // parameters, returning the declared result type.
            const peeled = this.peelDeclaredParameters(op)
            if (typeof peeled === "string") return peeled
            const def = peeled.residue
            // More lambdas than declared parameters leave a function-typed
            // residue. Checked before the result comparison because that
            // comparison cannot see it: a FunType is <: Any by S-Top, so an
            // over-applied definition would pass a `resultType` of `Any`
            // unnoticed.
            //
            // A function-typed residue is legitimate only when the declared
            // result type *is* that function type — `mkAdder <1>` returning
            // `Nat → Nat` is a real operation, not an over-application. The
            // two are distinguished by the declared result: if it is a
            // FunType, the extra lambdas are its shape and the residue must
            // equal it (`typeEquals`, so no subsumption slips through);
            // otherwise an extra lambda is an arity error.
            if (def instanceof FunType) {
                if (op.resultType instanceof FunType) {
                    if (!typeEquals(def, op.resultType)) {
                        return `definition returns the function type ${def}, ` +
                            `which is not the declared ${op.resultType}`
                    }
                    return undefined
                }
                return `definition takes more arguments than the declared arity ` +
                    `(${op.paramTypes.length})`
            }
            if (!isSubtype(def, op.resultType)) {
                return `definition returns ${def}, which is not <: ${op.resultType}`
            }
            return undefined
        },
    }

    /**
     * Peel one `FunType` layer per declared parameter, leaving the residue —
     * the type the definition actually returns.
     *
     * Shared with elaboration, which needs the residue as the **inferred result
     * type** of a fold declared without `out:`: the fixpoint's answer is only
     * reachable through the emitted term's type, and deriving it a second time
     * from the arms would be a parallel implementation of `T-Fold`. `Nothing`'s
     * definition and `Ω`'s acceptance are the same judgement, so a fold and its
     * installed entry cannot disagree about the result.
     *
     * Returns the reason it could not be peeled, as a string, when the
     * definition is not a function of the declared arity.
     */
    peelDeclaredParameters(op: OpSig): { readonly residue: Type } | string {
        const defType = this.typeCheckSource(op.definition)
        if (defType === undefined) {
            return `definition does not type-check: "${op.definition}"`
        }
        let def = defType
        for (const declared of op.paramTypes) {
            if (!(def instanceof FunType)) {
                return "definition is not a function of the declared arity"
            }
            // A parameter is *equal* to its declaration, not merely
            // compatible with it. One-way contravariance would admit
            // `Any -> τ` against a declared `N -> τ` and one-way
            // covariance `Nothing -> τ`; either leaves the signature and
            // the definition describing different operations, which is
            // the divergence Ω exists to prevent. Mutual subtyping is the
            // equality the lattice can express.
            if (!isSubtype(declared, def.param) || !isSubtype(def.param, declared)) {
                return `parameter type ${def.param} does not match the declared ${declared}`
            }
            def = def.result
        }
        return { residue: def }
    }

    /**
     * Type-check a standalone LC source fragment (used by
     * `opWellFormedness` to check an operation's definition). Returns the
     * type, or `undefined` when the source does not type-check.
     */
    private typeCheckSource(source: string): Type | undefined {
        const results = [...this.parseWith(source, new TypeEnv())]
        if (results.length !== 1) {
            return undefined
        }
        return results[0]
    }

    /**
     * Named operation application (lc.md §5.8 T-Op). The premises — the
     * operation is declared in Ω, the arity matches, and each argument type is
     * a subtype of the declared parameter type — are enforced in the
     * `opProd` override (the production path); `@requires` is declarative
     * metadata for the rule model, like the other premise-enforcing
     * overrides (`letProd`, `typeAppProd`).
     *
     * Nothing propagation: an eagerly-evaluated argument of type Nothing makes
     * the application uninhabited (principle of explosion). Checked after the
     * premises so a genuine type error is never masked.
     */
    @requires(
        (_self: LCTypeCheck, opName: string, args: Type[]) => {
            const op = _self.opRegistry.lookupBy(args[0], opName)
            return op !== undefined && op.paramTypes.length === args.length
        },
        {
            rule: "T-Op",
            role: "premise",
            formula: "Ω(T, op) = σ₁→...→σₙ→τ  ∧  T is t₁'s carrier  ∧  arity matches",
        },
    )
    @ensures(
        (_self: LCTypeCheck, _args: [string, Type[]], _old, result: Type) =>
            isWellFormedType(result),
        { rule: "T-Op", role: "conclusion", formula: "result : τ" },
    )
    protected opApp(opName: string, args: Type[]): Type {
        // The receiver selects the entry (`lc.md` §2.5): two owners may declare
        // one name, and `args[0]`'s carrier says which is meant.
        const opSig = this.opRegistry.lookupBy(args[0], opName)
        if (!opSig) return Any // unknown op for this receiver → ill-typed (unreachable via opProd's gate)

        // Premise: arity must match exactly.
        if (args.length !== opSig.paramTypes.length) return Any

        // Premise: each argument type must be a subtype of the declared
        // parameter type. A Nothing argument is tracked and propagated after
        // the loop so a genuine premise violation on a later arg is not
        // silently subsumed by Nothing (the variantCon pattern).
        let hasNothingArg = false
        for (let i = 0; i < args.length; i++) {
            const argType = args[i]
            if (argType === undefined) return Any
            if (argType.isUninhabited()) hasNothingArg = true
            if (!isSubtype(argType, opSig.paramTypes[i]!)) return Any
        }

        // Nothing propagation (principle of explosion).
        if (hasNothingArg) return Nothing

        return opSig.resultType
    }

    // ── Override opProd to enforce T-Op premises in the production path ───────

    /**
     * Override `opProd` to enforce the T-Op premises in the production path:
     * parse the arguments, check arity and argument types against the
     * signature, and only then commit `opApp`'s conclusion. A failed premise
     * returns `empty<Type>()` (ill-typed — empty parse forest), the same
     * rejection semantics as the `letProd` and `typeAppProd` overrides.
     *
     * The base `opApp` action remains the rule-model conclusion (its
     * `@requires`/`@ensures` contracts feed `collectRules`); the premises are
     * enforced here because `@requires` is declarative metadata, not a
     * runtime check.
     */
    // #op(t₁, ..., tₙ)  — T-Op via bind (type-checks signature premises)
    @rule
    protected override opProd(ctx: unknown): Parser<Type> {
        return this.opCall(ctx).bind(([candidates, args]) => {
            // The owner premise (`lc.md` §5.8): the entry is selected by the
            // type of `t₁`, so a name several owners declare resolves to the
            // one the receiver inhabits. No candidate matching is a failed
            // premise — the name is not an operation for this receiver.
            // `lookupBy` is the one implementation of the ownership rule.
            const selected = this.opRegistry.lookupBy(args[0], candidates[0]!.name)
            if (selected === undefined) return empty<Type>()
            return epsilon(this.checkOpPremises(selected, args))
                .bind((result) => result === undefined ? empty<Type>() : epsilon<Type>(result))
        })
    }

    /**
     * Check the T-Op premises on already-parsed argument types. Returns the
     * conclusion type, or `undefined` when a premise fails (the production
     * turns that into an empty parse forest — ill-typed).
     */
    private checkOpPremises(opSig: OpSig, args: Type[]): Type | undefined {
        // Premise: arity must match exactly.
        if (args.length !== opSig.paramTypes.length) return undefined

        let hasNothingArg = false
        for (let i = 0; i < args.length; i++) {
            const argType = args[i]
            if (argType === undefined) return undefined
            if (argType.isUninhabited()) hasNothingArg = true
            if (!isSubtype(argType, opSig.paramTypes[i]!)) return undefined
        }

        // Nothing propagation (principle of explosion) — checked after the
        // premises so a genuine type error is never masked.
        if (hasNothingArg) return Nothing

        return this.opApp(opSig.name, args)
    }

    // ── Override appProd for type checking via bind ──────────────────────────

    /**
     * Override application to type-check via bind:
     * parse fn → get fnType; parse arg → get argType;
     * if fnType is FunType and argType <: fnType.param,
     * return ε(fnType.result), else ∅ (empty — ill-typed).
     */
    // t u  — T-App via bind (type-checks domain match)
    @rule
    protected override appProd(ctx: unknown): Parser<Type> {
        return or(
            this.appProd(ctx)
                .map((fnTy) => ({ fnTy }))
                .bind(({ fnTy }) =>
                    seq(this.ws1, this.typeAppProd(ctx))
                        .map(([, argTy]) => ({ fnTy, argTy }))
                        .bind(({ fnTy, argTy }) => {
                            if (!(fnTy instanceof FunType) || !isSubtype(argTy, fnTy.param)) {
                                return empty<Type>()
                            }
                            return epsilon<Type>(fnTy.result)
                        })
                ),
            this.typeAppProd(ctx),
        )
    }

    // ── Override typeAppProd to enforce the T-TApp premises ───────────────────

    /**
     * Override type application to enforce the T-TApp premises in the
     * production path: parse atom → get bodyType; parse [τ] → get argType;
     * if bodyType is a PolymorphicType and argType <: bodyType.bound,
     * return ε(τ[α:=argType]), else ∅ (empty — ill-typed).
     *
     * The base production folds over `many()` without checking, so a failed
     * premise fell through to `typeApp`, which cast the body and read `.body`
     * off a non-polymorphic type — putting `undefined` in the parse forest.
     * The `@requires` premise is declarative metadata (for the rule model),
     * not a runtime check, so the premise is enforced here instead.
     *
     * The bind formulation is left-recursive (`typeAppProd` calls itself
     * via `this`), which the lang-forma engine resolves — the same shape as the
     * `appProd` override above. Each application in `t[τ₁][τ₂]` is checked
     * individually.
     */
    // t [τ]  — T-TApp via bind (type-checks polymorphic body + bound)
    @rule
    protected override typeAppProd(ctx: unknown): Parser<Type> {
        return or(
            this.typeAppProd(ctx)
                .map((bodyTy) => ({ bodyTy }))
                .bind(({ bodyTy }) =>
                    seq(
                        this.ws,
                        char("["),
                        this.ws,
                        this.typeProd(this.typeVarCtx(ctx)),
                        this.ws,
                        char("]"),
                    )
                        .map(([, , , argTy]) => ({ bodyTy, argTy }))
                        .bind(({ bodyTy, argTy }) => {
                            if (
                                !(bodyTy instanceof PolymorphicType) ||
                                !isSubtype(argTy, bodyTy.bound)
                            ) {
                                return empty<Type>()
                            }
                            return epsilon<Type>(this.typeApp(bodyTy, argTy))
                        })
                ),
            this.atomProd(ctx),
        )
    }

    // ── Override letProd to enforce T-Let premise 1 ───────────────────────────

    /**
     * Override `letProd` to enforce T-Let premise 1 (def type <: declared
     * type) in the production path. The base production parses the def, then
     * the body under the extended context, and calls `let_`. But `@requires`
     * is declarative metadata only (not a runtime check), so the premise
     * must be enforced here.
     *
     * After parsing the def and getting its type σ, we check `isSubtype(σ, τ)`
     * where τ is the declared type. If the check fails, we return
     * `empty<Type>()` (ill-typed — empty parse forest). If it passes, the
     * body is parsed under Γ + x:τ (the declared type, widened via
     * subsumption), and `let_` returns the body type.
     *
     * This is the subsumption site for let-bindings: `let x:τ = (e : σ)`
     * where `σ <: τ` is accepted. Subsumption is implicit — no standalone
     * T-Sub production; each consumer site checks `isSubtype` in its own
     * premise.
     */
    // let x:τ = t in u  — T-Let via bind (type-checks def <: declared)
    @rule
    protected override letProd(ctx: unknown): Parser<Type> {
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
                .bind(({ name, ty, def }) => {
                    // T-Let premise 1: def type σ must be <: declared type τ
                    if (!isSubtype(def, ty)) return empty<Type>()
                    return seq(this.ws1, this.kw("in"), this.ws1)
                        .bind(() =>
                            this.exprProd(this.extendCtx(ctx, name, ty))
                                .map((body) => this.let_(name, ty, def, body))
                        )
                })
        })
    }

    /**
     * A matched token types as the pattern-matched type it inhabits
     * (lc.md §5.1 T-Token: the sole inhabitant of a `DataType`).
     *
     * The premise `p ∈ registry ∧ p is a DataType` is enforced by the
     * base `patternTokenProd`'s gate — the branch is only taken when the
     * lookup yields a `DataType`, so a violation here is a caller
     * bug, not an input error: it fails LOUDLY (`assert`) rather than
     * degrading to `Any`. A silent `Any` would type an unregistered token,
     * and under an `Any` annotation the wrong type satisfies S-Refl — the
     * same absorption shape the variantProd override closes for T-Variant.
     */
    protected matchedToken(carrier: DataType, _text: string): Type {
        const carrierName = carrier.name
        // The carrier arrives as an INSTANCE — the production resolved it
        // through the registry and passed it on, so no second lookup can
        // disagree with the gate that admitted the term. The premise check
        // remains as a loud guard: a violation here is a caller bug, because
        // the token gate (patternTokenProd) must be consulted first, and a
        // silent `Any` would type an unregistered token (under an `Any`
        // annotation the wrong type satisfies S-Refl).
        if (!isPatternCarrierType(carrier)) {
            throw new Error(
                `matchedToken premise violated: "${carrierName}" is not a registered pattern carrier — the token gate (patternTokenProd) must be consulted before this action`,
            )
        }
        return carrier
    }

    // ── T-Pattern: Γ ⊢ match("p") : T ───────────────────────────────────────────

    /**
     * A pattern-matched construction types as the pattern-matched type whose
     * declared pattern the form names (lc.md §5.1 T-Pattern).
     *
     * The premises — the source parses, it is anchored, it is DECLARED on a
     * registered `DataType`, and its type references resolve — are
     * enforced by the base `patternMatchProd`'s gate (`patternTypeName`), so a
     * violation here is a caller bug, not an input error: it fails LOUDLY
     * (`assert`) rather than degrading to `Any`, the same shape as
     * `matchedToken`. A silent `Any` would type an undeclared pattern's
     * construction, and under an `Any` annotation the wrong type satisfies
     * S-Refl — the absorption shape the production-path overrides exist to
     * close.
     */
    @ensures(
        (_self: LCTypeCheck, _args: [DataType, string, string], _old, result: Type) =>
            isWellFormedType(result),
        { rule: "T-Pattern", role: "conclusion", formula: "result : T" },
    )
    protected matchedPattern(
        carrier: DataType,
        _patternSource: string,
        _rawSource: string,
    ): Type {
        const carrierName = carrier.name
        // The carrier is the instance the pattern gate resolved, so the
        // premise below is a loud caller-bug guard rather than a second
        // resolution — the same compile-error-not-silent-widening discipline
        // `matchedToken` applies.
        if (!isPatternCarrierType(carrier)) {
            throw new Error(
                `matchedPattern premise violated: "${carrierName}" is not a registered pattern carrier — the pattern gate (patternMatchProd) must be consulted before this action`,
            )
        }
        return carrier
    }

    /**
     * Override `patternMatchProd` to enforce T-Pattern's premises in the
     * production path. The base production's gate (`patternTypeName`) covers
     * the full premise set — source parses, anchored, declared on a registered
     * `DataType` — and the checker's context is irrelevant to them (the
     * rule reads the REGISTRY, not Γ), so the base gate IS the premise check.
     * No Γ-dependent premise exists: T-Pattern's formal rule is `T = μ α. Σᵢ
     * pᵢ ∧ input matches pₖ ∧ tok : Token` — no Γ judgment. The conclusion is
     * committed through the base `epsilon(this.matchedPattern(...))` — the
     * `@ensures`-contracted action is only reached on the verified path (the
     * production commits its conclusion via `epsilon` after the gate), so
     * this contract encodes the conclusion the rule model reads.
     */
    // match("p")  — T-Pattern (premises enforced by the base patternMatchProd gate)
}
