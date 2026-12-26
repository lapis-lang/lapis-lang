/**
 * LC Subtyping — the decision procedure for the subtyping relation `<:`.
 *
 * See _docs/theory/lc.md §4 for the formal specification.
 *
 * Implements:
 *   S-Refl, S-Top, S-Bot, S-Trans, S-Var (§4)
 *   S-Fun (§4.1)
 *   S-Data-Width, S-Data-Depth (§4.2)
 *   S-Codata-Width, S-Codata-Depth (§4.3)
 *   S-And-Intro, S-And-Elim (§4.4)
 */

import {
    Any,
    CodataType,
    DataType,
    FunType,
    inSameFamily,
    IntersectionType,
    isDeclaredTypeKind,
    isTypeKind,
    Nothing,
    PolymorphicType,
    TokenType,
    type Type,
    TypeVar,
    TypeVarEnv,
} from "./types.ts"

import { patternToString } from "./pattern_lang.ts"

/**
 * The Type-universe membership test: is this value actually a declared
 * kind? This is the lattice module's boundary — ONE validation at the
 * module's entry: the invariant is enforced at its construction point, not
 * scattered in prose.
 *
 * The grammar edge already enforces the deeper invariant (every
 * production-path override rejects a failed premise with `empty<Type>()`
 * BEFORE a contracted action runs, so the failure sentinel cannot flow into
 * a Type-typed channel); this check is what makes a BYPASSED edge crash
 * loudly instead of silently satisfying a rule — `requireType` throws a
 * TypeError naming the non-type operand, so a leaked sentinel can never
 * satisfy a premise.
 *
 * Routed through `t.dispatch` — a new Type subclass must answer here or the
 * boundary refuses it (the closed-universe assumption is checked, not
 * assumed).
 *
 * This is the ONE definition of "member of the closed universe" — the
 * typing grammar's `isWellFormedType` check reuses it, so a new subclass
 * cannot satisfy one consumer while being refused by the other.
 */
export function isTypeValue(t: unknown): t is Type {
    if (t === undefined || t === null) return false
    // Nominal brand check FIRST — through `isDeclaredTypeKind` (types.ts),
    // which consults the module-private brand symbol: a plain object with a
    // compatible `dispatch` method (or any forged duck-type) is refused
    // before the protocol is ever consulted — the dispatch result is data,
    // not identity, and the brand cannot be forged without the private
    // symbol.
    if (!isDeclaredTypeKind(t)) return false
    try {
        // Every kind is a member, so the arm is one default rather than ten
        // identical `() => true`s — and it stays correct when a kind is added.
        ;(t as Type).dispatch<boolean>({ default: isTypeKind })
        return true
    } catch {
        return false
    }
}

/**
 * Validate a lattice operand; a non-type throws (loud, never absorbed).
 * `caller` names the public API performing the validation, so the thrown
 * message points at the failing function (`isSubtype: sub operand …`) —
 * misattributed diagnostics would send a debugger to the wrong call site.
 */
function requireType(operand: Type, side: string, caller: string): Type {
    if (!isTypeValue(operand)) {
        throw new TypeError(
            `${caller}: ${side} operand is not a Type (the failure sentinel ` +
                `and foreign values cannot enter the lattice — the grammar edge ` +
                `rejects a failed premise with empty<Type>(), never undefined)`,
        )
    }
    return operand
}

/**
 * Check if `sub <: super_` in type variable context `delta`.
 *
 * This is the core operation of the type system. It implements the subtyping
 * rules from lc.md §4. The `delta` context provides bounds for type variables
 * (F<:). For closed types (no type variables), pass an empty TypeVarEnv.
 */
export function isSubtype(
    sub: Type,
    super_: Type,
    delta: TypeVarEnv = new TypeVarEnv(),
): boolean {
    return subtypeUnder(sub, super_, delta, new Map())
}

/**
 * The carrier pairs a μ/ν depth check is **currently assuming**, so a relation
 * that is defined coinductively terminates.
 *
 * `S-Data-Depth` (`lc.md` §4.2) and `S-Codata-Depth` (§4.3) conclude `T <: T'`
 * from `α <: T' ⊢ Fᵢ(α) <: F'ᵢ(α)` — the premise is an **assumption**, not an
 * obligation to expand. A recursive position inside `Fᵢ` therefore does not
 * have to be re-proved: it is exactly the assumption being discharged. Without
 * the memo the expansion diverges, because two declarations may name each
 * other's recursive field (two children of one parent, each narrowing `rest` to
 * its sibling, is the ordinary comb-inheritance shape and is legal):
 *
 * ```
 * isSubtype(A, P) → A.rest = B vs P.rest = Family → B <: P
 *                 → B.rest = A vs P.rest = Family → A <: P → …
 * ```
 *
 * Keyed by **instance identity** (the `Map`'s key semantics), not by name: a
 * relation between two distinct builds of one declaration is `S-Refl`'s, which
 * runs before any depth check and never reaches here, so name keying would
 * merge unrelated pairs. Both members of a key are carriers in one declaration
 * chain (the family premise ran first), so the key is a pair of published
 * instances and is stable for the duration of one top-level query.
 *
 * A fresh map is created per public `isSubtype` call and threaded through every
 * recursive one, so one query's assumptions never leak into the next.
 */
type Assumptions = Map<DataType | CodataType, Set<DataType | CodataType>>

/** Whether `sub <: super_` is already being assumed further up this query. */
function isAssumed(
    assumed: Assumptions,
    sub: DataType | CodataType,
    super_: DataType | CodataType,
): boolean {
    return assumed.get(sub)?.has(super_) ?? false
}

/**
 * Record `sub <: super_` as assumed for the duration of `body`, then restore.
 *
 * The pair is removed afterwards rather than left in place, so a *sibling*
 * branch of the same query still has to prove it — the assumption belongs to
 * the sub-derivation that needed it, not to the whole query. Callers check
 * `isAssumed` first and return early on a hit, so the pair is never already
 * present here.
 */
function assuming<T>(
    assumed: Assumptions,
    sub: DataType | CodataType,
    super_: DataType | CodataType,
    body: () => T,
): T {
    const inner = assumed.get(sub)
    if (inner === undefined) assumed.set(sub, new Set([super_]))
    else inner.add(super_)
    try {
        return body()
    } finally {
        const set = assumed.get(sub)!
        set.delete(super_)
        if (set.size === 0) assumed.delete(sub)
    }
}

/** `isSubtype`'s implementation, carrying the coinductive assumption set. */
function subtypeUnder(
    sub: Type,
    super_: Type,
    delta: TypeVarEnv,
    assumed: Assumptions,
): boolean {
    // The parameters are typed `Type` (strict null checks forbid undefined)
    // and the grammar edge enforces the invariant: every production-path
    // override rejects a failed premise with `empty<Type>()` BEFORE any
    // contracted action runs, so `undefined` (the contract-failure sentinel)
    // cannot reach the lattice as an operand. A bypassed edge is a caller
    // bug — `requireType` throws loudly, never silently satisfying a
    // premise via S-Top.
    requireType(sub, "sub", "isSubtype")
    requireType(super_, "super", "isSubtype")

    // S-Bot: Nothing <: σ (for any σ)
    if (sub.isUninhabited()) return true

    // S-Top: σ <: Any (for any σ)
    if (super_.isTop()) return true

    // S-Refl: σ <: σ
    if (sub.equals(super_)) return true

    // S-Var: α <: σ (where σ is α's bound in Δ)
    if (sub instanceof TypeVar) {
        const bound = delta.lookup(sub.name)
        if (bound && subtypeUnder(bound, super_, delta, assumed)) return true
        // Same-name variables in the same Δ slot are THE binder: name identity
        // is the promotion rule, not S-Refl's structural equality. This is
        // deliberately name-only, unlike `TypeVar.equals` (which includes the
        // bound): here both operands are being read against the SAME Δ
        // context, so equal names are guaranteed equal bounds by the context —
        // the context, not the type, is what makes them the same binder. A
        // free-standing TypeVar (no Δ) that reaches S-Var falls to the
        // conservative name-only recovery below, which is the F<: treatment
        // the calculus's bounded quantification requires (lc.md §4).
        if (super_ instanceof TypeVar && sub.name === super_.name) return true
    }

    // S-Fun: τ₁ <: σ₁ ∧ σ₂ <: τ₂ ⟹ σ₁→σ₂ <: τ₁→τ₂
    if (sub instanceof FunType && super_ instanceof FunType) {
        return subtypeUnder(super_.param, sub.param, delta, assumed) && // contravariant domain
            subtypeUnder(sub.result, super_.result, delta, assumed) // covariant codomain
    }

    // S-All: ∀α<:σ₁.τ₁ <: ∀α<:σ₂.τ₂  iff  σ₁ <: σ₂ ∧ σ₂ <: σ₁ ∧ τ₁ <: τ₂
    // (bounds must be equal, body is covariant under the bound)
    if (sub instanceof PolymorphicType && super_ instanceof PolymorphicType) {
        // Bounds must be equivalent (both directions)
        if (!subtypeUnder(sub.bound, super_.bound, delta, assumed)) return false
        if (!subtypeUnder(super_.bound, sub.bound, delta, assumed)) return false
        // Body is covariant, with α bound to super_'s bound in both contexts
        const delta1 = delta.extend(super_.typeVarName, super_.bound)
        return subtypeUnder(sub.body, super_.body, delta1, assumed)
    }

    // S-Data-Width + S-Data-Depth: μ-type subtyping. ONE branch — the
    // unified carrier's rule: width covers the pattern members
    // (`isDataTypeSubtype`'s member clause), so a second reflexive-only
    // DataType branch here would be unreachable.
    if (sub instanceof DataType && super_ instanceof DataType) {
        return isDataTypeSubtype(sub, super_, delta, assumed)
    }

    // S-Codata-Width + S-Codata-Depth: ν-type subtyping
    if (sub instanceof CodataType && super_ instanceof CodataType) {
        return isCodataTypeSubtype(sub, super_, delta, assumed)
    }

    // Token: only reflexive and <: Any (already handled by S-Top)
    if (sub instanceof TokenType && super_ instanceof TokenType) return true

    // S-And-Intro / S-And-Elim: intersection subtyping
    if (sub instanceof IntersectionType) {
        // S-And-Elim: σ ∧ τ <: σ (and σ ∧ τ <: τ)
        if (subtypeUnder(sub.left, super_, delta, assumed)) return true
        if (subtypeUnder(sub.right, super_, delta, assumed)) return true
    }
    if (super_ instanceof IntersectionType) {
        // S-And-Intro: σ <: τ₁ ∧ σ <: τ₂ ⟹ σ <: τ₁ ∧ τ₂
        if (
            subtypeUnder(sub, super_.left, delta, assumed) &&
            subtypeUnder(sub, super_.right, delta, assumed)
        ) {
            return true
        }
    }

    return false
}

/**
 * S-Data-Width + S-Data-Depth combined, within one family.
 *
 * Width: more variants = subtype (T has all of T's variants, possibly more).
 * Depth: field narrowing = subtype (T's field types <: T's field types).
 *
 * The family premise (`lc.md` §4.2, `T ~ T'`) comes first: two declarations are
 * related only when one descends from the other through `<:`. Shape alone
 * relates nothing — two unrelated carriers that happen to declare the same
 * variants in the same field order are not interchangeable, which is what makes
 * this relation agree with `equals`'s declaration test. Because `allVariants()`
 * walks the parent chain, a declared child's member set already contains its
 * parent's, so the premise only ever *rejects*: every case width should admit
 * still reaches the walk below.
 *
 * Depth is discharged **coinductively**. `lc.md` §4.2 states it as
 * `Δ, α <: T' ⊢ Fᵢ(α) <: F'ᵢ(α)`: the recursive position arrives bound to `T'`,
 * so a nested carrier pair whose first member is the one being analyzed is the
 * assumption itself and is admitted without further proof. `assumed` records
 * which pairs are in scope for exactly that reason, and without it a pair of
 * declarations that name each other's recursive field expands forever (see
 * `Assumptions`).
 */
function isDataTypeSubtype(
    sub: DataType,
    super_: DataType,
    delta: TypeVarEnv,
    assumed: Assumptions,
): boolean {
    if (!inSameFamily(sub, super_)) return false

    // The premise, discharged: this pair is already being proved further up, so
    // re-entering is the assumption itself rather than a new obligation.
    if (isAssumed(assumed, sub, super_)) return true

    return assuming(assumed, sub, super_, () => {
        const subVariants = sub.allVariants()
        const superVariants = super_.allVariants()

        // S-Data-Width: every variant in super_ must be in sub
        for (const sv of superVariants) {
            const subVariant = subVariants.find((v) => v.name === sv.name)
            if (!subVariant) return false

            // S-Data-Depth: field types must be subtypes (covariant), under the
            // rule's premise (`lc.md` §4.2: `Δ, α <: T'`). Each field is
            // resolved against the SUPERTYPE before comparing. A field typed
            // `Family` is α of the carrier it belongs to and the premise fixes α
            // at `T'`, so an open recursive field reads as `T'` here; a field
            // already naming a concrete carrier keeps that name, and is compared
            // as itself — which is why the pair below is not `O <: O`:
            //
            //   subtype(F', P) where F'.rest = O, P.rest = Family
            //   => O <: P   => false, and correctly so
            //
            // The asymmetry is the rule: narrowing is one-directional, so only
            // the μ-bound side is instantiated. Comparing the raw types instead
            // made `Family` against a `DataType` fall through every arm of
            // `isSubtype` to `false`, so a declared `<:` child was not a
            // subtype of its own parent.
            if (subVariant.fields.length !== sv.fields.length) return false
            for (let i = 0; i < subVariant.fields.length; i++) {
                const subField = subVariant.fields[i]!
                const superField = sv.fields[i]!
                if (
                    !subtypeUnder(
                        subField.type.resolveFamily(super_),
                        superField.type.resolveFamily(super_),
                        delta,
                        assumed,
                    )
                ) {
                    return false
                }
            }
        }

        // S-Data-Width (pattern members): every pattern member the SUPER's
        // lineage declares must be declared in the SUB's lineage by canonical
        // source — a pattern member's width contribution is its declared
        // CONSTRUCTOR identity (a pattern the sub's lineage lacks is an
        // inhabitant the sub cannot produce). Depth does not apply: patterns
        // bind no fields.
        for (const superPattern of super_.allPatterns()) {
            const source = patternToString(superPattern)
            if (sub.findPattern(source) === undefined) return false
        }

        return true
    })
}

/**
 * S-Codata-Width + S-Codata-Depth combined, within one family.
 *
 * Width: more observers = subtype (T has all of T's observers, possibly more).
 * Depth: observer type narrowing = subtype (T's observer types <: T's,
 * contravariant).
 *
 * The same family premise as the data case (`lc.md` §4.3), for the same reason.
 * It does not touch protocol conformance: a protocol is the intersection of its
 * members, so satisfying one is `S-And-Intro`'s structural judgement, not a
 * width comparison between two `ν`-types.
 */
function isCodataTypeSubtype(
    sub: CodataType,
    super_: CodataType,
    delta: TypeVarEnv,
    assumed: Assumptions,
): boolean {
    if (!inSameFamily(sub, super_)) return false

    // The premise, discharged — see `isDataTypeSubtype`'s guard.
    if (isAssumed(assumed, sub, super_)) return true

    return assuming(assumed, sub, super_, () => {
        const subObservers = sub.allObservers()
        const superObservers = super_.allObservers()

        // S-Codata-Width: every observer in super_ must be in sub
        for (const so of superObservers) {
            const subObs = subObservers.find((o) => o.name === so.name)
            if (!subObs) return false

            // S-Codata-Depth: observer types contravariant
            // T's observer type <: T's observer type means:
            // super_'s type <: sub's type (contravariant)
            if (!subtypeUnder(so.type, subObs.type, delta, assumed)) {
                return false
            }
        }

        return true
    })
}

// ── Type equality ─────────────────────────────────────────────────────────────

/**
 * Check if two types are structurally equal — a delegate over the Type
 * hierarchy's own `.equals`. Kept as a named export because the lattice's
 * consumers read it as "the equality operator on σ"; the grammar-edge
 * invariant makes a leaked sentinel a caller bug, not a case to guard.
 */
export function typeEquals(a: Type, b: Type): boolean {
    requireType(a, "a", "typeEquals")
    requireType(b, "b", "typeEquals")
    return a.equals(b)
}

// ── Join and Meet: lattice operations ────────────────────────────────────────
//
// Adapted from TAPL §16.4 (fullfsub). These compute the least upper bound
// (join) and greatest lower bound (meet) of two types in the subtyping
// lattice. Used for:
//   - Fold result type inference (join of handler body types)
//   - Conditional branch type checking (join of both arms)
//   - Nothing propagation (meet with Nothing = Nothing)

/**
 * Compute the **join** (least upper bound) of `s` and `t` — the smallest
 * type that both `s` and `t` are subtypes of.
 *
 *   join(s, t) = t          if s <: t
 *   join(s, t) = s          if t <: s
 *   join(σ₁→σ₂, τ₁→τ₂) = (meet(σ₁, τ₁)) → (join(σ₂, τ₂))
 *   join(s, t) = Any        otherwise (no common supertype)
 */
export function join(
    s: Type,
    t: Type,
    delta: TypeVarEnv = new TypeVarEnv(),
): Type {
    // `Type`-typed operands (strict null checks) + the grammar-edge invariant
    // (a failed premise is `empty<Type>()`, never a leaked sentinel) keep the
    // lattice's operands types; `requireType` (via `isSubtype`) throws on a
    // bypassed edge.
    requireType(s, "s", "join")
    requireType(t, "t", "join")

    if (isSubtype(s, t, delta)) return t
    if (isSubtype(t, s, delta)) return s

    // Nothing <: everything, so the above handles Nothing cases.
    // Any is handled: if either is Any, isSubtype(s, Any) = true → return Any.

    if (s instanceof FunType && t instanceof FunType) {
        const dom = meet(s.param, t.param, delta)
        return new FunType(dom, join(s.result, t.result, delta))
    }

    if (s instanceof PolymorphicType && t instanceof PolymorphicType) {
        // join of ∀α<:σ₁.τ₁ and ∀α<:σ₂.τ₂ = ∀α<:meet(σ₁,σ₂).join(τ₁,τ₂)
        // (if bounds are compatible)
        if (isSubtype(s.bound, t.bound, delta) && isSubtype(t.bound, s.bound, delta)) {
            const delta1 = delta.extend(s.typeVarName, s.bound)
            return new PolymorphicType(
                s.typeVarName,
                meet(s.bound, t.bound, delta),
                join(s.body, t.body, delta1),
            )
        }
    }

    // No common supertype found
    return Any
}

/**
 * Compute the **meet** (greatest lower bound) of `s` and `t` — the largest
 * type that is a subtype of both `s` and `t`.
 *
 *   meet(s, t) = s          if s <: t
 *   meet(s, t) = t          if t <: s
 *   meet(σ₁→σ₂, τ₁→τ₂) = (join(σ₁, τ₁)) → (meet(σ₂, τ₂))
 *   meet(s, t) = Nothing    otherwise (no common subtype)
 */
export function meet(
    s: Type,
    t: Type,
    delta: TypeVarEnv = new TypeVarEnv(),
): Type {
    // `requireType` validates both operands once at the entry — the
    // invariant is enforced here, not per-guard downstream.
    requireType(s, "s", "meet")
    requireType(t, "t", "meet")

    if (isSubtype(s, t, delta)) return s
    if (isSubtype(t, s, delta)) return t

    if (s instanceof FunType && t instanceof FunType) {
        const dom = join(s.param, t.param, delta)
        return new FunType(dom, meet(s.result, t.result, delta))
    }

    if (s instanceof PolymorphicType && t instanceof PolymorphicType) {
        // meet of ∀α<:σ₁.τ₁ and ∀α<:σ₂.τ₂ = ∀α<:join(σ₁,σ₂).meet(τ₁,τ₂)
        if (isSubtype(s.bound, t.bound, delta) && isSubtype(t.bound, s.bound, delta)) {
            const delta1 = delta.extend(s.typeVarName, s.bound)
            return new PolymorphicType(
                s.typeVarName,
                join(s.bound, t.bound, delta),
                meet(s.body, t.body, delta1),
            )
        }
    }

    // No common subtype found
    return Nothing
}
