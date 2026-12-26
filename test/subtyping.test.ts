/**
 * Lattice operations tests — verify join, meet, and Nothing propagation.
 *
 * These test the subtyping lattice operations adapted from TAPL §16.4
 * (fullfsub) and the Nothing (Bot) propagation from TAPL §15.3 (rcdsubbot).
 */

import { inSameFamily, isSubtype, join, meet, typeEquals } from "../src/index.ts"
import {
    Any,
    CodataType,
    DataType,
    Family,
    Field,
    FunType,
    Nothing,
    Observer,
    type Type,
    Variant,
} from "../src/core/types.ts"
import { createQueueType, createStackType } from "./fixtures.ts"

import { assert, assertEquals, assertThrows } from "@std/assert"

// ── Types for testing ─────────────────────────────────────────────────────────

const StackType = createStackType()
const QueueType = createQueueType()

// ── Join tests ───────────────────────────────────────────────────────────────

Deno.test("join: σ <: τ ⟹ join(σ, τ) = τ", () => {
    // Nothing <: Any, so join(Nothing, Any) = Any
    assertEquals(join(Nothing, Any), Any)
})

Deno.test("join: τ <: σ ⟹ join(σ, τ) = σ", () => {
    // Nothing <: Any, so join(Any, Nothing) = Any
    assertEquals(join(Any, Nothing), Any)
})

Deno.test("join: join(σ, σ) = σ (reflexive)", () => {
    assertEquals(join(StackType, StackType), StackType)
    assertEquals(join(Any, Any), Any)
    assertEquals(join(Nothing, Nothing), Nothing)
})

Deno.test("join: join(Nothing, σ) = σ (Nothing is bottom)", () => {
    assertEquals(join(Nothing, StackType), StackType)
    assertEquals(join(Nothing, Any), Any)
})

Deno.test("join: join(σ, Any) = Any (Any is top)", () => {
    assertEquals(join(StackType, Any), Any)
    assertEquals(join(Nothing, Any), Any)
})

Deno.test("join: join of incompatible types = Any", () => {
    // Stack and Queue have no common supertype (neither is <: the other)
    assertEquals(join(StackType, QueueType), Any)
})

Deno.test("join: join(σ→τ, σ→τ) = σ→τ", () => {
    const f = new FunType(Any, StackType)
    assertEquals(join(f, f), f)
})

Deno.test("join: join(σ₁→σ₂, τ₁→τ₂) = meet(σ₁,τ₁) → join(σ₂,τ₂)", () => {
    // join(Any→Stack, Any→Any) = meet(Any,Any) → join(Stack,Any) = Any → Any
    const f1 = new FunType(Any, StackType)
    const f2 = new FunType(Any, Any)
    const result = join(f1, f2)
    assert(result instanceof FunType)
    assertEquals(result.param, Any) // meet(Any, Any) = Any
    assertEquals(result.result, Any) // join(Stack, Any) = Any
})

// ── Meet tests ────────────────────────────────────────────────────────────────

Deno.test("meet: σ <: τ ⟹ meet(σ, τ) = σ", () => {
    // Nothing <: Any, so meet(Nothing, Any) = Nothing
    assertEquals(meet(Nothing, Any), Nothing)
})

Deno.test("meet: τ <: σ ⟹ meet(σ, τ) = τ", () => {
    // Nothing <: Any, so meet(Any, Nothing) = Nothing
    assertEquals(meet(Any, Nothing), Nothing)
})

Deno.test("meet: meet(σ, σ) = σ (reflexive)", () => {
    assertEquals(meet(StackType, StackType), StackType)
    assertEquals(meet(Any, Any), Any)
    assertEquals(meet(Nothing, Nothing), Nothing)
})

Deno.test("meet: meet(σ, Any) = σ (Any is top)", () => {
    assertEquals(meet(StackType, Any), StackType)
    assertEquals(meet(Nothing, Any), Nothing)
})

Deno.test("meet: meet(σ, Nothing) = Nothing (Nothing is bottom)", () => {
    assertEquals(meet(StackType, Nothing), Nothing)
    assertEquals(meet(Any, Nothing), Nothing)
})

Deno.test("meet: meet of incompatible types = Nothing", () => {
    // Stack and Queue have no common subtype
    assertEquals(meet(StackType, QueueType), Nothing)
})

Deno.test("meet: meet(σ₁→σ₂, τ₁→τ₂) = join(σ₁,τ₁) → meet(σ₂,τ₂)", () => {
    // meet(Any→Stack, Any→Any) = join(Any,Any) → meet(Stack,Any) = Any → Stack
    const f1 = new FunType(Any, StackType)
    const f2 = new FunType(Any, Any)
    const result = meet(f1, f2)
    assert(result instanceof FunType)
    assertEquals(result.param, Any) // join(Any, Any) = Any
    assertEquals(result.result, StackType) // meet(Stack, Any) = Stack
})

// ── Family-scoped data/codata subtyping (#162, `lc.md` §4.2–§4.3) ────────────
//
// Width and depth relate carriers *within* one declaration family and never
// relate two declarations, however alike their member sets are. Before this
// rule the relation was structural, so unrelated same-shaped carriers were
// mutual subtypes while `equals` called them different — the same question
// answered two ways.

/** `Nil | Cons head: Any rest: Family`, under a chosen name. */
function listCarrier(name: string): DataType {
    return DataType.define(name)
        .addVariant(
            new Variant("Nil", []),
            new Variant("Cons", [new Field("head", Any), new Field("rest", Family)]),
        )
        .build()
}

/**
 * `Nil | Cons head: Any rest: <closed>`, where `closed` is a **published**
 * carrier named by reference rather than the μ-bound.
 *
 * This is the surface's `Cons head: Any rest: List` — the closed recursive
 * spelling `surface-syntax.md` §4.1 permits as a covariant narrowing of a
 * parent's `Family` field. `S-Data-Depth` had no way to relate the two, which is
 * what made a declared `<:` child fail to be a subtype of its own parent.
 *
 * The carrier must already be built, because a closed field names a concrete
 * instance.
 */
function closedListCarrier(
    name: string,
    closed: DataType,
    parent: DataType | null = null,
): DataType {
    const builder = parent === null ? DataType.define(name) : DataType.define(name, parent)
    return builder
        .addVariant(
            new Variant("Nil", []),
            new Variant("Cons", [new Field("head", Any), new Field("rest", closed)]),
        )
        .build()
}

/** One observer, `head: Any`, under a chosen name — the codata analogue. */
function streamCarrier(name: string): CodataType {
    return CodataType.define(name)
        .addObserver(new Observer("head", Any, false))
        .build()
}

Deno.test("family: unrelated same-shaped carriers are not mutual subtypes", () => {
    const alpha = listCarrier("Alpha")
    const beta = listCarrier("Beta")
    // Every member matches by name, arity, and field order — shape alone used
    // to admit both directions. It no longer does: the declaration decides.
    assertEquals(alpha.equals(beta), false)
    assertEquals(isSubtype(alpha, beta), false)
    assertEquals(isSubtype(beta, alpha), false)
})

Deno.test("family: reflection and a declared chain are still admitted", () => {
    const parent = DataType.define("Point2")
        .addVariant(new Variant("Cartesian2", [new Field("x", Any), new Field("y", Any)]))
        .build()
    const child = DataType.define("Point3", parent)
        .addVariant(
            new Variant("Cartesian3", [
                new Field("x", Any),
                new Field("y", Any),
                new Field("z", Any),
            ]),
        )
        .build()
    // The premise only ever rejects: `allVariants()` walks the chain, so the
    // child's member set already contains the parent's and width admits it.
    assertEquals(isSubtype(parent, parent), true)
    assertEquals(isSubtype(child, parent), true)
    assertEquals(isSubtype(parent, child), false)
})

Deno.test("family: subtypes and equals agree in both directions", () => {
    // The defect was two predicates answering one question differently. The
    // fix is not "both say false on an unrelated pair" — that is the easy half,
    // and any rule that rejects too much would pass it. The claim is that they
    // agree on *both* sides of the family line: an unrelated pair is
    // false/false, and a same-type pair is true/true.
    //
    // This cannot distinguish name-equality from instance-identity, and that is
    // the finding rather than a gap in the test: `S-Refl` decides the reflexive
    // case before the family premise is consulted, so the two readings agree on
    // every pair that reaches the premise (see the `inSameFamily` docblock).
    for (
        const [label, x, y] of [
            ["unrelated", listCarrier("Alpha"), listCarrier("Beta")],
            ["same type", listCarrier("Twin"), listCarrier("Twin")],
        ] as const
    ) {
        const mutual = isSubtype(x, y) && isSubtype(y, x)
        assertEquals(mutual, x.equals(y), `${label}: isSubtype and equals disagree`)
    }
})

Deno.test("family: the premise is the chain, not a restatement of S-Refl", () => {
    // `inSameFamily` must NOT report two same-named builds as one family: that
    // case belongs to `S-Refl`, and restating it here would be a second
    // definition of "the same type" that no caller reaches. Asserted directly,
    // because `isSubtype` cannot show the difference — it admits the pair
    // earlier.
    const a = listCarrier("Twin")
    const b = listCarrier("Twin")
    assertEquals(a.equals(b), true, "same declaration")
    assertEquals(a === b, false, "distinct instances")
    assertEquals(inSameFamily(a, b), false, "the premise is the chain alone")
    // ...while `isSubtype` still admits them, via S-Refl.
    assertEquals(isSubtype(a, b), true)
    assertEquals(isSubtype(b, a), true)
})

Deno.test("family: join of unrelated carriers is Any, and the lattice is order-free", () => {
    const alpha = listCarrier("Alpha")
    const beta = listCarrier("Beta")
    // Structural subtyping made `join` return an operand, so it was
    // order-dependent: join(Alpha,Beta) = Beta but join(Beta,Alpha) = Alpha.
    assertEquals(join(alpha, beta), Any)
    assertEquals(join(beta, alpha), Any)
    assertEquals(meet(alpha, beta), Nothing)
    assertEquals(meet(beta, alpha), Nothing)
})

Deno.test("family: a declared chain joins to its parent", () => {
    const parent = DataType.define("P2")
        .addVariant(new Variant("Base", [new Field("x", Any)]))
        .build()
    const child = DataType.define("P3", parent)
        .addVariant(new Variant("Extra", [new Field("x", Any)]))
        .build()
    assertEquals(join(child, parent), parent)
    assertEquals(join(parent, child), parent)
    assertEquals(meet(child, parent), child)
})

Deno.test("family: a same-named pair is one family, and a nested comparison agrees", () => {
    // The reading of `~` that has to be pinned: a *shared declaration* is
    // `equals` (the name), not instance identity. Two builds with one name are
    // one declaration, so they are one family — and this is the case that
    // distinguishes the two readings, since instance identity would reject it.
    const a = listCarrier("Twin")
    const b = listCarrier("Twin")
    assertEquals(a === b, false, "the two builds are distinct instances")
    assertEquals(isSubtype(a, b), true)
    assertEquals(isSubtype(b, a), true)
    assertEquals(typeEquals(a, b), true)

    // The same verdict must hold where the pair is reached as a *field* rather
    // than at the top of the judgment — a top-level pair is admitted by S-Refl
    // whatever the premise says, so only the nested position proves the premise
    // agrees with `equals`.
    //
    // The outer pair must itself be one family or the field comparison is never
    // reached: two children of one parent are siblings, not family members. So
    // the parent declares the field one way and the child narrows it to the
    // other twin.
    const parent = DataType.define("Box")
        .addVariant(new Variant("B", [new Field("v", a)]))
        .build()
    const child = DataType.define("Box2", parent)
        .addVariant(new Variant("B", [new Field("v", b)]))
        .build()
    // `child <: parent` walks `B` and asks `b <: a`. That is admitted only
    // because the two twins are one family; under instance identity the pair
    // would be rejected here while S-Refl still admitted it at the top, which is
    // the inconsistency this pins shut.
    assertEquals(isSubtype(child, parent), true)
})

Deno.test("family: codata is scoped the same way", () => {
    const a = streamCarrier("StreamA")
    const b = streamCarrier("StreamB")
    assertEquals(a.equals(b), false)
    assertEquals(isSubtype(a, b), false)
    assertEquals(isSubtype(b, a), false)

    // A declared codata chain is admitted, as for data.
    const parent = CodataType.define("S1")
        .addObserver(new Observer("head", Any, false))
        .build()
    const child = CodataType.define("S2", parent)
        .addObserver(new Observer("peek", Any, false))
        .build()
    assertEquals(isSubtype(child, parent), true)
    assertEquals(isSubtype(parent, child), false)

    // The shared-declaration reading must not leak into the premise, for codata
    // as for data: `inSameFamily` is the chain alone, and S-Refl covers the rest.
    const c = streamCarrier("Twin")
    const d = streamCarrier("Twin")
    assertEquals(c === d, false)
    assertEquals(inSameFamily(c, d), false)
    assertEquals(isSubtype(c, d), true)
})

Deno.test("family: Nothing and Any still relate to every carrier", () => {
    const alpha = listCarrier("Alpha")
    // S-Bot and S-Top run before the family premise, so the premise cannot
    // narrow them.
    assert(isSubtype(Nothing, alpha))
    assert(isSubtype(alpha, Any))
})

// ── S-Data-Depth: the recursive position across a narrowing (#102) ───────────
//
// `S-Data-Depth` is stated at α (`lc.md` §4.2: `Δ, α <: T' ⊢ Fᵢ(α) <: F'ᵢ(α)`).
// A field typed `Family` is that α and the premise fixes it at `T'`, so a
// subtype's open `rest` relates to a supertype's closed `rest` — which is what
// makes covariant field narrowing (`surface-syntax.md` §4.1) mean anything.
//
// Before the fix, the depth loop compared the raw field types, so `Family`
// against a `DataType` fell through every arm of `isSubtype` to `false`. The
// first two tests below failed then; the rest passed and stay as controls, so a
// later change cannot buy the positive case by breaking the rejection or the
// ordinary structural comparison.

Deno.test("depth: an open recursive field relates to its carrier's closed one", () => {
    // The surface program this mirrors: `data BoundedList <: List` with the
    // child narrowing `rest` from `Family` to `List`.
    const parent = listCarrier("List")
    const child = closedListCarrier("BoundedList", parent, parent)

    // The positive case. This is the only assertion here that the defect got
    // wrong in the direction a fix has to move.
    assertEquals(isSubtype(child, parent), true, "a narrowing child is a subtype of its parent")

    // Deliberately also true: a `List`'s `rest` may be any `List`, and a
    // `BoundedList`'s `rest` is any `List`, so the pair is *mutually* a subtype.
    // Asserted so nobody later "fixes" this to `false` by reaching for identity.
    assertEquals(isSubtype(parent, child), true, "the pair is mutually a subtype")
})

Deno.test("depth: the lattice agrees with the narrowing pair", () => {
    // `join`/`meet` read the subtype relation, so a broken relation shows up
    // here as `Any`/`Nothing` — the shape a wrong answer takes rather than a
    // boolean a caller might not consult.
    //
    // The pair is *mutually* a subtype (see the positive-case test), so the
    // least upper bound is both operands and the implementation answers with
    // whichever it reaches first. Asserting an operand rather than one specific
    // name is therefore the honest claim, and it is still discriminating: under
    // the defect these were `Any` and `Nothing`.
    const parent = listCarrier("List")
    const child = closedListCarrier("BoundedList", parent, parent)

    assert(typeEquals(join(child, parent), parent), "join(child, parent) is an operand")
    assert(typeEquals(join(parent, child), child), "join(parent, child) is an operand")
    assert(typeEquals(meet(child, parent), child), "meet(child, parent) is an operand")
    assert(typeEquals(meet(parent, child), parent), "meet(parent, child) is an operand")
})

Deno.test("depth: both fields open is unchanged", () => {
    // The control the defect did *not* break: `Family` against `Family` is the
    // premise at itself and was already admitted. It must stay admitted, so a
    // fix that special-cased identity would regress here.
    const parent = listCarrier("L2")
    const child = DataType.define("B2", parent)
        // Re-declaring `Cons` with the same open field is a narrowing that
        // narrows nothing, which §4.1 permits.
        .addVariant(
            new Variant("Cons", [new Field("head", Any), new Field("rest", Family)]),
        )
        .build()

    assertEquals(isSubtype(child, parent), true)
})

Deno.test("depth: a foreign carrier at a closed position is still rejected", () => {
    // The reading a fix must not take: resolving the μ-bound to `Any`, or
    // dropping the comparison, would admit this pair. `X`'s `rest` is a
    // `Family` (open to any `X`), the child narrows it to an unrelated `Y` — not
    // a narrowing at all, so it is not a subtype.
    const x = listCarrier("X")
    const y = listCarrier("Y")
    const child = closedListCarrier("Z", y, x)

    assertEquals(isSubtype(child, x), false)
})

Deno.test("depth: a concrete carrier at an open position is not resolved away", () => {
    // Only the μ-bound side is instantiated at `T'` (see `isDataTypeSubtype`): a
    // field that already names a concrete type keeps that name. `F`'s `rest` is
    // `O`, an unrelated declaration, while the parent's is open — so the check is
    // `O <: P`, not `P <: P`. Resolving *both* sides at `T'` would make every
    // closed field admissible and silently drop the narrowing requirement.
    const parent = listCarrier("P")
    const other = listCarrier("O")
    const child = closedListCarrier("F", other, parent)

    assertEquals(isSubtype(child, parent), false)
})

Deno.test("depth: declarations that name each other's recursive field terminate", () => {
    // `S-Data-Depth`'s premise is an ASSUMPTION (`Δ, α <: T'`), so a nested pair
    // whose first member is a carrier already under analysis is discharged, not
    // re-proved. Without that, two children of one parent that each narrow `rest`
    // to the other expand forever:
    //
    //   isSubtype(A, P) → A.rest = B vs P.rest = Family → B <: P
    //                   → B.rest = A vs P.rest = Family → A <: P → …
    //
    // Two children of one parent is the ordinary comb-inheritance shape, so the
    // declarations are legal (`resolve` and `elaborateProgram` both accept them).
    // Two siblings must be built in ONE group: each names the other's field, so
    // neither can be published before the other exists.
    //
    // Without the guard this test fails by stack overflow rather than by
    // assertion — there is no wrong value to assert against, which is why the
    // test exists at all.
    const parentBuilder = DataType.define("Root")
    const firstBuilder = DataType.define("First").withParent(parentBuilder)
    const secondBuilder = DataType.define("Second").withParent(parentBuilder)
    const [root, first, second] = DataType.buildAll(
        parentBuilder.addVariant(
            new Variant("Nil", []),
            new Variant("Cons", [new Field("head", Any), new Field("rest", Family)]),
        ),
        firstBuilder.addVariant(
            new Variant("Nil", []),
            new Variant("Cons", [new Field("head", Any), new Field("rest", secondBuilder)]),
        ),
        secondBuilder.addVariant(
            new Variant("Nil", []),
            new Variant("Cons", [new Field("head", Any), new Field("rest", firstBuilder)]),
        ),
    )

    // The knot really is closed the way the divergence needs: each sibling's
    // `rest` is the other published instance, so neither field is the μ-bound.
    const restOf = (t: DataType) => t.allVariants().find((v) => v.name === "Cons")!.fields[1]!.type
    assertEquals(restOf(first!), second)
    assertEquals(restOf(second!), first)

    assertEquals(isSubtype(first!, root!), true, "a narrowing child is a subtype of its parent")
    assertEquals(isSubtype(second!, root!), true, "and so is its sibling")
    assertEquals(isSubtype(root!, first!), false, "but not conversely")

    // The lattice reads the same relation, so it must terminate too.
    assert(typeEquals(join(first!, root!), root!))
    assert(typeEquals(meet(first!, root!), first!))
})

Deno.test("depth: a non-recursive field still narrows and still may not widen", () => {
    // Neither field here is the μ-bound, so every `resolveFamily` call in the
    // changed loop is the identity and this exercises the plain structural
    // comparison. That is the point: it is a control over the comparison the fix
    // rewrote *around*, not over the recursive path itself (the first four tests
    // in this group cover that).
    const tight = DataType.define("Tight")
        .addVariant(new Variant("B", [new Field("head", Nothing)]))
        .build()
    const narrow = DataType.define("Narrow", tight)
        // `Nothing <: Nothing`, the narrowest a field may get.
        .addVariant(new Variant("B", [new Field("head", Nothing)]))
        .build()
    const widen = DataType.define("Widen", tight)
        // `Any` where the parent demands `Nothing`: the field check is
        // `Any <: Nothing`, which is false.
        .addVariant(new Variant("B", [new Field("head", Any)]))
        .build()

    assertEquals(isSubtype(narrow, tight), true, "an equal field is admitted")
    assertEquals(isSubtype(widen, tight), false, "widening a field is rejected")
})

// ── Nothing propagation tests ─────────────────────────────────────────────────

Deno.test("Nothing propagation: applying Nothing returns Nothing", () => {
    // This tests the tree-walking TypeChecker's Nothing propagation.
    // If the function has type Nothing, the application has type Nothing.
    // (Principle of explosion — from ⊥, anything follows.)
    // We verify this via the subtyping lattice: Nothing <: FunType(σ, τ)
    assert(isSubtype(Nothing, new FunType(Any, Any)))
    assert(isSubtype(Nothing, StackType))
    assert(isSubtype(Nothing, Any))
})

// ── The sentinel contract (the grammar edge, not per-function guards) ────────
//
// `undefined` is the failure sentinel of a contracted action (@requires fails
// gracefully), never a type. The invariant moved from per-function guards to
// its enforcement point: the grammar edge — every production-path override
// rejects a failed premise with `empty<Type>()` BEFORE a contracted action
// runs, so `undefined` cannot reach the lattice as an operand. A leaked
// sentinel is a caller bug: it crashes loudly (no `.equals` on undefined),
// never silently satisfies a premise via S-Top.

Deno.test("sentinel: a leaked undefined crashes loudly instead of satisfying S-Top", () => {
    // Casts simulate a caller bug — a sentinel flowing into the decision
    // procedure past the grammar edge. The OLD guards absorbed it (joining
    // undefined yielded Any — the failure signal masquerading as a verdict);
    // now the boundary throws a TypeError naming the non-type operand.
    assertThrows(
        () => isSubtype(undefined as unknown as Type, Any),
        TypeError,
        "sub operand is not a Type",
    )
    assertThrows(
        () => isSubtype(Any, undefined as unknown as Type),
        TypeError,
        "super operand is not a Type",
    )
})

Deno.test("sentinel: join/meet crash on a leaked undefined (no silent failure signal)", () => {
    // The message names the CALLING API — a bad operand reaching join must
    // not be misattributed to isSubtype (and vice versa).
    assertThrows(
        () => join(undefined as unknown as Type, Any),
        TypeError,
        "join: s operand is not a Type",
    )
    assertThrows(
        () => meet(undefined as unknown as Type, Nothing),
        TypeError,
        "meet: s operand is not a Type",
    )
})

Deno.test("sentinel: typeEquals crashes on a leaked undefined", () => {
    assertThrows(
        () => typeEquals(undefined as unknown as Type, Any),
        TypeError,
        "typeEquals: a operand is not a Type",
    )
})
