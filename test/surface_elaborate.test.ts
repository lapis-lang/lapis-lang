/**
 * Surface elaboration tests — the full pipeline: source → AST → resolved →
 * elaborated → type-checked and evaluated by the *core's* one-pass grammar.
 *
 * The load-bearing assertion is the end-to-end one: a surface program that the
 * core accepts, type-checks, and evaluates. Everything between is scaffolding
 * for that.
 */

import { assert, assertEquals } from "@std/assert"
import {
    type DataDecl,
    DataType,
    elaborateProgram,
    Field,
    formatResolutionErrors,
    FunType,
    LCEval,
    LCTypeCheck,
    type ProtocolDecl,
    resolveProgram,
    SurfaceParse,
    type SurfaceProgram,
    type Type,
    TypeEnv,
    TypeRegistry,
    Variant,
    VariantVal,
} from "../src/index.ts"
import { Any, Family, finiteInhabitants, isSubtype, ValueEnv } from "../src/index.ts"
import { createBoolType } from "./fixtures.ts"

/** Run the pipeline over a source string, throwing on any stage's failure. */
function pipeline(source: string) {
    const program = new SurfaceParse().parseProgram(source)
    if (program === undefined) throw new Error(`did not parse:\n${source}`)
    const resolved = resolveProgram(program)
    if (!resolved.ok) throw new Error(formatResolutionErrors(resolved.errors))
    return { program, ...resolved, ...elaborateProgram(program) }
}

/** Type-check a core term against the elaborated registry. */
function typesOf(source: string, registry: Parameters<LCTypeCheck["setRegistry"]>[0]) {
    return [...new LCTypeCheck().setRegistry(registry).parseWith(source, new TypeEnv())]
}

/** Evaluate a core term against the elaborated registry. */
function evalOf(source: string, registry: Parameters<LCEval["setRegistry"]>[0]) {
    return [...new LCEval().setRegistry(registry).parseWith(source, new ValueEnv())]
}

/**
 * Resolve a source string and return its errors' `reason`s plus the first
 * message.
 *
 * `reasonsOf` covers the verdict-only cases; a diagnostic whose *wording* is the
 * subject (a remedy named, a position located) needs the text beside it, and a
 * whole-definition failure of the kind those messages replace carries neither.
 */
function diagnosisOf(source: string): { reasons: string[]; message: string } {
    const program = new SurfaceParse().parseProgram(source)
    if (program === undefined) return { reasons: ["parse-failure"], message: "" }
    const { errors } = resolveProgram(program)
    return { reasons: errors.map((e) => e.reason), message: errors[0]?.message ?? "" }
}

const STACK = `data Stack
    Empty
    Push value: Any rest: Family
`

// ── The registry ─────────────────────────────────────────────────────────────

Deno.test("elaborate: a `data` declaration produces one registered type", () => {
    const { types, registry } = pipeline(STACK)
    assertEquals(types.length, 1)
    assertEquals(types[0]?.name, "Stack")
    assertEquals(registry.lookup("Stack"), types[0])
})

Deno.test("elaborate: variants and their fields survive elaboration", () => {
    const { types } = pipeline(STACK)
    const stack = types[0]!
    assertEquals(stack.allVariants().map((v) => v.name), ["Empty", "Push"])
    assertEquals(stack.findVariant("Push")?.fields.map((f) => f.name), ["value", "rest"])
})

Deno.test("elaborate: `Family` becomes the μ-bound, not a named type", () => {
    const { types } = pipeline(STACK)
    assertEquals(types[0]?.findVariant("Push")?.fields[1]?.type, Family)
})

Deno.test("elaborate: the elaborated type equals its DataTypeBuilder equivalent", () => {
    // The parsed-and-elaborated declaration and the hand-built fixture must agree
    // structurally, which is what proves the surface pipeline produces the same
    // type the builder API does.
    const { types } = pipeline(STACK)
    const built = DataType.define("Stack")
        .addVariant(
            new Variant("Empty", []),
            new Variant("Push", [new Field("value", Any), new Field("rest", Family)]),
        )
        .build()

    const elaborateShape = types[0]!
    assertEquals(elaborateShape.name, built.name)
    assertEquals(
        elaborateShape.allVariants().map((v) => v.name),
        built.allVariants().map((v) => v.name),
    )
    for (const variant of built.allVariants()) {
        const mine = elaborateShape.findVariant(variant.name)!
        assertEquals(mine.fields.map((f) => f.name), variant.fields.map((f) => f.name))
        assertEquals(
            mine.fields.map((f) => f.type.toString()),
            variant.fields.map((f) => f.type.toString()),
        )
    }
})

// ── Core interoperation (§2.3's decision) ────────────────────────────────────

Deno.test("elaborate: the elaborated registry type-checks a construction", () => {
    const { registry } = pipeline(STACK)
    assert(typesOf("Empty()", registry).length === 1)
    assert(typesOf("Push(Empty(), Empty())", registry).length === 1)
})

Deno.test("elaborate: the elaborated registry rejects a wrong arity", () => {
    const { registry } = pipeline(STACK)
    assertEquals(typesOf("Push(Empty())", registry).length, 0)
})

// ── Fold elaboration (§3.1) ──────────────────────────────────────────────────

const STACK_TOP = `data Stack
    Empty
    Push value: Any rest: Family
    fold top <out: Stack>
        Empty -> Empty
        Push :value :rest -> rest
`

Deno.test("elaborate: a fold becomes an operation with the spec's types", () => {
    const { operations, types } = pipeline(STACK_TOP)
    assertEquals(operations.length, 1)
    const [op] = operations
    assertEquals(op?.name, "top")
    assertEquals(op?.paramTypes.length, 1)
    assertEquals(op?.paramTypes[0], types[0])
    assertEquals(op?.resultType, types[0])
})

Deno.test("elaborate: the fold's definition is core concrete syntax", () => {
    const { operations } = pipeline(STACK_TOP)
    // The core separates a handler's bindings with spaces and its handlers with
    // commas; a zero-field variant is a nullary construction.
    assertEquals(
        operations[0]?.definition,
        "\\e:Stack. fold [Stack] e { Empty() -> #Stack Empty(), Push(value rest) -> rest }",
    )
})

Deno.test("elaborate: the fold's definition type-checks in the core", () => {
    const { operations, registry } = pipeline(STACK_TOP)
    const forest = typesOf(operations[0]?.definition ?? "", registry)
    assertEquals(forest.length, 1)
    assertEquals(forest[0]?.toString(), "(Stack → Stack)")
})

// ── A fold's `in:` is its second parameter ──────────────────────────────────
//
// The carrier is always the first parameter, so `in:` adds one and the
// definition is a lambda per declared parameter. The parameter's name comes from
// the machinery name read from a body — the curried lambda, never a handler
// binding, because the core's `E-Fold` supplies values for the variant's fields
// only.

const NAT_PICK = `data Nat
    Zero
    Succ pred: Family
    fold pick <in: Self, out: Self>
        Zero @in -> @in
        Succ :pred @in -> @in
`

Deno.test("elaborate: `in:` adds a second parameter after the carrier", () => {
    const { operations, types } = pipeline(NAT_PICK)
    const op = operations[0]!
    assertEquals(op.paramTypes.length, 2)
    assertEquals(op.paramTypes[0], types[0])
    assertEquals(op.paramTypes[1], types[0])
})

Deno.test("elaborate: an `in:` parameter is a curried lambda, not a handler binding", () => {
    // The binding list holds the variant's fields only. The parameter appears in
    // the lambdas and in the bodies, never inside `Zero(…)` — a handler binding
    // for it would be a position `E-Fold` never fills. The emitted name is the
    // core-legal spelling of the surface keyword, which the core reserves.
    const { operations } = pipeline(NAT_PICK)
    assertEquals(
        operations[0]?.definition,
        "\\e:Nat. \\in_:Nat. fold [Nat] e { Zero() -> in_, Succ(pred) -> in_ }",
    )
})

Deno.test("elaborate: a fold with `in:` installs, types and evaluates", () => {
    // The load-bearing property: the two-parameter signature and the two-lambda
    // definition agree, so the operation enters `Ω` and runs. A one-lambda
    // emission would fail the verdict instead — `Nat → Nat` against the declared
    // `Nat → Nat → Nat`.
    const { operations, registry, opRegistry } = pipeline(NAT_PICK)
    assertEquals(operations.length, 1)
    assertEquals(opRegistry.unique("pick")?.paramTypes.length, 2)

    const def = operations[0]!.definition
    const value = evalOf(`(${def}) Zero() Succ(Zero())`, registry)[0]
    assert(value !== undefined)
    assertEquals((value as { variantName?: string }).variantName, "Succ")
})

Deno.test("resolve: an arm may not bind more names than the variant has fields", () => {
    // The `in:` value is read from the body, so a head binding beyond the field
    // count names a slot the emitted handler does not have — and the emitter,
    // which keeps only the variant's fields, would drop it silently.
    assertEquals(
        reasonsOf(`data Box
    Empty
    Fill a: Any b: Any
    fold f <out: Any>
        Empty :extra -> Empty
        Fill :a :b :extra -> a
`),
        ["arity-mismatch", "arity-mismatch"],
    )
})

Deno.test("resolve: a machine name is a namespace, so a field may also be called `in`", () => {
    // `@` is the machine's namespace (`surface-grammar.md` §2.2.1), so the five
    // names are ordinary identifiers and the machine's value is reached as
    // `@name`. A field called `in` and the fold's `in:` argument therefore
    // coexist: `:in` binds the FIELD and `@in` reads the argument. Reserving the
    // word was what made `Bar in: Any` unspellable, and it was never needed —
    // the sigil is what keeps the two apart.
    assertEquals(
        reasonsOf(`data Box
    Empty
    Fill in: Any
    fold f <in: Any, out: Any>
        Empty -> Empty
        Fill :in @in -> @in
`),
        [],
    )
})

Deno.test("elaborate: a field named `in` is emitted under a core-legal spelling", () => {
    // The surface frees the word, the **core** still reserves it (`LC_RESERVED_WORDS`
    // holds `in` for its `let … in` delimiter). So a field, an operation or a
    // binder called `in` has to be renamed on the way out, and the rename has to
    // reach the handler's *binding list* as well as its body: renaming only the
    // body emitted `Cons(in tail) -> in_`, a handler that binds one name and reads
    // another, which failed as one whole-definition `not-well-formed` with no
    // span. Both come from `coreLegalName` so they cannot disagree.
    const { operations } = pipeline(`data L
    Nil
    Cons in: Any tail: Family
    fold f <out: Any>
        Nil -> Nil
        Cons :in :tail -> in
`)
    assertEquals(
        operations[0]?.definition,
        "\\e:L. fold [L] e { Nil() -> #L Nil(), Cons(in_ tail) -> in_ }",
    )
})

Deno.test("resolve: a variant field may be named `in`", () => {
    // It could not while `in` was a keyword, which is the defect #211 fixes:
    // reserving a name the machinery reads also took it from every field, arm
    // binder and declaration. The argument is now `@in`, so the word is free.
    assertEquals(
        reasonsOf(`data Foo
    Bar in: Any
`),
        [],
    )
})

Deno.test("elaborate: the emitted `in` binder is hygienic against the fields", () => {
    // A field may be named `in_` — an ordinary identifier — so the binder is
    // chosen to avoid colliding with it. A fixed name would shadow the field and
    // change what `in_` means between the head and the body.
    const { operations } = pipeline(`data P
    Z
    M in_: Any a: Any
    fold f <in: Self, out: Any>
        Z @in -> @in
        M :in_ :a @in -> in_
`)
    assertEquals(
        operations[0]?.definition,
        "\\e:P. \\in__:P. fold [P] e { Z() -> in__, M(in_ a) -> in_ }",
    )
})

Deno.test("resolve: a fold declaring `in:` binds nothing extra in the head", () => {
    // The `in:` value is machinery-supplied, so an arm whose head names only the
    // fields is complete — `Empty` has no fields, so an empty head is correct.
    assertEquals(
        reasonsOf(`data Box
    Empty
    fold f <in: Any, out: Any>
        Empty -> Empty
`),
        [],
    )
})

Deno.test("resolve: every arm must name the `in:` parameter the same", () => {
    // One lambda encloses the whole fold, so two names for it would leave one
    // unbound in the arms that use it — and it is a keyword, so neither arm can
    // name it at all.
    assertEquals(
        reasonsOf(`data N
    Z
    S pred: Family
    fold f <in: Self, out: Self>
        Z :other -> other
        S :p :alt -> p
`),
        ["arity-mismatch", "arity-mismatch"],
    )
})

Deno.test("resolve: a spec record may not repeat a key", () => {
    // `specRecord` is a keyword list and `specType` reads the first match, so a
    // second `in:` would be dropped with no diagnostic — and it is exactly the
    // spelling an author reaches for when trying to declare a second operand.
    assertEquals(
        reasonsOf(`data N
    Z
    fold f <in: Self, in: Self, out: Self>
        Z -> Z
`),
        ["duplicate-spec-key"],
    )
})

Deno.test("elaborate: the fold evaluates through the core", () => {
    const { operations, registry } = pipeline(STACK_TOP)
    const def = operations[0]?.definition ?? ""
    const value = evalOf(`(${def}) Push(Empty(), Empty())`, registry)[0]
    assert(value !== undefined)
    assertEquals((value as { variantName?: string }).variantName, "Empty")
})

Deno.test("elaborate: a fold's arm bindings follow the declaration's field order", () => {
    // `Fill a b` binds the position, so returning `a` must yield the first
    // field's value. The fixture distinguishes the fields: `Empty` and
    // `Push(…)` are different variants, so a transposed head shows up as the
    // other value rather than as the same one.
    const { operations, registry } = pipeline(`data Box
    Empty
    Fill a: Any b: Any
    fold first <out: Any>
        Empty -> Empty
        Fill :a :b -> a
`)
    const def = operations[0]?.definition ?? ""
    const value = evalOf(`(${def}) Fill(Empty(), Push(Empty(), Empty()))`, registry)[0]
    // An `EvalErrorValue` is a *value*: asserting only that the forest is
    // non-empty would pass on a failed evaluation.
    assert(value !== undefined)
    assertEquals((value as { variantName?: string }).variantName, "Empty")
})

Deno.test("elaborate: an arm reads the field its binding names", () => {
    // The end-to-end property behind the name rule. Both fields hold a `Nat` of
    // a different magnitude, so reading the wrong slot changes the *value* and
    // a transposition cannot hide behind two equal fields. The emitted handler
    // keeps the surface names, so a reader of the core text sees the same
    // binding the author wrote.
    const source = (selected: string) =>
        `data Nat
    Zero
    Succ pred: Family

data M
    X a: Nat b: Nat
    fold pick <out: Nat>
        X :a :b -> ${selected}
`
    const magnitude = (value: unknown): number => {
        if (!(value instanceof VariantVal)) throw new Error("not a variant")
        return value.variantName === "Zero" ? 0 : 1 + magnitude([...value.fields.values()][0])
    }
    const pick = (selected: string, term: string) => {
        const { operations, registry, opRegistry } = pipeline(source(selected))
        assertEquals(operations[0]?.definition, `\\e:M. fold [M] e { X(a b) -> ${selected} }`)
        const forest = [
            ...new LCEval().setRegistry(registry).setOpRegistry(opRegistry)
                .parseWith(term, new ValueEnv()),
        ]
        // A second derivation of the same term would still yield a value, so the
        // forest's size is what proves the parse was unambiguous.
        assertEquals(forest.length, 1)
        return magnitude(forest[0])
    }

    // `X(Zero(), Succ(Zero()))` is `a = 0`, `b = 1`.
    assertEquals(pick("a", "#pick(X(Zero(), Succ(Zero())))"), 0)
    assertEquals(pick("b", "#pick(X(Zero(), Succ(Zero())))"), 1)
})

Deno.test("elaborate: `Self` means the declaring type, not the μ-bound", () => {
    // `Self` in a spec is the declaring type — what makes `Num add <in: Self,
    // out: Self>` return its operand's type. The carrier is the *first*
    // parameter and `in: Self` adds a second of the same type, so both are the
    // declaring type. `Family` is a *different* reference: the μ-bound α,
    // written in field position.
    const { operations, types } = pipeline(`data N
    Z
    fold id <in: Self, out: Self>
        Z @in -> @in
`)
    const op = operations[0]!
    assertEquals(op.paramTypes.length, 2)
    assertEquals(op.paramTypes[0], types[0])
    assertEquals(op.paramTypes[1], types[0])
    assertEquals(op.resultType, types[0])
})

Deno.test("elaborate: `Family` in a field stays the μ-bound", () => {
    const { types } = pipeline(STACK)
    assertEquals(types[0]?.findVariant("Push")?.fields[1]?.type, Family)
})

// ── A fold's declared `out:` is its result ──────────────────────────────────
//
// The σ fixpoint's seed is a join operand, so a carrier-seeded fixpoint made
// every non-carrier `out:` infer `Any` and fail the elaboration verdict with
// `returns Any, which is not <: Bool`. The fold's declared result must be the
// one it reports, or no predicate operation can enter Ω.

const BOOL_NAT = `data Bool
    True
    False

data Nat
    Zero
    Succ pred: Family
    fold isZero <out: Bool>
        Zero -> True
        Succ :pred -> False
`

Deno.test("elaborate: a non-carrier `out:` installs and keeps its declared type", () => {
    const { operations, types, opRegistry } = pipeline(BOOL_NAT)
    assertEquals(operations.length, 1)
    const op = operations[0]!
    // The declaration and the registry must agree; comparing the declaration
    // alone would pass even if the *definition* had inferred something else.
    assertEquals(op.resultType.toString(), "Bool")
    assertEquals(opRegistry.unique("isZero")?.resultType.toString(), "Bool")
    // The carrier is still the parameter — the seed change must not have
    // narrowed the fold's domain. Looked up by name so the assertion does not
    // depend on the declaration order in the fixture.
    const nat = types.find((t) => t.name === "Nat")
    assertEquals(op.paramTypes.length, 1)
    assertEquals(op.paramTypes[0], nat)
})

Deno.test("elaborate: a non-carrier fold's definition types as declared", () => {
    // End to end: the emitted text, checked by the core against the same
    // registry Ω was built from. This is the property the verdict depends on —
    // asserting only the declared signature would not catch a definition that
    // inferred `Any` while claiming `Bool`.
    const { operations, registry } = pipeline(BOOL_NAT)
    const forest = typesOf(operations[0]?.definition ?? "", registry)
    assertEquals(forest.length, 1)
    assertEquals(forest[0]?.toString(), "(Nat → Bool)")
})

// ── A binder is marked, so position is free ─────────────────────────────────
//
// Two properties the marker buys, and neither is provable from the absence of an
// error. A head that reorders its binders must *compute* the other field, and a
// head that writes a bare name must not parse at all — the old spelling has to
// be gone, not merely tolerated.

Deno.test("elaborate: an arm head is label-keyed, so its order carries no meaning", () => {
    // `X :b :a` and `X :a :b` denote the SAME handler: a binding names the field
    // it fills, so the head's order says nothing. The emitter normalizes to the
    // declaration's order, which is what makes reordering a head mean what it
    // reads like. The two fields hold `Z` and `S(Z())`, so a positional reading
    // would see the wrong value.
    const source = (head: string) =>
        `data Nat
    Z
    S pred: Family
data M
    X a: Nat b: Nat
    fold pick <out: Nat>
        X ${head} -> b
`
    const forward = pipeline(source(":a :b"))
    const reversed = pipeline(source(":b :a"))
    assertEquals(forward.operations[0]?.definition, "\\e:M. fold [M] e { X(a b) -> b }")
    assertEquals(reversed.operations[0]?.definition, forward.operations[0]?.definition)

    const [value] = [
        ...new LCEval().setRegistry(reversed.registry).setOpRegistry(reversed.opRegistry)
            .parseWith("#pick(X(Z(), S(Z())))", new ValueEnv()),
    ]
    // `b` names field `b` wherever the head wrote it — the `S(Z())`.
    assertEquals((value as { variantName?: string }).variantName, "S")
})

Deno.test("grammar: an arm head without the binder marker does not parse", () => {
    // The old spelling is gone rather than deprecated: a bare name in a head was
    // the ambiguity, so tolerating it would keep the ambiguity. `X a b` has no
    // derivation at all, which is a stronger statement than "resolution rejects
    // it" — there is nothing to resolve.
    assertEquals(
        new SurfaceParse().parseToTree(`data A
    X a: Any b: Any
    fold f <out: Any>
        X a b -> a
`).forest.size,
        0,
    )
})

Deno.test("grammar: a map transform's parameter carries the marker too", () => {
    // The transform is the third head that binds an author's name, so it takes
    // the same marker: bare `contents c` is the collision being removed, not an
    // older spelling to keep.
    assertEquals(
        new SurfaceParse().parseToTree(`data M
    A x: Any
    map m <out: M>
        x c -> c
`).forest.size,
        0,
    )
    assertEquals(
        reasonsOf(`data M
    A x: Any
    map m <out: M>
        x :c -> c
`),
        [],
    )
})

// ── A clause head is a set, so a permutation is the same clause ─────────────

Deno.test("resolve: a clause head's order does not change what it means", () => {
    // `old` identifies the pre-call snapshot wherever it is written, so the
    // three spellings below are one clause. Nothing about the body changes: the
    // name it reads denotes the same argument in each.
    const orders = [
        "ensures :self :old :result -> Zero",
        "ensures :self :result :old -> Zero",
        "ensures :result :old :self -> Zero",
    ]
    for (const clause of orders) {
        assertEquals(
            reasonsOf(`data Nat
    Zero
    fold f <out: Nat>
        ${clause}

        Zero -> Zero
`),
            [],
            clause,
        )
    }
})

const inferred = (arms: string, spec = "") => {
    const program = new SurfaceParse().parseProgram(`data Bool
    True
    False

data Nat
    Zero
    Succ pred: Family
    fold f ${spec}
${arms}
`)
    if (program === undefined) throw new Error("fixture did not parse")
    return elaborateProgram(program)
}

Deno.test("elaborate: an omitted `out:` infers the arms' common type", () => {
    // Both arms are `Nat`, so the fold is `Nat → Nat` — not `Nat → Any`.
    const result = inferred("        Zero -> Zero\n        Succ :pred -> pred")
    assertEquals(result.ok, true)
    assertEquals(result.operations[0]?.resultType.toString(), "Nat")
})

Deno.test("elaborate: an omitted `out:` infers a non-carrier type", () => {
    // The case a carrier-based guess cannot reach: the arms are `Bool` while the
    // carrier is `Nat`.
    const result = inferred("        Zero -> True\n        Succ :pred -> False")
    assertEquals(result.ok, true)
    assertEquals(result.operations[0]?.resultType.toString(), "Bool")
})

Deno.test("elaborate: an omitted `out:` whose arms disagree is rejected", () => {
    // `Nat` and `Bool` have no common supertype below `Any`, so the LUB is
    // `Any` — and an inferred `Any` would accept every use of `f`, including
    // uses the author cannot have meant. The author must say which they want.
    const result = inferred("        Zero -> True\n        Succ :pred -> Zero")
    assertEquals(result.ok, false)
    assertEquals(result.operations.length, 0)
    assertEquals(result.errors.length, 1)
    assert(result.errors[0]?.message.includes("no common type"))
    assert(result.errors[0]?.message.includes("out: Any"))
})

Deno.test("elaborate: an explicit `out: Any` allows disagreeing arms", () => {
    // The escape hatch: naming `Any` is a decision, and a decision is honoured.
    // This is what distinguishes the rule from "divergence is illegal".
    const result = inferred("        Zero -> True\n        Succ :pred -> Zero", "<out: Any>")
    assertEquals(result.ok, true)
    assertEquals(result.operations[0]?.resultType.toString(), "Any")
})

Deno.test("elaborate: an `Any`-typed arm is a legal inferred result", () => {
    // The other way an inference lands on `Any`, and it is honest: `Push`'s
    // `value` field IS `Any`, so the fold really does return `Any`. Without this
    // distinction the rule would reject a fold whose arms agree.
    const program = new SurfaceParse().parseProgram(`data Stack
    Empty
    Push value: Any rest: Family
    fold f
        Empty -> Empty
        Push :value :rest -> value
`)!
    const result = elaborateProgram(program)
    assertEquals(result.ok, true)
    assertEquals(result.operations[0]?.resultType.toString(), "Any")
})

// ── A declared `out:` is a premise on every arm ─────────────────────────────

Deno.test("elaborate: an arm that does not produce `out:` is named", () => {
    // The diagnostic half. The signature/definition verdict also rejects this,
    // but it sees the fixpoint's `Any` — the join of `Bool` and `Nat` — and can
    // only say "returns Any", naming neither the case nor the type. Checking the
    // arms first makes the message point at the mistake.
    //
    // The body must produce a type that actually disagrees: `Succ :pred -> pred`
    // would NOT, because `T-Fold` substitutes σ (= `Bool`) for the recursive
    // field, so `pred` is a `Bool` and the arm produces one.
    const result = inferred("        Zero -> True\n        Succ :pred -> Zero", "<out: Bool>")
    assertEquals(result.ok, false)
    assertEquals(result.errors.length, 1)
    const message = result.errors[0]?.message ?? ""
    assert(message.includes('"Succ"'), `expected the arm named: ${message}`)
    assert(message.includes("Bool"), `expected the declared type: ${message}`)
    assert(message.includes("Nat"), `expected the produced type: ${message}`)
})

Deno.test("elaborate: a recursive field is bound to `out:`, not to the carrier", () => {
    // `T-Fold` types an arm over the fold's result — `Fᵢ(σ)[α := σ] → σ` (`lc.md`
    // §5.2) — so a recursive field stands for σ. Binding it to the carrier made
    // the premise reject every arm returning a folded subterm under an `out:`
    // unlike the carrier.
    //
    // `pred` is σ = `Bool` here, so returning it produces a `Bool`.
    const accepted = inferred("        Zero -> True\n        Succ :pred -> pred", "<out: Bool>")
    assertEquals(accepted.ok, true)
    assertEquals(accepted.operations[0]?.resultType.toString(), "Bool")
})

Deno.test("elaborate: a fold whose result is a different shape than its carrier installs", () => {
    // A shape-changing fold: `Tree` in, `List` out, with the arm returning a
    // folded recursive child. This is what a `map` to another type elaborates to,
    // and it is the case that the carrier-substitution bug made unreachable.
    const { operations } = pipeline(`data Nat
    Zero
    Succ pred: Family

data List
    Nil
    Cons head: Nat rest: Family

data Tree
    Leaf
    Node left: Family right: Family

    fold flatten <out: List>
        Leaf -> Nil
        Node :left :right -> left
`)
    assertEquals(operations.length, 1)
    assertEquals(operations[0]?.resultType.toString(), "List")
})

Deno.test("elaborate: a fold whose arms all produce `out:` still installs", () => {
    // The no-false-positive half: the premise must not reject a correct fold.
    const result = inferred("        Zero -> True\n        Succ :pred -> False", "<out: Bool>")
    assertEquals(result.ok, true)
    assertEquals(result.operations[0]?.resultType.toString(), "Bool")
})

Deno.test("elaborate: a fold's `out:` names a carrier, and every spelling of one works", () => {
    // A result that is the fold's own carrier is the corpus's most common shape —
    // `append`, `tail`, `double` — and the three spellings are one signature:
    // `Self` resolves to the declaring type, a literal name resolves to the same
    // handle, and an omitted `out:` infers it from the arms. Asserted on the type
    // *identity* rather than its printed name, because a name would also be
    // produced by a definition that resolved something else and stringified
    // alike.
    const list = (spec: string) =>
        `data List
    Nil
    Cons head: Any tail: Family
    fold append ${spec}
        Nil @in -> Cons head: @in tail: Nil
        Cons :head :tail @in -> Cons head: head tail: tail
`
    for (
        const spec of ["<in: Any, out: Self>", "<in: Any, out: List>", "<in: Any>"]
    ) {
        const { operations, types, opRegistry } = pipeline(list(spec))
        const carrier = types.find((t) => t.name === "List")
        const op = operations[0]
        assertEquals(op?.paramTypes[0], carrier, `the carrier is the first parameter: ${spec}`)
        assertEquals(op?.resultType, carrier, `\`${spec}\` names the carrier as its result`)
        // The `Ω` entry must agree, or the verdict is about a different operation
        // than the one the program calls.
        assertEquals(opRegistry.unique("append")?.resultType, carrier)
        // The `in:` argument is a second parameter of its declared type; the
        // receiver is never replaced by it.
        assertEquals(op?.paramTypes.length, 2, `\`${spec}\` keeps the receiver: ${spec}`)
        assertEquals(op?.paramTypes[1]?.toString(), "Any", `the \`in:\` type: ${spec}`)
    }
})

Deno.test("elaborate: a carrier-result fold computes, so the second list is not dropped", () => {
    // The semantic half. A definition that installs and types but ignores the
    // extra argument would satisfy every assertion above, so the property tested
    // is the one `append` names: the argument lands at the END of the receiver,
    // where "prepend" and "drop" both give a different list.
    //
    // The appended element has to be distinguishable from the receiver's own for
    // that property to hold: with an element that also occurs in the receiver,
    // append and prepend render the same term and the assertion passes for the
    // wrong definition. `Marker.M` is a value of `Any` that no other position
    // holds, so `Cons(M(), Cons(Nil(), Nil()))` can only be append.
    const { registry, opRegistry } = pipeline(`data Marker
    M

data List
    Nil
    Cons head: Any tail: Family
    fold append <in: Any, out: Self>
        Nil @in -> Cons head: @in tail: Nil
        Cons :head :tail @in -> Cons head: head tail: tail
`)
    const appended = (term: string) =>
        [
            ...new LCEval().setRegistry(registry).setOpRegistry(opRegistry)
                .parseWith(term, new ValueEnv()),
        ].map((v) => v.renderSource()).join("")

    assertEquals(appended("#append(Nil(), M())"), "Cons(M(), Nil())")
    assertEquals(
        appended("#append(Cons(M(), Nil()), Nil())"),
        "Cons(M(), Cons(Nil(), Nil()))",
    )
})

Deno.test("elaborate: `out: Family` is refused, and the message names the rule", () => {
    // The corpus's old spelling. `Family` is the μ-bound reference inside a field,
    // so no arm can produce it; the point of the assertion is that the diagnostic
    // sends the author to `out:` rather than to a body that is already correct.
    const result = elaborateVerdictOf(`data List
    Nil
    Cons head: Any tail: Family
    fold double <out: Family>
        Nil -> Nil
        Cons :head :tail -> Cons head: head tail: tail
`)
    assertEquals(result.ok, false)
    assertEquals(result.operations.length, 0)
    assertEquals(result.opRegistry.unique("double"), undefined)
    const message = result.errors[0]?.message ?? ""
    assert(message.includes("Family"), `expected the declared type named: ${message}`)
    assert(message.includes("Self"), `expected the remedy named: ${message}`)
    assert(
        !message.includes("which is not <:"),
        `the generic message sends the reader to the body: ${message}`,
    )
})

Deno.test("elaborate: `out: Family` is refused even when every arm returns the raw field", () => {
    // The escape the per-arm premise cannot see. `T-Fold` types a recursive field
    // as σ, so with `out: Family` every arm returns a value *of* σ and the premise
    // accepts: `Wrap :x -> x` does exactly that, and the declaration installs as
    // `Box → Family`. What that costs is a result no caller can use — `Family` is
    // the μ variable, so no inhabitant of `Box` is `<: it` — and a declaration
    // whose every variant is recursive is uninhabited, which is the only shape in
    // which the emitted signature is even vacuously satisfiable. Refused at the
    // declaration instead, because the signature is the defect, not any one arm.
    const result = elaborateVerdictOf(`data Box
    Wrap x: Family
    fold unwrap <out: Family>
        Wrap :x -> x
`)
    assertEquals(result.ok, false)
    assertEquals(result.opRegistry.unique("unwrap"), undefined)
    const message = result.errors[0]?.message ?? ""
    assert(message.includes("`fold unwrap`"), `expected the declaration named: ${message}`)
    assert(message.includes("Family"), `expected the declared type named: ${message}`)
    assert(message.includes("Self"), `expected the remedy named: ${message}`)
})

Deno.test("elaborate: `in: Family` is refused, and the message names the rule", () => {
    // The parameter side of the same scoping error. A signature has no μ binder
    // above it, so `Family` there denotes a variable nothing binds. Without this
    // check the declaration still fails, but through the core's own comparison of
    // two `TypeVar` objects and as `parameter type Family does not match the
    // declared Family` — which reads as a bug in the checker.
    const result = elaborateVerdictOf(`data List
    Nil
    Cons head: Any tail: Family
    fold f <in: Family, out: Any>
        Nil -> Nil
        Cons :head :tail -> Nil
`)
    assertEquals(result.ok, false)
    assertEquals(result.opRegistry.unique("f"), undefined)
    const message = result.errors[0]?.message ?? ""
    assert(message.includes("`fold f`"), `expected the declaration named: ${message}`)
    assert(message.includes("`in: Family`"), `expected the slot named: ${message}`)
    assert(message.includes("`Self`"), `expected the remedy named: ${message}`)
    assert(
        !message.includes("does not match the declared"),
        `the core's round-trip message leaked through: ${message}`,
    )
})

Deno.test("elaborate: `in: Family` is refused on a map too, and names the kind", () => {
    // The fold's guard is only half the surface: a `map` takes the same `in:`
    // argument through the same emission path, so a fold-only check leaves the
    // map reporting the core's `parameter type Family does not match the declared
    // Family` while the fold gets the rule. Asserted separately because the two
    // call sites are independent.
    const result = elaborateVerdictOf(`data List
    Nil
    Cons head: Any tail: Family
    map bump <in: Family, out: Self>
        head :h -> h
`)
    assertEquals(result.ok, false)
    const message = result.errors[0]?.message ?? ""
    assert(message.includes("`map bump`"), `expected the map named, not a fold: ${message}`)
    assert(message.includes("`in: Family`"), `expected the slot named: ${message}`)
    assert(message.includes("`Self`"), `expected the remedy named: ${message}`)
    assert(
        !message.includes("does not match the declared"),
        `the core's round-trip message leaked through: ${message}`,
    )
})

Deno.test("elaborate: a self-call in an arm is refused, so the corpus's old body cannot return", () => {
    // `Cons :head :tail -> … (tail append: in)` was the other half of the corpus's
    // spelling, and correcting `out:` alone would leave it. `Ω`'s acyclicity rule
    // (`lc.md` §2.5) is what refuses it, and `semantics.md` §5 states the
    // consequence: a handler that re-sends the operation by name reintroduces a
    // termination obligation with no syntactic witness.
    const result = elaborateVerdictOf(`data List
    Nil
    Cons head: Any tail: Family
    fold append <in: Any, out: Self>
        Nil -> Cons head: in tail: Nil
        Cons :head :tail @in -> Cons head: head tail: (tail append: @in)
`)
    assertEquals(result.ok, false)
    assertEquals(result.operations.length, 0)
    assert(
        (result.errors[0]?.message ?? "").includes("self-reference"),
        `expected the acyclicity rule named: ${result.errors[0]?.message}`,
    )
})

Deno.test("elaborate: an operation's declared signature agrees with its definition", () => {
    // The `Ω` seal requires a definition to type as `paramTypes → resultType`.
    // A surface elaboration that produces both must therefore be self-consistent,
    // and only an assertion comparing them can catch a divergence — the
    // definition type-checking on its own says nothing about the declaration.
    //
    // The second fixture is the multi-parameter case: one lambda per declared
    // parameter, so a one-lambda emission shows up here as `N → N` against the
    // declared `N → N → N`.
    for (
        const source of [
            STACK_TOP,
            `data N
    Z
    fold id <in: Self, out: Self>
        Z @in -> @in
`,
        ]
    ) {
        const { operations, registry } = pipeline(source)
        const op = operations[0]!
        const inferred = typesOf(op.definition, registry)
        assertEquals(inferred.length, 1)
        const expected = op.paramTypes.reduce<Type>(
            (acc, param) => new FunType(param, acc),
            op.resultType,
        )
        assertEquals(inferred[0]?.toString(), expected.toString())
    }
})

// ── Resolution failures ─────────────────────────────────────────────────────

/** The reasons resolution reports for a source string. */
function reasonsOf(source: string): string[] {
    return diagnosisOf(source).reasons
}

Deno.test("resolve: `Family` cannot name a declaration", () => {
    assertEquals(reasonsOf("data Family\n    Empty\n"), ["reserved-declaration-name"])
})

Deno.test("resolve: `Self` cannot name a declaration", () => {
    assertEquals(reasonsOf("data Self\n    Empty\n"), ["reserved-declaration-name"])
})

Deno.test("resolve: a duplicate declaration is reported", () => {
    assertEquals(reasonsOf("data A\n    X\ndata A\n    Y\n"), ["duplicate-declaration"])
})

Deno.test("resolve: a duplicate variant within a type is reported", () => {
    assertEquals(reasonsOf("data A\n    X\n    X\n"), ["duplicate-variant"])
})

// ── Binding hygiene: one name, one introduction per scope ────────────────────
//
// Every binding site is a *declaration* site, and each introduces one name. A
// second introduction of the same name in the same scope is what this group
// rejects, with one reason per site so the message can name the site's remedy.
// The `Family`/`Self` half is the same rule read from the other side: those two
// names are references the language defines, so no binding site may take one.

Deno.test("resolve: a variant cannot declare two fields of one name", () => {
    // The collision is silent without this check: `Variant` is positional and
    // keeps both fields, while a constructed value's `fields` is a name-keyed
    // `Map`, so the second slot is dropped at evaluation.
    assertEquals(reasonsOf("data P1\n    X x: Any x: Any\n"), ["duplicate-field"])
})

Deno.test("resolve: a duplicate field is reported once per repeat", () => {
    // The count matches `duplicate-variant`'s: every repeat past the first
    // reports, so three declarations yield two errors rather than one.
    assertEquals(
        reasonsOf("data P1\n    X x: Any x: Any x: Any\n"),
        ["duplicate-field", "duplicate-field"],
    )
})

Deno.test("resolve: an arm's head and the variant's fields may disagree in name", () => {
    // The declared field list is kept whole, so an arm binding both positions is
    // the right arity. Deduplicating the fields would make this report
    // `arity-mismatch` claiming the variant has one field — contradicting the
    // declaration the author is looking at.
    assertEquals(
        reasonsOf(`data P1
    X x: Any x: Any
    fold f <out: Any>
        X x: p x: q -> p
`),
        ["duplicate-field"],
    )
})

Deno.test("resolve: a fold cannot have two arms for one variant", () => {
    // `E-Fold` selects exactly one handler per constructor (`lc.md` §3.1), and
    // arm order carries no meaning (`elaboration.md` §10). A second arm makes
    // the handler list a first-match chain, so it is unreachable dead code —
    // and `T-Fold` still types it, so nothing else reports it.
    assertEquals(
        reasonsOf(`data Nat
    Zero
    Succ pred: Family
    fold f <out: Nat>
        Zero -> Zero
        Zero -> Succ pred: Zero
        Succ :pred -> pred
`),
        ["duplicate-arm"],
    )
})

Deno.test("resolve: a duplicate arm is rejected even when both bodies are identical", () => {
    // Textual identity is not an exemption. A copy-pasted arm is the mistake the
    // rule exists to report, and "same body, so it does not matter" would be a
    // rule that rewards it — there is no scope for a second arm to override
    // anything in, since a fold body is a flat arm list.
    assertEquals(
        reasonsOf(`data Nat
    Zero
    Succ pred: Family
    fold f <out: Nat>
        Zero -> Zero
        Zero -> Zero
        Succ :pred -> pred
`),
        ["duplicate-arm"],
    )
})

Deno.test("resolve: a clause head cannot bind one name twice", () => {
    // A clause head is a parameter list, so a repeated name is also a name the
    // wrong slot holds: the two rules describe one mistake from two directions.
    assertEquals(
        reasonsOf(`data Nat
    Zero
    fold f <out: Nat>
        demands @self @self -> Zero

        Zero -> Zero
`),
        ["clause-arity", "duplicate-binding"],
    )
})

Deno.test("resolve: a map cannot transform one field twice", () => {
    // Each transform names the field it rewrites, so a second transform of one
    // field would replace the first rather than compose with it.
    assertEquals(
        reasonsOf(`data M
    A x: Any
    map swap <out: M>
        x :a -> a
        x :b -> b
`),
        ["duplicate-transform"],
    )
})

Deno.test("resolve: a map transform's key names a field of the declaring type", () => {
    // A key matching no field would describe nothing while the declaration still
    // read as if it did. `pred` is a field of `Nat`, not of `M`, so it is the
    // "foreign field" case rather than a misspelling.
    assertEquals(
        reasonsOf(`data Nat
    Zero
    Succ pred: Family
data M
    A x: Any
    map f <out: M>
        nope :v -> v
`),
        ["unknown-field"],
    )
    assertEquals(
        reasonsOf(`data Nat
    Zero
    Succ pred: Family
data M
    A x: Any
    map f <out: M>
        pred :v -> v
`),
        ["unknown-field"],
    )
    // The control: a field the type declares is accepted.
    assertEquals(
        reasonsOf(`data M
    A x: Any
    map f <out: M>
        x :v -> v
`),
        [],
    )
    // The field check does not mask a key check: a declaration with a closed
    // self-reference reports the field *and* leaves the transform's own verdict
    // to the key rule, so one mistake does not swallow the other.
    assertEquals(
        reasonsOf(`data Nat
    Zero
    Succ pred: Nat
data M
    A x: Any
    map f <out: M>
        nope :v -> v
`),
        ["invalid-field-type", "unknown-field"],
    )
})

// ── A `map` elaborates to a fold that rebuilds each variant ─────────────────

Deno.test("elaborate: a map emits a fold that rebuilds each variant with its transformed fields", () => {
    // Every field the map does not name is passed through, and the transform's
    // parameter renders as the field the handler binds — the author's own name
    // would not be in scope in the core handler.
    const { operations } = pipeline(`data Nat
    Zero
    Succ pred: Family

data List
    Nil
    Cons head: Nat rest: Family
    map inc <out: List>
        head :h -> Succ pred: h
`)
    assertEquals(operations.length, 1)
    const op = operations[0]!
    assertEquals(op.name, "inc")
    assertEquals(op.resultType.toString(), "List")
    assertEquals(
        op.definition,
        "\\e:List. fold [List] e { Nil() -> #List Nil(), Cons(head rest) -> #List Cons(#Nat Succ(head), rest) }",
    )
})

Deno.test("elaborate: a self-map rebuilds every element and preserves the carrier", () => {
    const { registry, operations, opRegistry } = pipeline(`data Nat
    Zero
    Succ pred: Family

data List
    Nil
    Cons head: Nat rest: Family
    map inc <out: List>
        head :h -> Succ pred: h
`)
    const eval_ = (
        source: string,
    ) => [
        ...new LCEval().setRegistry(registry).setOpRegistry(opRegistry).parseWith(
            source,
            new ValueEnv(),
        ),
    ]
    const forest = eval_("#inc(Cons(Zero(), Cons(Succ(Zero()), Nil())))")
    assertEquals(forest.length, 1)
    const value = forest[0] as VariantVal
    assertEquals(operations[0]?.resultType.toString(), "List")
    assertEquals(value.dataType.name, "List")
    assertEquals(value.renderSource(), "Cons(Succ(Zero()), Cons(Succ(Succ(Zero())), Nil()))")
})

Deno.test("elaborate: a map to a different carrier names that carrier in every construction", () => {
    // `toString`'s result is a different type with the same shape. A bare
    // construction would resolve its carrier by variant name and produce the
    // declaring type instead, so the emitted handler must name the result.
    //
    // `StrList`'s own field is `Family`, not `StrList`: a field naming the type
    // being declared is the carrier rather than the recursive position, and
    // resolution rejects it. The two spellings emit the same handle, so the
    // operation below is what either would have produced.
    const { registry, operations, opRegistry } = pipeline(`data Nat
    Zero
    Succ pred: Family

data StrList
    Nil
    Cons head: Nat rest: Family

data IntList
    Nil
    Cons head: Nat rest: Family

    map toStr <out: StrList>
        head :h -> Succ pred: h
`)
    assertEquals(operations.length, 1)
    assertEquals(operations[0]?.resultType.toString(), "StrList")
    assertEquals(
        operations[0]?.definition,
        "\\e:IntList. fold [IntList] e { Nil() -> #StrList Nil(), Cons(head rest) -> #StrList Cons(#Nat Succ(head), rest) }",
    )
    const forest = [
        ...new LCEval().setRegistry(registry).setOpRegistry(opRegistry).parseWith(
            // The carrier is named because TWO types declare `Nil` and `Cons`, and
            // neither is the receiver's type. A bare name would be a construction
            // with no derivable carrier — the ambiguity the emitted text avoids and
            // this term must spell out.
            "#toStr(#IntList Cons(Zero(), #IntList Nil()))",
            new ValueEnv(),
        ),
    ]
    assertEquals(forest.length, 1)
    assertEquals((forest[0] as VariantVal).dataType.name, "StrList")
})

Deno.test("elaborate: a map naming a field only some variants declare copies the rest", () => {
    // The whole reason for the field-keyed form: one transform, applied wherever
    // the field appears, with every other variant copied as-is.
    const { operations } = pipeline(`data Nat
    Zero
    Succ pred: Family

data Shape
    Dot
    Line x: Nat
    Label y: Nat

    map bump <out: Shape>
        x :v -> Succ pred: v
`)
    assertEquals(operations.length, 1)
    assertEquals(
        operations[0]?.definition,
        "\\e:Shape. fold [Shape] e { Dot() -> #Shape Dot(), Line(x) -> #Shape Line(#Nat Succ(x)), Label(y) -> #Shape Label(y) }",
    )
})

Deno.test("elaborate: a map whose out: has a different shape cannot be rebuilt", () => {
    // `out:` may name another carrier only when its variants answer the source's
    // one-for-one. Flattening a `Tree` into a `List` changes the shapes, and the
    // arm that states that collapse belongs to a `fold`.
    const result = elaborateProgram(
        new SurfaceParse().parseProgram(`data Nat
    Zero
    Succ pred: Family

data List
    Nil
    Cons head: Nat rest: Family

data Tree
    Leaf
    Node left: Family right: Family

    map bad <out: List>
        left :l -> l
`)!,
    )
    assertEquals(result.ok, false)
    assert(
        (result.errors[0]?.message ?? "").includes("List"),
        `expected the declared result named: ${result.errors[0]?.message}`,
    )
})

// ── A map's `out:` is a data type, and the result variant orders the rebuild ─
//
// A map copies structure onto its `out:` type, so that type has to answer each of
// the declaring type's variants with the same fields. Three premises follow, and
// each decides a failure the definition's own type check cannot see.

/** Elaborate a program and return its single operation's error, if any. */
function mapVerdict(source: string): { readonly ok: boolean; readonly message: string } {
    const program = new SurfaceParse().parseProgram(source)
    if (program === undefined) throw new Error(`did not parse:\n${source}`)
    const result = elaborateProgram(program)
    return { ok: result.ok, message: result.errors.map((e) => e.message).join(" | ") }
}

Deno.test("elaborate: a map whose out: is not a data type is rejected", () => {
    // `Any`/`Nothing`/`Family` have no variants to rebuild. Substituting the
    // declaring type for one of them would emit a term of a type the declaration
    // never named — and `List <: Any` lets `Ω` accept it, so nothing downstream
    // would notice.
    for (const out of ["Any", "Nothing", "Family"]) {
        const verdict = mapVerdict(`data Nat
    Zero
    Succ pred: Family

data List
    Nil
    Cons head: Nat rest: Family
    map bump <out: ${out}>
        head :h -> Succ pred: h
`)
        assertEquals(verdict.ok, false, `out: ${out} must be rejected`)
        assert(
            verdict.message.includes("is not a data type"),
            `out: ${out} names the premise: ${verdict.message}`,
        )
    }
})

Deno.test("elaborate: a map's result variant orders its arguments, not the source's", () => {
    // The two types declare the same fields in opposite orders. Naming the result
    // carrier while taking the order from the source variant would fill the
    // result's slots with the source's ordering — a transposition, silent whenever
    // the swapped fields share a type.
    const { operations } = pipeline(`data Nat
    Zero
    Succ pred: Family

data Bool
    True
    False

data Src
    Pair a: Nat b: Bool
    map swap <out: Dst>
        a :v -> v

data Dst
    Pair b: Bool a: Nat
`)
    assertEquals(
        operations[0]?.definition,
        "\\e:Src. fold [Src] e { Pair(a b) -> #Dst Pair(b, a) }",
    )
})

Deno.test("elaborate: a map's rebuild keeps the value in the result variant's slots", () => {
    // The value-level half: `a = Zero`, `b = True` must stay with their names
    // after the rebuild, whichever order `Dst` declares them in.
    const { registry, opRegistry } = pipeline(`data Nat
    Zero
    Succ pred: Family

data Bool
    True
    False

data Src
    Pair a: Nat b: Bool
    map swap <out: Dst>
        a :v -> v

data Dst
    Pair b: Bool a: Nat
`)
    const forest = [
        ...new LCEval().setRegistry(registry).setOpRegistry(opRegistry)
            .parseWith("#swap(#Src Pair(Zero(), True()))", new ValueEnv()),
    ]
    assertEquals(forest.length, 1)
    const value = forest[0]
    assert(value instanceof VariantVal, "not a variant")
    assertEquals(value.dataType.name, "Dst")
    assertEquals(natMagnitude(value.fields.get("a")), 0, "a")
    assertEquals(value.fields.get("b")?.renderSource(), "True()", "b")
})

Deno.test("elaborate: a map whose result variant has other fields is rejected", () => {
    // Same variant count, different field set — a shape change no field transform
    // can state, so it belongs to a `fold`.
    const verdict = mapVerdict(`data Nat
    Zero
    Succ pred: Family

data Src
    Pair a: Nat b: Nat
    map mk <out: Dst>
        a :v -> v

data Dst
    Pair x: Nat y: Nat
`)
    assertEquals(verdict.ok, false)
    assert(
        verdict.message.includes("differ"),
        `expected the field mismatch named: ${verdict.message}`,
    )
})

Deno.test("elaborate: a construction in a transform body belongs to the field's type", () => {
    // A transform produces the value that fills one field, so a construction in
    // its body belongs to that field's **declared** type — not the declaring type
    // (whose body the transform is written in) and not the result type (which the
    // rebuild produces).
    //
    // `A` and `B` are one lineage and both declare `Wrap`, so a bare name is not
    // ambiguous and the carrier is the emitter's to decide. The field's type is
    // `B`, so the transform's `Wrap` must be `#B` — reading it as the declaring
    // `A` produces a value the field cannot hold, and the definition then fails
    // to type.
    const result = elaborateProgram(
        new SurfaceParse().parseProgram(`data Nat
    Zero
    Succ pred: Family

data A
    Wrap x: Nat
    Pair b: B
    map mk <out: A>
        b :v -> Wrap x: Zero

data B <: A
    Wrap y: Nat
`)!,
    )
    // The mismatch is caught rather than emitted, and the emitted text names the
    // field's type on the transform's construction.
    assert(
        result.errors.some((e) => e.message.includes("#B Wrap()")),
        `the transform's construction must be the field's type: ` +
            `${result.errors.map((e) => e.message).join(" | ")}`,
    )
})

Deno.test("elaborate: a map's `in:` is an extra curried argument the transform reads", () => {
    // `scale` needs its factor, so a map takes an argument exactly as a fold
    // does: one more lambda around the fold, named `in_` in the core and read
    // from a transform body as `in`.
    const { registry, operations, opRegistry } = pipeline(`data Nat
    Zero
    Succ pred: Family

data Box
    Box contents: Nat

    map wrap <in: Nat, out: Box>
        contents :c -> @in
`)
    assertEquals(operations.length, 1)
    assertEquals(operations[0]?.paramTypes.map((t) => t.toString()), ["Box", "Nat"])
    assertEquals(
        operations[0]?.definition,
        "\\e:Box. \\in_:Nat. fold [Box] e { Box(contents) -> #Box Box(in_) }",
    )
    const eval_ = (source: string) => [
        ...new LCEval().setRegistry(registry).setOpRegistry(opRegistry).parseWith(
            source,
            new ValueEnv(),
        ),
    ]
    assertEquals(
        (eval_("#wrap(Box(Zero()), Succ(Zero()))")[0] as VariantVal).renderSource(),
        "Box(Succ(Zero()))",
    )
    assertEquals(
        (eval_("#wrap(Box(Zero()), Zero())")[0] as VariantVal).renderSource(),
        "Box(Zero())",
    )
})

Deno.test("elaborate: a map's `in:` binder does not collide with a field named `in_`", () => {
    // The core handler binds the variant's fields, so a field spelled `in_` would
    // shadow the lambda carrying the map's extra argument — and a transform that
    // wrote `in` would silently read the field instead. The binder is hygienic
    // against the field set, exactly as a fold's is.
    const { registry, operations, opRegistry } = pipeline(`data Nat
    Zero
    Succ pred: Family

data Box
    Box in_: Nat

    map scale <in: Nat, out: Box>
        in_ :c -> @in
`)
    assertEquals(operations.length, 1)
    assertEquals(
        operations[0]?.definition,
        "\\e:Box. \\in__:Nat. fold [Box] e { Box(in_) -> #Box Box(in__) }",
    )
    // The value distinguishes the two readings: the argument is `Succ(Zero())`
    // and the field is `Zero()`, so reading the field would answer `Box(Zero())`.
    const value = [
        ...new LCEval().setRegistry(registry).setOpRegistry(opRegistry).parseWith(
            "#scale(Box(Zero()), Succ(Zero()))",
            new ValueEnv(),
        ),
    ][0] as VariantVal
    assertEquals(value.renderSource(), "Box(Succ(Zero()))")
})

Deno.test("resolve: reading `in` in a map transform names the missing key", () => {
    // The complement of the test above: `in` is in scope only where the map
    // declares it, so the same body without the key is `unknown-operation`.
    assertEquals(
        reasonsOf(`data Nat
    Zero
    Succ pred: Family
data Box
    Box contents: Nat
    map wrap <out: Box>
        contents :c -> in
`),
        ["unknown-operation"],
    )
})

Deno.test("resolve: `inverse:` is a map-only key", () => {
    // The key describes a map's partner. A fold has no inverse semantics, so
    // accepting the key would record something nothing reads.
    assertEquals(
        reasonsOf(`data Nat
    Zero
    Succ pred: Family
    fold f <inverse: #double, out: Nat>
        Zero -> Zero
        Succ :pred -> pred
`).filter((r) => r === "unknown-spec-key"),
        ["unknown-spec-key"],
    )
})

Deno.test("resolve: an inverse pairs one-to-one, and a mutual claim is one pair", () => {
    // The pair is what the round trip is stated over, so a second map claiming
    // the same partner leaves which pair is meant ambiguous.
    assertEquals(
        reasonsOf(`data Nat
    Zero
data Box
    Box contents: Nat
    map dbl <out: Box>
        contents :c -> c
    map half <out: Box, inverse: #dbl>
        contents :c -> c
    map third <out: Box, inverse: #dbl>
        contents :c -> c
`),
        ["duplicate-inverse"],
    )
    // A mutual claim states ONE pair from both sides, so both keys are accepted.
    assertEquals(
        reasonsOf(`data Nat
    Zero
data Box
    Box contents: Nat
    map a <out: Box, inverse: #b>
        contents :c -> c
    map b <out: Box, inverse: #a>
        contents :c -> c
`),
        [],
    )
})

Deno.test("elaborate: a field declared at two types cannot be transformed", () => {
    // One transform has one type, and a field declared by several variants has no
    // single type unless they agree. A map has no variant in hand to say which
    // the author meant, so the declaration is what has to be unambiguous.
    const result = elaborateProgram(
        new SurfaceParse().parseProgram(`data Nat
    Zero
    Succ pred: Family

data Box
    Box contents: Nat

data Shape
    Dot
    Line x: Nat
    Lab x: Box

    map f <out: Shape>
        x :v -> v
`)!,
    )
    assertEquals(result.ok, false)
    assert(
        (result.errors[0]?.message ?? "").includes("more than one type"),
        `expected the conflict named: ${result.errors[0]?.message}`,
    )
})

Deno.test("elaborate: a map is an operation a body may send to", () => {
    // A map elaborates to an operation, so its name is one a body can call —
    // the same footing a fold's name is on. Before maps elaborated they
    // contributed nothing to the declared-operation set, so this send resolved
    // as `unknown-operation` while the map itself installed.
    assertEquals(
        reasonsOf(`data Nat
    Zero
    Succ pred: Family
data List
    Nil
    Cons head: Nat rest: Family
    map inc <out: List>
        head :h -> Succ pred: h
    fold incHead <out: List>
        Nil -> Nil
        Cons :head :rest -> rest inc
`),
        [],
    )
})

Deno.test("resolve: a `map` parameter may take any name, including a machine one", () => {
    // A transform's parameter is author-chosen and read only inside its
    // transform, so it never shadowed anything: the machinery's values are
    // `@name`, which is lexically distinct. Reserving the words here too was the
    // same over-reach that made `Bar in: Any` unspellable.
    for (const name of ["in", "self", "old", "prev", "aux"]) {
        assertEquals(
            reasonsOf(`data M
    A x: Any
    map m <out: M>
        x :${name} -> Zero
    Zero
`).filter((r) => r === "reserved-binding-name"),
            [],
            `a map transform may bind \`${name}\``,
        )
    }
})

Deno.test("resolve: `Family` and `Self` cannot name a binding", () => {
    // Both are references the language defines, so a clause head, an arm head,
    // or a transform parameter taking one would re-point every read beneath it.
    assertEquals(
        reasonsOf(`data Nat
    Zero
    fold f <out: Nat>
        demands :Family -> Zero

        Zero -> Zero
`),
        ["clause-name", "reserved-binding-name"],
    )
    assertEquals(
        reasonsOf(`data M
    A x: Any
    map m <out: M>
        x :Self -> Self
`),
        ["reserved-binding-name"],
    )
    // An arm head reaches the same check now that a binder is `:`-marked: the
    // field-name rule used to make both names unspellable, since no field could
    // be either. `Self` is a `reference`, so it still parses; the resolver is
    // what names it. It is also not a field, so `unknown-field` fires beside it:
    // two independent facts about one binder, both true.
    assertEquals(
        reasonsOf(`data A
    Y
    X a: Any
    fold f <out: Any>
        X :Self -> Y
`),
        ["unknown-field", "reserved-binding-name"],
    )
})

Deno.test("resolve: clause heads are positional parameter lists", () => {
    // A clause head writes exactly the arguments its kind is applied to, in the
    // order the machinery passes them (`elaboration.md` §5.1–§5.3). The head
    // IS the body's scope, so nothing is ambient: `self` is readable here
    // because the head names it, not because the machinery supplies it.
    for (
        const clause of [
            "demands :self -> self",
            "ensures :self :old :result -> result",
            "rescue :self :err :retry -> retry",
        ]
    ) {
        assertEquals(
            reasonsOf(`data Nat
    Zero
    fold f <out: Nat>
        ${clause}

        Zero -> Zero
`),
            [],
            `expected no error for: ${clause}`,
        )
    }
})

Deno.test("resolve: a clause head binds its kind's argument count exactly", () => {
    // Too few leaves a slot unnamed; too many names an argument the machinery
    // does not pass. Both are the same mistake — the head is the argument list,
    // so it has one length — and the message says which one it should be.
    //
    // Every fixture here keeps its NAMES correct, so the count is the only thing
    // wrong with it. A wrong length suppresses the position check — there is no
    // reliable position to compare — so a fixture that also misplaced a name
    // would still report the count, and asserting only the count would pass on a
    // check that never counted.
    const cases: readonly [string, string][] = [
        ["demands", "demands -> Zero"],
        ["demands", "demands :self :extra -> Zero"],
        ["ensures", "ensures :self :old -> Zero"],
        ["ensures", "ensures :self :old :result :extra -> Zero"],
        ["rescue", "rescue :self :err -> Zero"],
        ["rescue", "rescue :self :err :retry :extra -> Zero"],
    ]
    for (const [kind, clause] of cases) {
        assertEquals(
            reasonsOf(`data Nat
    Zero
    fold f <out: Nat>
        ${clause}

        Zero -> Zero
`),
            ["clause-arity"],
            `expected clause-arity for the \`${kind}\` head: ${clause}`,
        )
    }
})

Deno.test("resolve: a clause head names its kind's arguments", () => {
    // A slot name is the machinery's, so it identifies its argument wherever it
    // is written: `old` is the pre-call snapshot in any position. What a head
    // can get wrong is naming something that is no argument at all, or leaving
    // one of the arguments unnamed.
    const cases: readonly [string, string[]][] = [
        ["demands :err -> Zero", ["clause-name"]],
        ["ensures :self :old :retry -> Zero", ["clause-name"]],
        ["rescue :self :err :result -> Zero", ["clause-name"]],
    ]
    for (const [clause, expected] of cases) {
        assertEquals(
            reasonsOf(`data Nat
    Zero
    fold f <out: Nat>
        ${clause}

        Zero -> Zero
`),
            expected,
            `unexpected reasons for: ${clause}`,
        )
    }
    // The retired `args` is a count error, not a name error: dropping it leaves
    // a head one short, and adding it leaves one over.
    assertEquals(
        reasonsOf(`data Nat
    Zero
    fold f <out: Nat>
        rescue @self @err @args @retry -> Zero

        Zero -> Zero
`),
        ["clause-arity"],
    )
})

Deno.test("resolve: a clause head's order carries no meaning", () => {
    // The names are a total function from name to argument, so a permutation is
    // the same clause written differently — not a swap that reads the wrong
    // thing. Comparing positionally would report one harmless reordering twice.
    //
    // The claim is about the *emitted term*, so this compares terms rather than
    // resolutions. Two clauses that both resolve to `[]` could still elaborate
    // differently — a resolution-only assertion cannot distinguish the design
    // from a defect that emits the wrong argument. A clause-bearing operation
    // also reports `unevaluated-contract`, which is about the clause never
    // reaching the definition, not about the head; the definition is emitted
    // either way, so the comparison is available.
    const emitted = (clause: string) => {
        const program = new SurfaceParse().parseProgram(`data Nat
    Zero
    S pred: Family
    fold f <out: Nat>
        ${clause}

        Zero -> Zero
        S :pred -> pred
`)!
        assertEquals(resolveProgram(program).errors, [], `expected \`${clause}\` to resolve`)
        return elaborateProgram(program).operations[0]?.definition
    }
    const canonical = emitted("ensures :self :old :result -> Zero")
    assert(canonical !== undefined)
    assertEquals(canonical, "\\e:Nat. fold [Nat] e { Zero() -> #Nat Zero(), S(pred) -> pred }")
    for (
        const clause of [
            "ensures :self :result :old -> Zero",
            "ensures :result :old :self -> Zero",
            "ensures :old :self :result -> Zero",
            "ensures :result :self :old -> Zero",
        ]
    ) {
        assertEquals(emitted(clause), canonical, `\`${clause}\` must emit the canonical term`)
    }
})

Deno.test("resolve: `in` is the last slot, and only when the fold declares one", () => {
    // The extra argument is the operation's own, so it comes after the names
    // the machinery always passes (`elaboration.md` §5.2 applies an `ensures`
    // body to `(self, old, result, val)`). A fold that declares no `in:` has no
    // slot for it, which is the difference between the two halves here.
    const source = (spec: string, clause: string) =>
        `data Nat
    Zero
    fold f <${spec}>
        ${clause}

        Zero -> Zero
`
    assertEquals(reasonsOf(source("in: Nat, out: Nat", "ensures :self :old :result :in -> in")), [])
    assertEquals(reasonsOf(source("out: Nat", "ensures :self :old :result :in -> in")), [
        "clause-arity",
    ])
    // Declaring `in:` does not supply it: the head must still write it, so a
    // body reading it is reported twice — the head is a slot short and the read
    // names nothing.
    assertEquals(
        reasonsOf(source("in: Nat, out: Nat", "ensures :self :old :result -> in")),
        ["clause-arity", "unknown-operation"],
    )
    // `retry` stays last in a rescue, so the extra argument may name either of
    // the two positions it does not collide with.
    assertEquals(
        reasonsOf(source("in: Nat, out: Nat", "rescue :self :err :in :retry -> retry")),
        [],
    )
    assertEquals(reasonsOf(source("in: Nat, out: Nat", "rescue :self :err :retry :in -> in")), [])
    // A rescue with `in:` takes four slots, so `self err retry extra` is the
    // right count with a wrong name, and a five-name head is the count error.
    assertEquals(
        reasonsOf(source("in: Nat, out: Nat", "rescue :self :err :retry :extra -> retry")),
        ["clause-name"],
    )
    assertEquals(
        reasonsOf(source("in: Nat, out: Nat", "rescue :self :bogus :in :retry :extra -> retry")),
        ["clause-arity"],
    )
})

Deno.test("resolve: a clause head's `_` discards a slot", () => {
    // The same discard an arm head has: a slot the body does not read is
    // written `_` rather than named, and it introduces no binding.
    for (
        const clause of [
            "demands _ -> Zero",
            "ensures _ _ _ -> Zero",
            "ensures :self _ :result -> Zero",
            "rescue _ :err _ -> Zero",
        ]
    ) {
        assertEquals(
            reasonsOf(`data Nat
    Zero
    fold f <out: Nat>
        ${clause}

        Zero -> Zero
`),
            [],
            `expected no error for: ${clause}`,
        )
    }
    // A discard is not a name, so a body cannot read it. `_` is a token, not an
    // identifier, so `-> _` is not even a body: the discard spells a slot, never
    // a value.
    for (
        const body of [
            "demands _ -> _",
            "demands :self -> _",
        ]
    ) {
        assertEquals(
            new SurfaceParse().parseToTree(`data Nat
    Zero
    fold f <out: Nat>
        ${body}

        Zero -> Zero
`).forest.size,
            0,
            `expected no derivation for: ${body}`,
        )
    }
})

Deno.test("resolve: nothing is ambient in a clause body", () => {
    // The head is the scope. `self` and `in` are readable only where a head
    // writes them, so an empty head cannot read either — the EIBTI rule that
    // replaced their being supplied invisibly.
    for (const body of ["self", "in"]) {
        assertEquals(
            reasonsOf(`data Nat
    Zero
    fold f <in: Nat, out: Nat>
        demands -> ${body}

        Zero -> Zero
`),
            ["clause-arity", "unknown-operation"],
            `expected \`${body}\` to name nothing with an empty head`,
        )
    }
    // The control: naming it in the head makes it readable.
    assertEquals(
        reasonsOf(`data Nat
    Zero
    fold f <out: Nat>
        ensures @self @old @result -> self

        Zero -> Zero
`),
        [],
    )
})

Deno.test("resolve: a clause-name diagnostic names the slot and the written name", () => {
    const program = new SurfaceParse().parseProgram(`data Nat
    Zero
    fold f <out: Nat>
        ensures @self @result @bogus -> Zero

        Zero -> Zero
`)!
    const errors = resolveProgram(program).errors.filter((e) => e.reason === "clause-name")
    assertEquals(errors.length, 1)
    const message = errors[0]?.message ?? ""
    assert(message.includes(`"bogus"`), message)
    assert(message.includes(`"old"`), message)
})

Deno.test("resolve: distinct binding sites stay silent", () => {
    // One negative control per rule, so a check that over-fires fails here.
    // Two transforms may share a *parameter* name — each is its own scope — and
    // a clause head may bind several distinct names.
    assertEquals(
        reasonsOf(`data M
    A x: Any y: Any
    map swap <out: M>
        x :a -> a
        y :a -> a
`),
        [],
    )
    assertEquals(
        reasonsOf(`data Nat
    Zero
    fold f <out: Nat>
        demands @self -> Zero

        Zero -> Zero
`),
        [],
    )
    assertEquals(
        reasonsOf(`data Nat
    Zero
    Succ pred: Family
    fold f <out: Nat>
        Zero -> Zero
        Succ :pred -> pred
`),
        [],
    )
})

Deno.test("resolve: a wildcard arm is not a duplicate arm", () => {
    // `_` names no variant, so it cannot collide with a named arm, and two
    // wildcards are not "two arms for one variant" either — the second is dead
    // but no dispatch entry is duplicated. Resolution therefore reports neither;
    // the first wildcard covers everything the named arms do not, so the second
    // has nothing left to cover.
    assertEquals(
        reasonsOf("data A\n    X\n    fold f <out: Any>\n        _ -> X\n        _ -> X\n"),
        [],
    )
})

Deno.test("resolve: an undeclared type name is rejected, never minted", () => {
    // The surface has no type variables, so a typo has no legitimate reading.
    assertEquals(reasonsOf("data Box\n    Wrap x: Natt\n"), ["unknown-type"])
})

Deno.test("resolve: a function-typed FIELD is not even parseable", () => {
    // No surface form inhabits one — a function value is *only* an operation
    // reference (`grammar.ts`'s `primary`). A type is `atomType` and nothing
    // more (§3.8), so the `->` never reaches resolution: there is no function
    // type to reject, which is stronger than rejecting it later.
    assertEquals(
        reasonsOf("data Box\n    Wrap f: Any -> Any\n"),
        ["parse-failure"],
    )
})

Deno.test("resolve: a function-typed SPEC entry is not even parseable", () => {
    // A spec entry is a declared *signature*, and no operation takes a function
    // value: a map's transform is written as the transform itself (an arm body
    // bound to a field), not passed in. §3.8's `atomType` therefore has no
    // arrow, in this position either.
    assertEquals(
        reasonsOf(`data Box
    Wrap x: Any
    fold m <in: (Any -> Any), out: Any>
        Wrap :x -> x
`),
        ["parse-failure"],
    )
})

Deno.test("resolve: `Token` is not a spellable surface type", () => {
    // `Token` belongs to Lapis Core alone — a pattern fold's handler binds it
    // under the fixed name `match`, and a program consumes that binding rather
    // than writing the type (`prelude.md` §2.1). An unknown name must be
    // rejected, and `Token` is not an exception.
    assertEquals(reasonsOf("data Box\n    Wrap x: Token\n"), ["unknown-type"])
})

Deno.test("elaborate: a declaration is never captured by a same-named core type", () => {
    // A user type taking a language-defined name must resolve to *its own*
    // declaration. `Token` is the one core type a surface name could otherwise
    // shadow, so declaring it is the sharp case.
    const { types } = pipeline(`data Token
    Wrap x: Any
data Uses
    Hold t: Token
`)
    const declared = types.find((t) => t.name === "Token")
    const uses = types.find((t) => t.name === "Uses")
    const field = uses?.allVariants()[0]?.fields[0]
    assert(declared !== undefined)
    assert(field !== undefined)
    assertEquals(field.type, declared)
})

Deno.test("elaborate: a fold over a user's `data Token` type-checks", () => {
    // End to end, because the name-capture defect only showed up here: the
    // elaborated text mentions `Token`, and the core resolves that to the user's
    // registration rather than to the core-owned `@Token`.
    const { operations, registry } = pipeline(`data Token
    Empty
    Wrap x: Any
    fold size <out: Any>
        Empty -> Empty
        Wrap :x -> x
`)
    const op = operations[0]!
    assert(!op.definition.includes("@Token"), "a user type must not elaborate to @Token")
    assertEquals(typesOf(op.definition, registry).map(String), ["(Token → Any)"])
})

Deno.test("resolve: a fold arm naming a non-existent variant is reported", () => {
    assertEquals(
        reasonsOf(`data A
    X
    fold f <out: Any>
        Y -> X
`),
        ["unknown-variant"],
    )
})

Deno.test("resolve: an arm binding fewer names than the variant has fields is reported", () => {
    assertEquals(
        reasonsOf(`data A
    X a: Any b: Any
    fold f <out: Any>
        X :only -> only
`),
        ["arity-mismatch"],
    )
})

Deno.test("resolve: an arm head names its binders freely, by label", () => {
    // A binding's name is the author's, but the **label** is what says which
    // field it fills — so a head that wants another name writes the label
    // (`a: x b: y`), and the shorthand `:x` means field `x` must exist. Free
    // naming and free ordering therefore coexist, which the older positional
    // rule could not give.
    assertEquals(
        reasonsOf(`data A
    X a: Any b: Any
    fold f <out: Any>
        X a: x b: y -> x
`),
        [],
    )
    // The shorthand is a claim: `:x` names no field here, so it is reported
    // rather than silently renamed.
    assertEquals(
        reasonsOf(`data A
    X a: Any b: Any
    fold f <out: Any>
        X :x :y -> x
`),
        ["unknown-field", "unknown-field"],
    )
})

Deno.test("elaborate: `label: name` binds by label, so a field can be renamed", () => {
    // The label selects the field and the name is what the body reads. This is
    // the spelling that makes a rename possible at all: the shorthand `:name`
    // says the name IS the field's, so `:p` for field `pred` is rejected.
    // Order carries no meaning, exactly as for the shorthand.
    const source = (head: string) =>
        `data Nat
    Z
    S pred: Family

data M
    X a: Nat b: Nat
    fold f <out: Nat>
        X ${head} -> y
`
    const { operations } = pipeline(source("a: x b: y"))
    assertEquals(operations[0]?.definition, "\\e:M. fold [M] e { X(x y) -> y }")
    // ...and the reordered spelling denotes the same handler.
    const reversed = pipeline(source("b: y a: x"))
    assertEquals(reversed.operations[0]?.definition, operations[0]?.definition)
})

Deno.test("elaborate: `label: _` discards a field by name", () => {
    // A bare `_` carries no name, so it can only discard the field in the
    // position it was written. `label: _` says which field it means, which is
    // the form a reordered head needs.
    const source = (head: string) =>
        `data Nat
    Z
    S pred: Family

data M
    X a: Nat b: Nat
    fold f <out: Nat>
        X ${head} -> y
`
    const { operations } = pipeline(source("a: _ b: y"))
    assertEquals(operations[0]?.definition, "\\e:M. fold [M] e { X(a y) -> y }")
    const reversed = pipeline(source("b: y a: _"))
    assertEquals(reversed.operations[0]?.definition, operations[0]?.definition)
})

Deno.test("resolve: every binding must land on a declared field", () => {
    // A binding names the field it fills, and that is true of the shorthand too:
    // `:x` says field `x`, so a variant without one leaves a field uncovered and
    // a body reading a name no handler binds. Reporting it here is what keeps
    // that from surfacing as one whole-definition `not-well-formed` with no span
    // — the defect class §12.115 records.
    const labelled = `data A
    X a: Any b: Any
    fold f <out: Any>
        X nope: y b: y -> y
`
    assertEquals(reasonsOf(labelled).filter((r) => r === "unknown-field"), ["unknown-field"])
    const shorthand = `data A
    X a: Any b: Any
    fold f <out: Any>
        X :x :y -> x
`
    assertEquals(reasonsOf(shorthand), ["unknown-field", "unknown-field"])
})

Deno.test("resolve: an arm head may reorder its binders", () => {
    // `X :b :a -> b` binds `b` to the FIRST field, so the body computes field 1
    // under a name the declaration spells `b`. That is a visible authorial
    // choice, not a contradiction: nothing says a binder is the field's name.
    // The elaboration test below asserts the emitted handler agrees.
    assertEquals(
        reasonsOf(`data A
    X a: Any b: Any
    fold f <out: Any>
        X :b :a -> b
`),
        [],
    )
})

Deno.test("resolve: an arm head naming one binder twice is reported", () => {
    // A `:`-marked binder introduces a name, so two of them in one head is the
    // duplicate-introduction every other binding site rejects. It became
    // possible when the names stopped being the fields' — field names are
    // distinct by construction, an author's need not be.
    assertEquals(
        reasonsOf(`data A
    X a: Any b: Any
    fold f <out: Any>
        X :a :a -> a
`),
        ["duplicate-binding"],
    )
})

Deno.test("resolve: an arm head may spell the fields' names", () => {
    // The common case, and not a requirement: a binder that happens to spell the
    // field it binds is legal, since position is what ties them together.
    assertEquals(
        reasonsOf(`data A
    X a: Any b: Any
    fold f <out: Any>
        X :a :b -> a
`),
        [],
    )
})

Deno.test("resolve: `_` discards a field at any position", () => {
    // `_` is the discard token, not a name: it binds nothing, so it is legal
    // wherever a binder is, and the slot it leaves is the emitter's to spell.
    for (const head of ["X :a _ -> a", "X _ :b -> b", "X _ _ -> Y"]) {
        assertEquals(
            reasonsOf(`data A
    Y
    X a: Any b: Any
    fold f <out: Any>
        ${head}
`),
            [],
            head,
        )
    }
})

const DISCARD = `data Nat
    Z
    S pred: Family
data M
    X a: Nat b: Nat
    fold fst <out: Nat>
        X :a b: _ -> a
    fold snd <out: Nat>
        X a: _ :b -> b
    fold none <out: Nat>
        X a: _ b: _ -> Z
`

Deno.test("elaborate: a discard emits the field's declared name, not `_`", () => {
    // `_` names nothing, so a handler cannot bind it — and two discards in one
    // arm would collide on it. Each slot takes its declared name instead, which
    // keeps the handler canonical and costs nothing because nothing reads it.
    const { operations } = pipeline(DISCARD)
    const byName = new Map(operations.map((op) => [op.name, op.definition]))
    assertEquals(byName.get("fst"), "\\e:M. fold [M] e { X(a b) -> a }")
    assertEquals(byName.get("snd"), "\\e:M. fold [M] e { X(a b) -> b }")
    assertEquals(byName.get("none"), "\\e:M. fold [M] e { X(a b) -> #Nat Z() }")
})

Deno.test("elaborate: a discard's fallback avoids the binders it lands beside", () => {
    // The fallback is a name the author never wrote, so it cannot be assumed
    // distinct from the ones they did. `X :b _` wants `b` for the first slot,
    // and spelling the discarded second slot with the field's declared name
    // would emit `X(b b)` — a handler that binds one variable twice, where the
    // second wins and the body reads the *discarded* field.
    //
    // The bug this pins is silent: the term still parses and still types, so
    // only the value distinguishes it. Field 0 is `Z` (depth 0) and field 1 is
    // `S(Z())` (depth 1), so reading the wrong slot changes the answer.
    const source = `data Nat
    Z
    S pred: Family
data M
    X a: Nat b: Nat
    fold f <out: Nat>
        X a: _ :b -> b
    fold g <out: Nat>
        X a: _ :b -> b
`
    const { operations, registry, opRegistry } = pipeline(source)
    const byName = new Map(operations.map((op) => [op.name, op.definition]))
    // Distinct binders, whatever the fallback ends up being spelled.
    for (const name of ["f", "g"]) {
        const definition = byName.get(name) ?? ""
        const bound = /X\((\w+) (\w+)\)/.exec(definition)
        assert(bound !== null, definition)
        assert(bound[1] !== bound[2], `\`${name}\` binds one name twice: ${definition}`)
    }
    // A head is **label-keyed**, so `:b` names field `b` wherever it is written
    // and a bare `_` discards the field at the position it was written. Both
    // folds therefore bind `b` to the *second* field, and the discarded first
    // field falls back to its own declared name — which must not collide with
    // `b`, and does not because the fallback is chosen against the binders.
    assertEquals(byName.get("f"), `\\e:M. fold [M] e { X(a b) -> b }`)
    assertEquals(byName.get("g"), `\\e:M. fold [M] e { X(a b) -> b }`)

    // The point survives the rule change: a fallback name must not shadow a
    // binder the author wrote, because a shadowed binder still parses and still
    // types and only the value tells the difference. `b` names field 1 in both.
    const depth = (value: unknown): number =>
        (value as { variantName?: string }).variantName === "Z"
            ? 0
            : 1 + depth([...(value as { fields: Map<string, unknown> }).fields.values()][0])
    for (const [name, expected] of [["f", 1], ["g", 1]] as const) {
        const [value] = [
            ...new LCEval().setRegistry(registry).setOpRegistry(opRegistry)
                .parseWith(`#${name}(X(Z(), S(Z())))`, new ValueEnv()),
        ]
        assert(value !== undefined, `${name} produced no value`)
        assertEquals(depth(value), expected, `${name} read the wrong field`)
    }
})

Deno.test("elaborate: a discarded field cannot shadow the `in:` binder", () => {
    // The same collision one scope out. `emittedInBinding` picks a core-legal
    // spelling for the `in:` value none of the arm's binders uses — and a
    // discarded slot is one of those binders, because the emitter spells it. A
    // field named `in_` therefore has to be seen even when the head discards it.
    const { operations } = pipeline(`data P
    Z
    M in_: Any a: Any
    fold f <in: Self, out: Any>
        Z @in -> @in
        M _ :a @in -> a
`)
    assertEquals(
        operations[0]?.definition,
        "\\e:P. \\in__:P. fold [P] e { Z() -> in__, M(in_ a) -> a }",
    )
})

Deno.test("elaborate: a discard reads nothing, so the arm computes the other field", () => {
    // The value-level property behind the rule: the arm that discards the second
    // field returns the FIRST. `_` cannot be spelled in a body, so this is what
    // rules out the emission getting the slots wrong — a handler that bound the
    // discarded slot to the wrong field would make `fst` return `S`.
    const { registry, opRegistry } = pipeline(DISCARD)
    const evalOp = (name: string) =>
        [
            ...new LCEval().setRegistry(registry).setOpRegistry(opRegistry)
                .parseWith(`#${name}(X(Z(), S(Z())))`, new ValueEnv()),
        ][0]
    const variantOf = (name: string) => (evalOp(name) as { variantName?: string }).variantName
    assertEquals(variantOf("fst"), "Z")
    assertEquals(variantOf("snd"), "S")
    assertEquals(variantOf("none"), "Z")
})

Deno.test("grammar: `_` is a token, not an identifier", () => {
    // One token, one production. Every name position refuses it, which is what
    // makes the discard sound: a field cannot be declared with the name the
    // discard token is, so the arm-head exemption cannot hide a mismatch.
    const refused: [string, string][] = [
        ["field", "data Nat\n    Z\ndata M\n    X _: Nat\n"],
        ["operation", "data Nat\n    Z\n    fold _\n        Z -> Z\n"],
        ["spec key", "data Nat\n    Z\n    fold f <_: Nat, out: Nat>\n        Z -> Z\n"],
        ["message", "data Nat\n    Z\n    fold f <out: Nat>\n        Z -> Z _\n"],
        [
            "field value",
            "data Nat\n    Z\ndata M\n    X a: Nat\n    fold g <in: Nat, out: M>\n        X :a -> X a: _\n",
        ],
    ]
    for (const [where, source] of refused) {
        assertEquals(reasonsOf(source), ["parse-failure"], where)
    }
})

Deno.test("grammar: an identifier may still contain `_` after its first character", () => {
    // The restriction is on the start character only: `in_` is an ordinary name,
    // which the emitted `in` binder's hygiene depends on.
    assertEquals(
        reasonsOf(`data Nat
    Z
    S pred: Family
data M
    X a_b: Nat
    fold f <out: Nat>
        X :a_b -> a_b
`),
        [],
    )
})

Deno.test("elaborate: an arm's variant is looked up on the fold's carrier only", () => {
    // Variant names are not unique: `A` declares `Push` with two fields, `B` with
    // one. The fold's arms are patterns over `B`, so the handler must bind `B`'s
    // single field. A lookup that scans every published type can answer with `A`'s
    // two-field declaration and emit a handler that binds a slot the head never
    // wrote — a wrong arity the core reports as an unhelpful whole-definition
    // failure, if at all.
    const { operations } = pipeline(`data A
    Push left: Any right: Any
data B
    Push only: Any
    fold top <out: Any>
        Push :only -> only
`)
    assertEquals(operations[0]?.definition, "\\e:B. fold [B] e { Push(only) -> only }")
})

Deno.test("resolve: an arm head's duplicate names a name and its site", () => {
    // The message names the repeated binder and the variant, because a
    // multi-field variant gives no clue which slot the author meant.
    const [error] = resolveProgram(
        new SurfaceParse().parseProgram(`data A
    X a: Any b: Any
    fold f <out: Any>
        X :b :b -> b
`)!,
    ).errors
    assert(error !== undefined)
    assertEquals(error.reason, "duplicate-binding")
    assert(error.message.includes(`"b"`), error.message)
    assert(error.message.includes(`"X"`), error.message)
})

Deno.test("resolve: a wildcard arm is accepted now that comb inheritance lands", () => {
    // Comb inheritance is what gives `_` a semantics: it is exhaustiveness over
    // an open variant set, and elaboration expands it against the fold's own
    // variants. It is no longer a rejection.
    assertEquals(
        reasonsOf(`data A
    X
    fold f <out: Any>
        X -> X
        _ -> X
`),
        [],
    )
})

Deno.test("resolve: a well-formed program reports nothing", () => {
    assertEquals(reasonsOf(STACK_TOP), [])
})

// ── Constructor position ───────────────────────────────────────────────
//
// A constructor is a `pascalIdent` in expression position, and it is the one
// naming position `unknown-type` cannot reach: a type name is checked at its
// annotation, but a construction names its variant inside a body. These are the
// cases that used to elaborate with `errors: []`.

/** A fold over a two-field type, so a construction can be spelled in the body. */
// `add` and `negate` are declared so the only unresolved name in each body is the
// constructor the test is about: an operation reference is checked too, and a
// placeholder operator would hide the constructor behind a second diagnostic.
const withBody = (body: string) =>
    `data P
    P1
    P2 x: Any y: Any
    fold f <out: Any>
        P1 -> ${body}
    fold add <in: Any, out: Any>
        P1 -> in
        P2 :x :y -> x
    fold negate <out: Any>
        P1 -> P1
        P2 :x :y -> x
`

Deno.test("resolve: a bare construction naming no declared variant is rejected", () => {
    assertEquals(
        reasonsOf(`data P
    P1
    fold f <out: Any>
        P1 -> TotallyUnknown
`),
        ["unknown-constructor"],
    )
})

Deno.test("resolve: a construction inside a field position is walked", () => {
    // The walk is recursive: `TotallyUnknown` is the *value* of a field here, not
    // the body itself. `P2` is the two-field variant, so only the inner name is
    // at fault.
    assertEquals(
        reasonsOf(`data P
    P1
    P2 x: Any y: Any
    fold f <out: Any>
        P1 -> (P2 x: TotallyUnknown y: P1)
`),
        ["unknown-constructor"],
    )
})

Deno.test("resolve: a bare construction declared by two unrelated types is ambiguous", () => {
    const errors = resolveProgram(
        new SurfaceParse().parseProgram(`data A
    Same
data B
    Same
    fold f <out: Any>
        Same -> (Same)
`)!,
    ).errors
    assertEquals(errors.map((e) => e.reason), ["ambiguous-constructor"])
    // The diagnostic must name *both* candidates, or it cannot tell the author
    // which qualification to write.
    assert(errors[0]?.message.includes("A"), errors[0]?.message)
    assert(errors[0]?.message.includes("B"), errors[0]?.message)
})

Deno.test("resolve: a qualifier naming no declaration is rejected", () => {
    assertEquals(
        reasonsOf(`data P
    P1
    fold f <out: Any>
        P1 -> (Ghost One)
`),
        ["bad-qualifier"],
    )
})

Deno.test("resolve: a qualifier naming a type that declares no such variant is rejected", () => {
    assertEquals(
        reasonsOf(`data A
    One
    fold f <out: Any>
        One -> (A Two)
`),
        ["bad-qualifier"],
    )
})

Deno.test("resolve: a construction may name its fields in any order", () => {
    // Field names bind by name, so the written order carries no meaning: the
    // caller names each slot, and a reordered construction is the same
    // constructor. Elaboration emits the declared order (asserted below, where a
    // transposition would be visible).
    assertEquals(reasonsOf(withBody("(P2 y: P1 x: P1)")), [])
})

Deno.test("elaborate: a reordered construction emits the declared field order", () => {
    // The fields have different types, so a transposition cannot hide: `A1` is an
    // `A` and `B1` is a `B`. Writing `y:` before `x:` must still emit `(A1(), B1())`
    // — declaration order — never `(B1(), A1())`.
    const { operations } = pipeline(`data A
    A1
data B
    B1
data P
    P2 x: A y: B
    fold f <out: Any>
        P2 :x :y -> (P2 y: B1 x: A1)
`)
    assertEquals(
        operations[0]?.definition,
        "\\e:P. fold [P] e { P2(x y) -> (#P P2(#A A1(), #B B1())) }",
    )
})

Deno.test("resolve: a construction with an undeclared field is rejected", () => {
    assertEquals(reasonsOf(withBody("(P2 bogus: P1 y: P1)")), ["selector-mismatch"])
})

Deno.test("resolve: a construction naming one field twice is rejected", () => {
    assertEquals(reasonsOf(withBody("(P2 x: P1 x: P1)")), ["selector-mismatch"])
})

Deno.test("resolve: a construction omitting a field is rejected", () => {
    assertEquals(reasonsOf(withBody("(P2 x: P1)")), ["selector-mismatch"])
})

Deno.test("resolve: an inherited variant is not ambiguous", () => {
    // A child re-declaring an inherited variant narrows it (comb inheritance), so
    // the two declarations are one constructor. The prelude's own
    // `IntList <: List` is this shape; flagging it would make the prelude
    // unelaboratable.
    const program = new SurfaceParse().parseProgram(`data List
    Nil
    Cons head: Any rest: Family
data IntList <: List
    Cons head: Any rest: Family
`)!
    const { table, errors } = resolveProgram(program)
    assertEquals(table.ambiguousVariants.size, 0)
    assertEquals([...table.variants.get("Cons") ?? []], ["List", "IntList"])
    assertEquals(errors.map((e) => e.reason), [])
})

Deno.test("resolve: an unrelated third declarer keeps an inherited name ambiguous", () => {
    // The ancestry skip must not become a blanket amnesty: `Other` has no lineage
    // relation to either, so bare `Cons` still names two constructors.
    const program = new SurfaceParse().parseProgram(`data List
    Nil
    Cons head: Any rest: Family
data IntList <: List
    Cons head: Any rest: Family
data Other
    Cons
`)!
    assertEquals([...resolveProgram(program).table.ambiguousVariants], ["Cons"])
})

// ── The recursive field's spelling ──────────────────────────────────────────
//
// A field's type is one of exactly three things, and only one of them recurses.
// `Family` is the μ-bound position, so the arm receives the **already-folded**
// result and the recursion is the fold's own induction. `Self` and the declaring
// type's own name both resolve to the *carrier*, which is a closed sub-value: a
// fold over such a type cannot recurse at all, and the arm that reads the field
// as its own result infers `Any` rather than the induction (overview §12.109,
// §12.110). Rejecting the field is the only site that can name the spelling the
// author meant.
//
// The rule is "a field may not name the type it is declared in", not "a field
// may not name a declared type": two types may each hold the other, and `Family`
// cannot spell that — it is each type's own μ-bound. That is mutual recursion,
// and the control below pins it.

/** `data List` with the recursive field spelled `fieldType` — the one variable. */
const listWith = (fieldType: string) =>
    `data List
    Nil
    Cons head: Any tail: ${fieldType}
`

Deno.test("resolve: a field cannot spell `Self`", () => {
    // In a `data` declaration `Self` is the declaring type, so the field is the
    // carrier and closes the recursion silently.
    const { reasons, message } = diagnosisOf(listWith("Self"))
    assertEquals(reasons, ["invalid-field-type"])
    // The remedy is the whole point of the diagnostic: an author who wrote
    // `Self` meant the recursive position.
    assert(message.includes("`Family`"), `expected the remedy named: ${message}`)
})

Deno.test("resolve: a field cannot name its own declaration", () => {
    // The same carrier by another spelling, so the same closed reference and the
    // same verdict — `elaborateType` resolves both to the carrier's handle.
    const { reasons, message } = diagnosisOf(listWith("List"))
    assertEquals(reasons, ["invalid-field-type"])
    assert(message.includes("`Family`"), `expected the remedy named: ${message}`)
})

Deno.test("resolve: a field naming another declaration is mutual recursion", () => {
    // The control for the pair above, and the reason the rule is scoped to the
    // declaring type. Neither field can spell `Family`: it means "this type", and
    // here the field is the *other* type.
    assertEquals(
        reasonsOf(`data A
    AX b: B
data B
    BX a: A
`),
        [],
    )
})

Deno.test("resolve: `Family` remains the recursive field spelling", () => {
    // The control on the other side: the spelling the remedy names is accepted.
    assertEquals(reasonsOf(listWith("Family")), [])
})

Deno.test("resolve: a report names the field and the declaration, not just the type", () => {
    // A whole-definition `not-well-formed` is exactly what this check exists to
    // replace, so the message has to locate the field. Both halves of a field's
    // context — its own name and its variant's — are what an author greps for.
    const { message } = diagnosisOf(listWith("Self"))
    for (const located of ['"tail"', '"Cons"', '"List"']) {
        assert(message.includes(located), `expected ${located} in: ${message}`)
    }
})

Deno.test("resolve: `Self` in a signature still resolves", () => {
    // The guard against over-reach: `Self` is the *signature* spelling of the
    // declaring type (prelude.md §3), which is what makes `add <in: Self>` an
    // operation over its own carrier. Only the field position is closed.
    assertEquals(
        reasonsOf(`data Nat
    Zero
    Succ pred: Family
    fold add <in: Self, out: Self>
        Zero @in -> @in
        Succ pred: p @in -> p
`),
        [],
    )
})

Deno.test("resolve: the field premise is scoped to `data`, and `behavior` inverts it", () => {
    // The rule is "a `data` field may not name its carrier", not "`Self` is never
    // a field type". A `behavior` observer typed `Self` is the *corecursive*
    // position — the ν-bound counterpart of `Family` (surface-syntax.md §7) — so
    // rejecting it would break the prelude's own `next: Self`.
    //
    // A `behavior` has no production yet (overview §12.111), so the case cannot be
    // parsed. This pins the *scope* where the rule is implemented: the `data`
    // rejection carries the carve-out in its message, so a later reader cannot
    // "simplify" it back into a universal claim.
    const { message } = diagnosisOf(listWith("Self"))
    assert(
        message.includes("`behavior`"),
        `expected the codata carve-out stated in the message: ${message}`,
    )
})

Deno.test("elaborate: a closed-recursive field leaves a fold unable to recurse", () => {
    // Why the check above is a rejection rather than a warning, stated as
    // behaviour: the same fold over the same shape types two different ways,
    // depending only on whether the recursive field is `Family` or the carrier.
    //
    // The declaration is built through the core's builder rather than parsed,
    // because resolution rejects the closed spelling — the point here is that the
    // *type* it denotes is strictly weaker, so no surface spelling of it could
    // mean the induction.
    const open = DataType.define("OpenList")
        .addVariant(
            new Variant("Nil", []),
            new Variant("Cons", [new Field("head", Any), new Field("rest", Family)]),
        )
        .build()
    const closed = DataType.define("ClosedList")
        .addVariant(
            new Variant("Nil", []),
            new Variant("Cons", [new Field("head", Any), new Field("rest", open)]),
        )
        .build()
    const registry = new TypeRegistry()
    for (const type of [createBoolType(), open, closed]) registry.register(type)
    // The arm returns the recursive field *as the fold's own result*, so only a
    // field that is the induction can have type `Bool`.
    const check = (carrier: string) =>
        typesOf(
            `\\e:${carrier}. fold [${carrier}] e { Nil() -> False(), Cons(head rest) -> rest }`,
            registry,
        ).map(String)

    // `Family` arms at σ, so `rest` is the accumulator and the arm is `Bool`.
    assertEquals(check("OpenList"), ["(OpenList → Bool)"])
    // A closed field is a sub-value, so `rest` is not σ; the arm cannot be `Bool`
    // and the fold's result degrades to `Any` — the loss the surface spelling
    // hides, and the whole reason a field may not name its carrier.
    assertEquals(check("ClosedList"), ["(ClosedList → Any)"])
})

Deno.test("resolve: a contract clause's body is walked", () => {
    // Clause bodies parse but are not otherwise resolved; a constructor in one
    // is still this pass's to resolve.
    assertEquals(
        reasonsOf(`data P
    P1
    fold f
        demands @self -> Ghost

        P1 -> P1
`),
        ["unknown-constructor"],
    )
})

Deno.test("resolve: a `map` transform's body is walked", () => {
    assertEquals(
        reasonsOf(`data P
    P2 x: Any y: Any
    map m
        x :x -> Ghost
`),
        ["unknown-constructor"],
    )
})

Deno.test("resolve: a constructor in any expression position is walked", () => {
    // `binop`, `unary`, a call's receiver, a call's part, and parentheses — a
    // constructor can appear anywhere an expression can. Each body names one
    // undeclared constructor, so each yields exactly one diagnostic.
    for (
        const body of [
            "(Ghost add P1)",
            "Ghost negate",
            "Ghost add: P1",
            "((Ghost))",
        ]
    ) {
        assertEquals(reasonsOf(withBody(body)), ["unknown-constructor"], body)
    }
})

Deno.test("resolve: a well-formed construction still reports nothing", () => {
    // The no-false-positive half: a correctly qualified or unambiguous
    // construction, a reordered one, and an arm binding that happens to share a
    // variant's name.
    assertEquals(reasonsOf(withBody("(P2 x: P1 y: P1)")), [])
    assertEquals(reasonsOf(withBody("(P2 y: P1 x: P1)")), [])
    assertEquals(reasonsOf(withBody("P P2 y: P1 x: P1")), [])
    assertEquals(reasonsOf(withBody("P1")), [])
})

// ── Declaration independence ────────────────────────────────────────────────

Deno.test("elaborate: a type may refer to a type declared after it", () => {
    // The surface has no declaration ordering rule, so resolution is
    // whole-program and elaboration builds every declaration in one group.
    const { types } = pipeline(`data Uses
    Wrap inner: Later
data Later
    Done
`)
    assertEquals(types.map((t) => t.name), ["Uses", "Later"])
    assertEquals(types[0]?.findVariant("Wrap")?.fields[0]?.name, "inner")
})

// ── Elaboration has a verdict ───────────────────────────────────────────────
//
// The pipeline's contract is "elaborate, then the core checks"
// (`elaboration.md` §1.2). These tests assert the second half happens *inside*
// elaboration: an operation whose definition does not type as its declared
// signature is reported, and never enters `Ω`.

/** Run the pipeline and return the elaboration verdict — no throwing. */
function elaborateVerdictOf(source: string) {
    const program = new SurfaceParse().parseProgram(source)
    if (program === undefined) throw new Error(`did not parse:\n${source}`)
    return elaborateProgram(program)
}

Deno.test("elaborate: a fold whose body does not produce its declared `out:` is rejected", () => {
    // The signature comes from the spec (`out: B`) and the definition from the
    // arms, so the two can describe different operations. The emitted text
    // type-checks on its own — an `Any`-valued arm makes the fold `Any` — which
    // is why only a verdict comparing the definition against the *declared*
    // signature catches it.
    const result = elaborateVerdictOf(`data N
    Z
data B
    T
data Holder
    H
    fold pick <in: B, out: B>
        H :other -> other
`)
    assertEquals(result.ok, false)
    assertEquals(result.errors.map((e) => e.reason), ["not-well-formed"])
    assertEquals(result.errors[0]?.operation, "pick")
    // The message names the disagreement, or the author cannot tell what to fix.
    assert(result.errors[0]?.message.includes("B"), result.errors[0]?.message)
})

Deno.test("elaborate: a rejected operation never enters `Ω`", () => {
    // The property that matters: `ElaborationResult.operations` and the `Ω`
    // entry are the same judgement, so a caller cannot install what was
    // reported. A rejected operation is *absent*, not an unchecked entry.
    const result = elaborateVerdictOf(`data B
    T
data Holder
    H
    fold pick <in: B, out: B>
        H :other -> other
`)
    assertEquals(result.opRegistry.unique("pick"), undefined)
    assertEquals(result.operations.length, 0)
    // The types are still published — the failure is per-operation.
    assertEquals(result.registry.lookup("Holder"), result.types.find((t) => t.name === "Holder"))
})

Deno.test("elaborate: a well-formed fold enters `Ω`", () => {
    const result = elaborateVerdictOf(STACK_TOP)
    assertEquals(result.ok, true)
    assertEquals(result.errors, [])
    const sealed = result.opRegistry.unique("top")
    assert(sealed !== undefined)
    assertEquals(sealed.name, "top")
    assertEquals(sealed.definition, result.operations[0]?.definition)
})

Deno.test("elaborate: the verdict is per-operation, not per-program", () => {
    // One bad declaration must not make its siblings unusable: the good fold
    // elaborates and installs, the bad one is named in `errors`. `bad` returns
    // `Holder` where `B` is declared — a mismatch the carrier-seeded σ can
    // neither mask nor manufacture.
    const result = elaborateVerdictOf(`data B
    T
data Holder
    H
    fold good <out: Self>
        H -> H
    fold bad <out: B>
        H -> H
`)
    assertEquals(result.ok, false)
    assertEquals(result.errors.map((e) => e.operation), ["bad"])
    assertEquals(result.operations.map((o) => o.name), ["good"])
    assert(result.opRegistry.unique("good") !== undefined)
    assertEquals(result.opRegistry.unique("bad"), undefined)
})

Deno.test("elaborate: an operation the core cannot install is `not-well-formed`", () => {
    // A **self-call** names an operation from inside its own body, which `Ω`'s
    // acyclicity rule rejects — an operation may only reference operations
    // declared before it. The failure surfaces against the operation rather
    // than being emitted as text that no consumer could install. Structural
    // recursion is a different shape: it never names itself, so it installs.
    const result = elaborateVerdictOf(`data Stack
    Empty
    Cons value: Any rest: Family
    fold size <out: Any>
        Empty -> Empty
        Cons :v :r -> (r size)
`)
    assertEquals(result.errors.map((e) => e.reason), ["not-well-formed"])
    assertEquals(result.errors[0]?.operation, "size")
})

// ── Contract clauses ────────────────────────────────────────────────────────

/**
 * A clause-bearing fold, and the same fold without one.
 *
 * The clause's body is `Zero`, which is not even a predicate — nothing type-checks
 * it. That is the point: the clause is not weakened or optimised away, it never
 * reaches the emitted term, so a `demands` clause that is false, true, or
 * ill-typed all elaborate the same way.
 */
const CLAUSED_SIZE = `data Nat
    Zero
    Succ pred: Family
    fold size <out: Nat>
        demands @self -> Zero

        Zero -> Zero
        Succ :pred -> Succ pred: pred
`

const UNCLAUSED_SIZE = `data Nat
    Zero
    Succ pred: Family
    fold size <out: Nat>
        Zero -> Zero
        Succ :pred -> Succ pred: pred
`

Deno.test("elaborate: a contract clause is reported, not silently dropped", () => {
    const result = pipeline(CLAUSED_SIZE)
    assertEquals(result.ok, false)
    assertEquals(result.errors.map((e) => e.reason), ["unevaluated-contract"])
    assertEquals(result.errors[0]?.operation, "size")
    // The message says the clause guards nothing and why, or the author cannot
    // tell whether their clause is wrong or simply unimplemented.
    assert(result.errors[0]?.message.includes("contract elaboration"), result.errors[0]?.message)
})

Deno.test("elaborate: the same fold without a clause is unaffected", () => {
    // The control for the test above: the rejection is the clause's presence,
    // not the fold's shape.
    const result = pipeline(UNCLAUSED_SIZE)
    assertEquals(result.ok, true)
    assertEquals(result.errors, [])
    assertEquals(result.opRegistry.unique("size") !== undefined, true)
})

Deno.test("elaborate: a clause-bearing operation still installs in `Ω`", () => {
    // Withholding it would make every later body that calls `size` fail as an
    // undeclared operation, blaming the wrong declaration for its absence.
    const result = pipeline(CLAUSED_SIZE)
    assertEquals(result.operations.length, 1)
    assertEquals(result.opRegistry.unique("size") !== undefined, true)
})

Deno.test("elaborate: a clause adds nothing to the emitted definition", () => {
    // The claim the rejection rests on: the two definitions are byte-identical,
    // so there is no half-applied contract to reason about.
    const claused = pipeline(CLAUSED_SIZE).operations[0]?.definition
    const plain = pipeline(UNCLAUSED_SIZE).operations[0]?.definition
    assertEquals(claused, plain)
})

Deno.test("elaborate: the clause's body is not type-checked as a predicate", () => {
    // `Zero` is a `Nat`, and a `demands` body must be `Bool`-valued. Nothing
    // notices — which is why accepting the clause would be accepting a claim
    // the language never checks (`overview.md` §12.98). Pinned so that
    // elaboration's arrival changes this test rather than quietly adding a check
    // nobody promised.
    const result = pipeline(CLAUSED_SIZE)
    assertEquals(result.errors.map((e) => e.reason), ["unevaluated-contract"])
})

const CLAUSED_MAP = `data Bump
    Bump value: Any
    map bump <out: Bump, in: Any>
        demands @self @in -> self

        value :v -> v
`

const UNCLAUSED_MAP = `data Bump
    Bump value: Any
    map bump <out: Bump, in: Any>
        value :v -> v
`

Deno.test("elaborate: a map's clause is reported, not silently dropped", () => {
    // A map is an operation, so a clause on one is the same accept-then-drop
    // shape a fold's clause had. Reporting it is what makes the rejection one
    // rule rather than two.
    const result = pipeline(CLAUSED_MAP)
    assertEquals(result.ok, false)
    assertEquals(result.errors.map((e) => e.reason), ["unevaluated-contract"])
    assertEquals(result.errors[0]?.operation, "bump")
})

Deno.test("elaborate: the same map without a clause is unaffected", () => {
    const result = pipeline(UNCLAUSED_MAP)
    assertEquals(result.ok, true)
    assertEquals(result.errors, [])
    assertEquals(result.opRegistry.unique("bump") !== undefined, true)
})

Deno.test("elaborate: a clause-bearing map still installs in `Ω`", () => {
    const result = pipeline(CLAUSED_MAP)
    assertEquals(result.operations.length, 1)
    assertEquals(result.opRegistry.unique("bump") !== undefined, true)
})

Deno.test("elaborate: a map's clause adds nothing to the emitted definition", () => {
    // The claim the rejection rests on, for a map as for a fold: the two
    // definitions are byte-identical, so there is no half-applied contract.
    const claused = pipeline(CLAUSED_MAP).operations[0]?.definition
    const plain = pipeline(UNCLAUSED_MAP).operations[0]?.definition
    assertEquals(claused, plain)
})

// ── AST shape ───────────────────────────────────────────────────────────────

Deno.test("pipeline: the AST is what the passes consume, not the token tree", () => {
    const program = new SurfaceParse().parseProgram(STACK)!
    const decl = program.declarations[0] as DataDecl
    // One declaration, two variants — the AST sees each production exactly once,
    // unlike the `DerivationTree`, whose repeated productions nest.
    assertEquals(decl.items.filter((i) => i.kind === "variantDecl").length, 2)
})

Deno.test("pipeline: `parseToTree` still yields trees for diagnostics and unparsing", () => {
    const { trees } = new SurfaceParse().parseToTree(STACK)
    assert(trees.length >= 1)
    assertEquals(trees[0]?.source, STACK)
})

// ── A fold whose result is not its carrier ──────────────────────────────────
//
// The capture parse that locates an arm's body span is a scan, not the fold's
// typing judgement: `evalFoldFixpoint` re-parses the body under the real σ. A
// scan that binds a recursive `Family` field to the CARRIER decides the question
// anyway — a body reading that field under any other σ is rejected before the
// fixpoint runs, so a fold into a non-carrier type cannot be stated from source.

const SIZE_LIST = `data Nat
    Zero
    Succ pred: Family

data List
    Nil
    Cons head: Nat rest: Family

    fold size <out: Nat>
        Nil -> Zero
        Cons :head :rest -> Succ pred: rest
`

Deno.test("elaborate: a fold whose result is not its carrier installs", () => {
    // `rest` holds the folded sub-list — a Nat under the fold's σ — so
    // `Succ pred: rest` is well typed. The scan must reach that verdict without
    // deciding it: the emitted text and the declared signature are what agree.
    const result = pipeline(SIZE_LIST)
    assertEquals(result.operations.length, 1)
    assertEquals(result.opRegistry.unique("size")?.resultType.toString(), "Nat")
    assertEquals(
        result.operations[0]?.definition,
        "\\e:List. fold [List] e { Nil() -> #Nat Zero(), Cons(head rest) -> #Nat Succ(rest) }",
    )
})

Deno.test("elaborate: a non-carrier size computes by structural recursion", () => {
    // The end-to-end property: not "the emission is the right string" but the
    // operation type-checks and evaluates at each size. The recursion is the
    // fold's own induction — no arm names `size`.
    const { registry, opRegistry } = pipeline(SIZE_LIST)

    /** A `Nat` value read back as its unary magnitude. */
    const magnitude = (value: unknown): number => {
        if (!(value instanceof VariantVal)) throw new Error("not a variant")
        return value.variantName === "Zero" ? 0 : 1 + magnitude([...value.fields.values()][0])
    }
    const size = (term: string) => {
        const [value] = [
            ...new LCEval().setRegistry(registry).setOpRegistry(opRegistry)
                .parseWith(term, new ValueEnv()),
        ]
        return value === undefined ? undefined : magnitude(value)
    }

    assertEquals(size("#size(Nil())"), 0)
    assertEquals(size("#size(Cons(Zero(), Nil()))"), 1)
    assertEquals(size("#size(Cons(Zero(), Cons(Zero(), Nil())))"), 2)
})

// ── Paramorphism (`<para>`) ─────────────────────────────────────────────────
//
// A `<para>` fold's handler sees the **raw** subterm beside the folded one, and
// `@old rest` is the only surface spelling for it (`surface-grammar.md` §2.9).
// `lc.md` §5.2 makes a `Family` binding the folded result, so the raw subterm is
// not reachable as the binding itself — the fold's σ becomes a pair
// (`elaboration.md` §4.1), and the emitted definition is that pair fold projected
// to its first component.

const PARA_STACK = `data Nat
    Zero
    Succ pred: Family

data Stack
    Empty
    Push value: Nat rest: Family

    fold tail <para, out: Stack>
        Empty -> Empty
        Push :value :rest @old -> @old rest
`

Deno.test("elaborate: a paramorphism installs and names its pair", () => {
    const result = pipeline(PARA_STACK)
    assertEquals(result.operations.length, 1)
    assertEquals(result.opRegistry.unique("tail")?.resultType.toString(), "Stack")
    // The emitted definition is the pair fold projected to `res`, and its σ is
    // the minted pair — not `Stack`. Naming the pair in the assertion is what
    // distinguishes "the encoding ran" from "the fold emitted unchanged".
    const definition = result.operations[0]?.definition ?? ""
    assert(
        definition.includes("Para_tail_Stack"),
        `expected the minted pair in the emission, got: ${definition}`,
    )
    assert(
        definition.includes("MkPara("),
        `expected arms wrapped in the pair, got: ${definition}`,
    )
})

Deno.test("elaborate: `@old f` denotes the RAW subterm, not the folded one", () => {
    // The load-bearing assertion. `rest` holds the folded sub-stack — which for
    // a fold into `Stack` is the folded remainder — while `@old rest` is the
    // subterm itself. `tail` returns the latter, so popping `[1, 2]` must yield
    // `[2]`: the whole tail, not the fold of it. Asserting the VALUE is what
    // distinguishes a working paramorphism from a definition that merely
    // installed.
    const { registry, opRegistry } = pipeline(PARA_STACK)
    const pop = (term: string) => {
        const [value] = [
            ...new LCEval().setRegistry(registry).setOpRegistry(opRegistry)
                .parseWith(term, new ValueEnv()),
        ]
        if (!(value instanceof VariantVal)) throw new Error("not a variant")
        return value.renderSource()
    }
    assertEquals(pop("#tail(Empty())"), "Empty()")
    // A one-element stack's raw tail is empty.
    assertEquals(pop("#tail(Push(Succ(Zero()), Empty()))"), "Empty()")
    // Two elements: the tail is the SECOND element, still in a stack.
    assertEquals(
        pop("#tail(Push(Succ(Zero()), Push(Succ(Succ(Zero())), Empty())))"),
        "Push(Succ(Succ(Zero())), Empty())",
    )
    assertEquals(
        pop(
            "#tail(Push(Succ(Zero()), Push(Succ(Succ(Zero())), Push(Succ(Succ(Succ(Zero()))), Empty()))))",
        ),
        "Push(Succ(Succ(Zero())), Push(Succ(Succ(Succ(Zero()))), Empty()))",
    )
})

Deno.test("elaborate: a `<para>` fold that never reads `@old` is unaffected", () => {
    // A `<para>` key on a fold whose arms ignore the raw subterm must emit the
    // plain fold: the key buys an option, and using it changes σ for nothing.
    const source = `data Nat
    Zero
    Succ pred: Family

data Stack
    Empty
    Push value: Nat rest: Family

    fold count <para, out: Nat>
        Empty -> Zero
        Push :value :rest -> Succ pred: rest
`
    const result = pipeline(source)
    assertEquals(
        result.operations[0]?.definition,
        "\\e:Stack. fold [Stack] e { Empty() -> #Nat Zero(), Push(value rest) -> #Nat Succ(rest) }",
    )
})

Deno.test("elaborate: `<histo>` is accepted until `@prev` is read", () => {
    // The symmetry rule: a scheme key buys an option, and the option costs
    // nothing until the read is used. A `<histo>` fold whose arms ignore
    // `@prev` is therefore an ordinary fold, exactly as a `<para>` fold that
    // ignores `@old` is.
    const source = `data Nat
    Zero
    Succ pred: Family

data Stack
    Empty
    Push value: Nat rest: Family

    fold count <histo, out: Nat>
        Empty -> Zero
        Push :value :rest -> Succ pred: rest
`
    const result = pipeline(source)
    assertEquals(
        result.operations[0]?.definition,
        "\\e:Stack. fold [Stack] e { Empty() -> #Nat Zero(), Push(value rest) -> #Nat Succ(rest) }",
    )
})

Deno.test("elaborate: `<histo>` is reported once `@prev` is read", () => {
    // Reading `@prev` is what makes σ a history stream, and the stream's base
    // case is unstated (`elaboration.md` §4.2), so there is no encoding to emit.
    // The reason names the key rather than the arm, because it is the
    // declaration that has no encoding.
    const source = `data Nat
    Zero
    Succ pred: Family

data Stack
    Empty
    Push value: Nat rest: Family

    fold count <histo, out: Nat>
        Empty -> Zero
        Push :value :rest @prev -> @prev rest
`
    assertEquals(resolveProgram(new SurfaceParse().parseProgram(source)!).ok, true)
    const result = elaborateProgram(new SurfaceParse().parseProgram(source)!)
    assert(
        result.errors.some((e) => e.message.includes("<histo>")),
        JSON.stringify(result.errors.map((e) => e.message)),
    )
})

const ZYG_STACK = `data Nat
    Zero
    Succ pred: Family

data Stack
    Empty
    Push value: Nat rest: Family

    fold depth <out: Nat>
        Empty -> Zero
        Push :value :rest -> Succ pred: rest

    fold tailDepth <aux: #depth, out: Nat>
        Empty -> Zero
        Push :value :rest @aux -> @aux depth
`

Deno.test("elaborate: a zygomorphism's `@aux d` folds the raw subterm", () => {
    // `@aux depth` denotes `depth` applied to the arm's recursive subterm, which
    // is the pair's `raw` component — so the emission applies the companion to
    // the same projection `@old` reads (`elaboration.md` §4.3). Asserting the
    // companion's application is what distinguishes "encoded" from "the read
    // was emitted verbatim", which the core cannot parse.
    const result = pipeline(ZYG_STACK)
    assertEquals(result.ok, true, JSON.stringify(result.errors.map((e) => e.message)))
    const definition = result.operations.find((op) => op.name === "tailDepth")?.definition ?? ""
    assert(
        definition.includes("#depth(("),
        `expected the companion applied to the raw projection, got: ${definition}`,
    )
    assertEquals(result.opRegistry.unique("tailDepth")?.resultType.toString(), "Nat")
})

Deno.test("elaborate: a zygomorphism computes, and reads the AUXILIARY result", () => {
    // The discriminating case. `tailDepth([a, b, c])` is `depth([b, c])` = 2. A
    // swapped projection (reading `res` instead of `raw`, or the primary fold's
    // result instead of the companion's) cannot produce 2: `res` at the top is
    // the fold's own result and the recursion would not terminate on the tail.
    const { registry, opRegistry } = pipeline(ZYG_STACK)
    const magnitude = (value: unknown): number => {
        if (!(value instanceof VariantVal)) throw new Error("not a variant")
        return value.variantName === "Zero" ? 0 : 1 + magnitude([...value.fields.values()][0])
    }
    const tailDepth = (term: string) => {
        const [value] = [
            ...new LCEval().setRegistry(registry).setOpRegistry(opRegistry)
                .parseWith(term, new ValueEnv()),
        ]
        return value === undefined ? undefined : magnitude(value)
    }
    assertEquals(tailDepth("#tailDepth(Empty())"), 0)
    assertEquals(tailDepth("#tailDepth(Push(Zero(), Empty()))"), 0)
    assertEquals(tailDepth("#tailDepth(Push(Zero(), Push(Zero(), Empty())))"), 1)
    assertEquals(
        tailDepth("#tailDepth(Push(Zero(), Push(Zero(), Push(Zero(), Empty()))))"),
        2,
    )
})

Deno.test("elaborate: a zygomorphism's wrong arm is named, not hidden by its pair", () => {
    // The per-arm check renders the arm through the same context the emission
    // uses, so `@aux d` is the companion application there too. Without that,
    // the read would render as a bare name, the body would fail to type, and
    // the check would decline rather than name the arm that disagreed.
    const source = ZYG_STACK.replace(
        "Push :value :rest @aux -> @aux depth",
        "Push :value :rest @aux -> Empty",
    )
    const result = elaborateProgram(new SurfaceParse().parseProgram(source)!)
    const named = result.errors.find((e) => e.message.includes('arm for "Push"'))
    assert(named !== undefined, JSON.stringify(result.errors.map((e) => e.message)))
    assert(named.message.includes("Stack"), named.message)
})

Deno.test("elaborate: a zygomorphism adds no operation to `Ω`", () => {
    // The projections are lambdas, exactly as a paramorphism's are — so a
    // zygomorphism occupies one `Ω` entry (itself) and no more.
    const { operations } = pipeline(ZYG_STACK)
    assertEquals(operations.map((op) => op.name).sort(), ["depth", "tailDepth"])
})

Deno.test("elaborate: `@aux` on an arm with two recursive fields is rejected", () => {
    // The operand names the companion, so nothing in the read can say which of
    // two recursive fields the companion is taken of (`elaboration.md` §4.3).
    // Picking one would give an answer no diagnostic could see, so the arm is a
    // declaration error instead.
    const source = `data Nat
    Zero
    Succ pred: Family

data Tree
    Leaf
    Node left: Family right: Family

    fold depth <out: Nat>
        Leaf -> Zero
        Node :left :right -> Succ pred: left

    fold bad <aux: #depth, out: Nat>
        Leaf -> Zero
        Node :left :right @aux -> @aux depth
`
    const program = new SurfaceParse().parseProgram(source)!
    assertEquals(resolveProgram(program).ok, true)
    const result = elaborateProgram(program)
    assertEquals(result.ok, false)
    assert(
        result.errors.some((e) => e.message.includes("more than one recursive field")),
        JSON.stringify(result.errors.map((e) => e.message)),
    )
})

Deno.test("elaborate: `<aux: …>` with no `@aux` read is an ordinary fold", () => {
    // The key buys an option; an unused option must not change σ.
    const source = ZYG_STACK.replace(
        "Push :value :rest @aux -> @aux depth",
        "Push :value :rest -> Succ pred: rest",
    )
    const result = pipeline(source)
    assertEquals(result.ok, true, JSON.stringify(result.errors.map((e) => e.message)))
    const definition = result.operations.find((op) => op.name === "tailDepth")?.definition ?? ""
    assertEquals(definition.includes("MkPara"), false, definition)
})

Deno.test("elaborate: `@old` on a non-recursive field is that field's value", () => {
    // A fold substitutes σ only for the recursive positions (`lc.md` §5.2), so a
    // non-recursive binder already holds what `@old` names — projecting the
    // pair's `raw` component out of it would be a type error. `peek` returns
    // the arm's `Nat` field through `@old`, so the value must be that field.
    const source = `data Nat
    Zero
    Succ pred: Family

data Box
    MkBox val: Nat payload: Family

    fold peek <para, out: Nat>
        MkBox :val :payload @old -> @old val
`
    const { registry, opRegistry } = pipeline(source)
    const [value] = [
        ...new LCEval().setRegistry(registry).setOpRegistry(opRegistry)
            .parseWith("#peek(MkBox(Succ(Zero()), MkBox(Zero(), Zero())))", new ValueEnv()),
    ]
    if (!(value instanceof VariantVal)) throw new Error("not a variant")
    assertEquals(value.variantName, "Succ")
})

Deno.test("elaborate: a minted pair's name may not shadow a declaration", () => {
    // The pair is minted into the author's type namespace, and registration is
    // final, so a program declaring the derived name must be told rather than
    // have `elaborateProgram` throw out of the pass that reports.
    const source = `data Nat
    Zero
    Succ pred: Family

data Para_pop_Stack
    Marker

data Stack
    Empty
    Push value: Nat rest: Family

    fold pop <para, out: Stack>
        Empty -> Empty
        Push :value :rest @old -> @old rest
`
    assertEquals(resolveProgram(new SurfaceParse().parseProgram(source)!).ok, true)
    const result = elaborateProgram(new SurfaceParse().parseProgram(source)!)
    assertEquals(result.ok, false)
    assert(
        result.errors.some((e) => e.message.includes("Para_pop_Stack")),
        JSON.stringify(result.errors.map((e) => e.message)),
    )
})

Deno.test("elaborate: a paramorphism's wrong arm is named, not hidden by its pair", () => {
    // The per-arm check types an arm's body over σ, and a paramorphism's σ is the
    // PAIR — so a recursive binder must be annotated with the pair for the body
    // to type at all. Annotating it with the result instead makes `@old rest` a
    // projection of a non-pair, the arm cannot be typed, the check declines, and
    // the disagreement surfaces as one whole-definition `not-well-formed` naming
    // neither the arm nor the type.
    const source = `data Nat
    Zero
    Succ pred: Family

data Stack
    Empty
    Push value: Nat rest: Family

    fold count <para, out: Nat>
        Empty -> Zero
        Push :value :rest @old -> @old rest
`
    assertEquals(resolveProgram(new SurfaceParse().parseProgram(source)!).ok, true)
    const result = elaborateProgram(new SurfaceParse().parseProgram(source)!)
    assert(
        result.errors.some((e) =>
            e.message.includes(
                `the arm for "Push" returns Stack, which is not <: the declared \`out: Nat\``,
            )
        ),
        JSON.stringify(result.errors.map((e) => e.message)),
    )
})

Deno.test("elaborate: a `<para>` fold that reads `@old` must declare `out:`", () => {
    // The pair's `res` slot is typed at the fold's result, and an omitted
    // `out:` is inferred from the emitted term — so the pair would have to exist
    // before the inference that types its own slot. Requiring the declaration is
    // what breaks the cycle.
    const source = PARA_STACK.replace("<para, out: Stack>", "<para>")
    const result = elaborateProgram(new SurfaceParse().parseProgram(source)!)
    assertEquals(result.ok, false)
    assert(
        result.errors.some((e) => e.message.includes("Declare `out:`")),
        JSON.stringify(result.errors.map((e) => e.message)),
    )
})

// ── Operation application ───────────────────────────────────────────────────
//
// A unary send is the surface's application form (`surface-syntax.md` §2.3):
// `recv name` eliminates its receiver and applies the operation to it, so a
// send inside a body is how one declared operation is used from another. The
// emitted text is the core's sigilled application, `#name(arg)`.

const APPLY = `data Nat
    Zero
    Succ pred: Family

data List
    Nil
    Cons head: Nat rest: Family

    fold size <out: Nat>
        Nil -> Zero
        Cons :head :rest -> Succ pred: rest

data Box
    B inner: List

    fold sizeOf <out: Nat>
        B :inner -> inner size
`

Deno.test("elaborate: a unary send applies the named operation to its receiver", () => {
    // `inner size` is an application, not a field read: `size` is a declared
    // operation taking the receiver as its carrier argument. The sent name is
    // rendered with the operation sigil, which is what makes it a core
    // application rather than a bare identifier.
    const { operations } = pipeline(APPLY)
    const sizeOf = operations.find((op) => op.name === "sizeOf")
    assertEquals(sizeOf?.definition, "\\e:Box. fold [Box] e { B(inner) -> #size(inner) }")
})

Deno.test("elaborate: an operation applied from a body types and computes", () => {
    // The end-to-end property. Both operations install, and the outer one's
    // result is the inner one's on the field — so the send reached the core as
    // an application and ran.
    const { operations, registry, opRegistry } = pipeline(APPLY)
    assertEquals(operations.map((op) => op.name).sort(), ["size", "sizeOf"])

    /** A `Nat` value read back as its unary magnitude. */
    const magnitude = (value: unknown): number => {
        if (!(value instanceof VariantVal)) throw new Error("not a variant")
        return value.variantName === "Zero" ? 0 : 1 + magnitude([...value.fields.values()][0])
    }
    const sizeOf = (term: string) => {
        const [value] = [
            ...new LCEval().setRegistry(registry).setOpRegistry(opRegistry)
                .parseWith(term, new ValueEnv()),
        ]
        return value === undefined ? undefined : magnitude(value)
    }

    assertEquals(sizeOf("#sizeOf(B(Nil()))"), 0)
    assertEquals(sizeOf("#sizeOf(B(Cons(Zero(), Nil())))"), 1)
    assertEquals(sizeOf("#sizeOf(B(Cons(Zero(), Cons(Zero(), Nil()))))"), 2)
})

// ── Structural recursion ────────────────────────────────────────────────────
//
// A data fold is bottom-up (`lc.md` §5.2): a recursive `Family` field arrives at
// its arm already folded to the fold's result, so an arm that rebuilds a
// constructor around it recurses without naming the operation. That is the only
// recursion spelling the surface has — a self-call is the one `Ω`'s acyclicity
// rule rejects.

const PRELUDE_ADD = `data Nat
    Zero
    Succ pred: Family

    fold add <in: Self, out: Self>
        Zero @in -> @in
        Succ :pred @in -> Succ pred: pred
`

Deno.test("elaborate: structural recursion installs without a self-call", () => {
    // `Succ pred: pred` rebuilds around the field, which holds the folded
    // predecessor — a Nat, which is the fold's σ. Nothing in the arm names
    // `add`, so the acyclicity rule has nothing to reject.
    const result = pipeline(PRELUDE_ADD)
    assertEquals(result.operations.map((op) => op.name), ["add"])
    assertEquals(
        result.operations[0]?.definition,
        "\\e:Nat. \\in_:Nat. fold [Nat] e { Zero() -> in_, Succ(pred) -> #Nat Succ(pred) }",
    )
    assert(result.opRegistry.unique("add") !== undefined)
})

Deno.test("elaborate: a structurally recursive operation computes its sum", () => {
    // The semantic property, not just the emission: `add` is addition. A
    // definition that dropped the recursive field would install and type and
    // still be wrong, so the assertion is on the value.
    const { operations, registry, opRegistry } = pipeline(PRELUDE_ADD)

    /** A `Nat` value read back as its unary magnitude. */
    const magnitude = (value: unknown): number => {
        if (!(value instanceof VariantVal)) throw new Error("not a variant")
        return value.variantName === "Zero" ? 0 : 1 + magnitude([...value.fields.values()][0])
    }
    const add = (left: number, right: number) => {
        const numeral = (n: number): string => n === 0 ? "Zero()" : `Succ(${numeral(n - 1)})`
        const [value] = [
            ...new LCEval().setRegistry(registry).setOpRegistry(opRegistry)
                .parseWith(`#add(${numeral(left)}, ${numeral(right)})`, new ValueEnv()),
        ]
        return value === undefined ? undefined : magnitude(value)
    }

    assertEquals(operations.length, 1)
    assertEquals(add(0, 0), 0)
    assertEquals(add(0, 1), 1)
    assertEquals(add(1, 1), 2)
    assertEquals(add(2, 3), 5)
})

// ── Operation identity: Ω is keyed by (owner, name) ──────────────────────

/** Two types, each declaring a well-typed `size`, both computing. */
const TWO_OWNERS = `data Nat
    Zero
    Succ pred: Family

    fold size <out: Nat>
        Zero -> Zero
        Succ :pred -> Succ pred: pred

data Tree
    Leaf
    Node left: Family right: Family

    fold size <out: Nat>
        Leaf -> Zero
        Node :left :right -> Succ pred: left
`

Deno.test("identity: two types may each declare `size`, and both install", () => {
    // The finding this replaces: the second declaration was rejected with
    // "operation is already declared in Ω" while resolution said the program
    // was fine. Each `size` is over its own carrier, so both are entries.
    const { operations, opRegistry } = pipeline(TWO_OWNERS)

    assertEquals(operations.map((op) => op.name), ["size", "size"])
    assertEquals(opRegistry.ownersOf("size").map((op) => op.owner), ["Nat", "Tree"])
    assertEquals(opRegistry.lookup("Nat", "size")?.resultType.toString(), "Nat")
    assertEquals(opRegistry.lookup("Tree", "size")?.resultType.toString(), "Nat")
})

Deno.test("identity: each owner's operation computes on its own carrier", () => {
    // Installation alone does not distinguish the two — a swapped pair would
    // install just as happily. The assertion is on the value: `Nat`'s `size` is
    // its depth, `Tree`'s counts the left spine.
    const { registry, opRegistry } = pipeline(TWO_OWNERS)

    const sizeOf = (term: string): number | undefined => {
        const forest = [
            ...new LCEval().setRegistry(registry).setOpRegistry(opRegistry)
                .parseWith(term, new ValueEnv()),
        ]
        if (forest.length !== 1) return undefined
        const magnitude = (value: unknown): number => {
            if (!(value instanceof VariantVal)) throw new Error("not a variant")
            return value.variantName === "Zero" ? 0 : 1 + magnitude([...value.fields.values()][0])
        }
        return magnitude(forest[0])
    }

    assertEquals(sizeOf("#size(Succ(Succ(Zero())))"), 2)
    // One `Node` layer plus its left child, which is a `Leaf`.
    assertEquals(sizeOf("#size(Node(Leaf(), Leaf()))"), 1)
})

Deno.test("identity: a duplicate within one owner is rejected, naming the owner", () => {
    // The other half of the rule: two owners may share a name, one owner may
    // not declare it twice, and the message says which owner.
    const { ok, errors } = pipeline(`data Nat
    Zero
    Succ pred: Family

    fold size <out: Nat>
        Zero -> Zero
        Succ :pred -> Succ pred: pred

    fold size <out: Nat>
        Zero -> Zero
        Succ :pred -> Succ pred: pred
`)
    assertEquals(ok, false)
    assert(
        errors.some((e) => e.message?.includes(`already declared on "Nat"`) === true),
        `expected the owner to be named, got: ${errors.map((e) => e.message).join(" | ")}`,
    )
})

// ── A qualified construction names its carrier ─────────────────────────────
//
// Two types declare one variant name with the SAME field names in OPPOSITE
// order. Both are arity 2 over `Nat`, so the subtype relation cannot tell them
// apart and a name-keyed lookup answers with whichever registered last. Only the
// qualifier says which type the author meant, and only that type's field order
// decides which argument fills which slot.

/** `A` declares `(x, y)`; `B` declares `(y, x)`. The source names `A`. */
const TWO_WRAPS = (first: "A" | "B") => {
    const a = `data A
    Wrap x: Nat y: Nat
`
    const b = `data B
    Wrap y: Nat x: Nat
`
    return `data Nat
    Zero
    Succ pred: Family
${first === "A" ? a + b : b + a}
data Box
    Box1 b: B
    fold mkA <out: A>
        Box1 :b -> A Wrap y: (Succ pred: Zero) x: Zero
`
}

/** A `Nat`'s magnitude, read off the value the pipeline produced. */
function natMagnitude(value: unknown): number {
    if (!(value instanceof VariantVal)) throw new Error("not a variant")
    return value.variantName === "Zero" ? 0 : 1 + natMagnitude([...value.fields.values()][0])
}

Deno.test("elaborate: a qualified construction names its carrier in the core text", () => {
    const { operations } = pipeline(TWO_WRAPS("A"))
    // `#A Wrap(…)` — the qualifier is part of the emitted term. A bare
    // `Wrap(…)` would let the core answer with whichever type registered last.
    assert(
        operations[0]?.definition.includes("#A Wrap(") === true,
        operations[0]?.definition,
    )
})

Deno.test("elaborate: a qualified construction's field order is the NAMED type's", () => {
    // `A` declares `(x, y)`, so the emitted arguments are `x` then `y`:
    // x = Zero, y = Succ(Zero). `B` declares the opposite, and reading its order
    // here would swap the two — the transposition this form exists to prevent.
    for (const first of ["A", "B"] as const) {
        const { operations } = pipeline(TWO_WRAPS(first))
        assert(
            operations[0]?.definition.includes(
                "#A Wrap(#Nat Zero(), (#Nat Succ(#Nat Zero())))",
            ) === true,
            `${first} published first: ${operations[0]?.definition}`,
        )
    }
})

Deno.test("elaborate: a qualified construction produces the NAMED carrier's value", () => {
    // The end-to-end assertion: the value's carrier and both slots. A test that
    // only asserts `ok` passes on a silent transposition.
    for (const first of ["A", "B"] as const) {
        const { registry, opRegistry } = pipeline(TWO_WRAPS(first))
        const forest = [
            ...new LCEval().setRegistry(registry).setOpRegistry(opRegistry)
                .parseWith("#mkA(Box1(#B Wrap(Zero(), Zero())))", new ValueEnv()),
        ]
        assertEquals(forest.length, 1, `${first} published first`)
        const value = forest[0]
        assert(value instanceof VariantVal, `${first} published first: not a variant`)
        assertEquals(value.dataType.name, "A", `${first} published first: carrier`)
        assertEquals(natMagnitude(value.fields.get("x")), 0, `${first}: x`)
        assertEquals(natMagnitude(value.fields.get("y")), 1, `${first}: y`)
    }
})

// ── A bare construction takes its carrier from the emitting declaration ─────
//
// A parent and a child that both declare one variant name are ONE constructor to
// resolution (`allOneLineage`), so a bare construction of that name is legal and
// has two declarers. The carrier is not a free choice: the construction is
// written inside some type's body, and that type is the one the value belongs
// to. Leaving the choice to the core's name-keyed index made the value's
// identity — and, with `out:` omitted, the operation's inferred result type —
// follow declaration order.

/**
 * `List` declares `Pair b a`; child `IntList <: List` declares `Pair a b`; the
 * fold sits in the child. The two field orders are the discriminator: a
 * transposition is visible in the value, not in the type.
 */
const SWAPPED_PAIR = (first: "List" | "IntList") => {
    const list = `data List
    Nil
    Pair b: Nat a: Nat
`
    const intList = `data IntList <: List
    Nil
    Pair a: Nat b: Nat
    fold mk <out: IntList>
        Nil -> Nil
        Pair :a :b -> Pair a: a b: b
`
    return `data Nat
    Zero
    Succ pred: Family
${first === "List" ? list + intList : intList + list}`
}

Deno.test("elaborate: a bare construction in an arm takes the emitting carrier, not the first declarer", () => {
    // `Pair` is declared by both types, so the core's index would answer with
    // whichever registered last. The emitted text must name the fold's carrier
    // instead, and both declaration orders must produce the same term.
    for (const first of ["List", "IntList"] as const) {
        const { operations } = pipeline(SWAPPED_PAIR(first))
        assertEquals(
            operations[0]?.definition,
            "\\e:IntList. fold [IntList] e { Nil() -> #IntList Nil(), " +
                "Pair(a b) -> #IntList Pair(a, b) }",
            `${first} declared first`,
        )
    }
})

Deno.test("elaborate: a bare construction keeps its declaring type's field order in both declaration orders", () => {
    // The value-level proof: `a` and `b` have different field positions in the
    // two types, so reading the order from the wrong declaration transposes
    // them. Both orders must give a = Zero, b = Succ(Zero).
    for (const first of ["List", "IntList"] as const) {
        const { registry, opRegistry } = pipeline(SWAPPED_PAIR(first))
        const forest = [
            ...new LCEval().setRegistry(registry).setOpRegistry(opRegistry)
                .parseWith("#mk(#IntList Pair(Zero(), Succ(Zero())))", new ValueEnv()),
        ]
        assertEquals(forest.length, 1, `${first} declared first`)
        const value = forest[0]
        assert(value instanceof VariantVal, `${first} declared first: not a variant`)
        assertEquals(value.dataType.name, "IntList", `${first} declared first: carrier`)
        assertEquals(natMagnitude(value.fields.get("a")), 0, `${first}: a`)
        assertEquals(natMagnitude(value.fields.get("b")), 1, `${first}: b`)
    }
})

/** The fold is in `List`; `IntList` declares the same variants and registers later. */
const SHARED_WITH_FOLD_IN_PARENT = (first: "List" | "IntList") => {
    const list = `data List
    Nil
    Pair a: Nat b: Nat
    fold mk <out: List>
        Nil -> Nil
        Pair :a :b -> Pair a: a b: b
`
    const intList = `data IntList <: List
    Nil
    Pair a: Nat b: Nat
`
    return `data Nat
    Zero
    Succ pred: Family
${first === "List" ? list + intList : intList + list}`
}

Deno.test("elaborate: a fold on the first-declared carrier evaluates to that carrier", () => {
    // The same construction viewed from the other side: the fold is declared in
    // `List` while `IntList` declares the same names and registers later, so the
    // emitted carrier must be `List` in both declaration orders.
    for (const first of ["List", "IntList"] as const) {
        const { registry, opRegistry } = pipeline(SHARED_WITH_FOLD_IN_PARENT(first))
        const forest = [
            ...new LCEval().setRegistry(registry).setOpRegistry(opRegistry)
                .parseWith("#mk(#List Pair(Zero(), Succ(Zero())))", new ValueEnv()),
        ]
        assertEquals(forest.length, 1, `${first} declared first`)
        const value = forest[0]
        assert(value instanceof VariantVal, `${first} declared first: not a variant`)
        assertEquals(value.dataType.name, "List", `${first} declared first: carrier`)
        assertEquals(natMagnitude(value.fields.get("a")), 0, `${first}: a`)
        assertEquals(natMagnitude(value.fields.get("b")), 1, `${first}: b`)
    }
})

Deno.test("elaborate: an omitted out: infers the same result in both declaration orders", () => {
    // `inferResultType` reads the result off the emitted term, so an
    // order-dependent emission made the INFERRED result type order-dependent
    // too — both variants accepted, with different signatures.
    const source = (first: "List" | "IntList") => {
        const list = `data List
    Nil
    Cons head: Nat rest: Family
    fold pick
        Nil -> Nil
        Cons :head :rest -> rest
`
        const intList = `data IntList <: List
    Nil
`
        return `data Nat
    Zero
    Succ pred: Family
${first === "List" ? list + intList : intList + list}`
    }
    for (const first of ["List", "IntList"] as const) {
        const result = pipeline(source(first))
        assertEquals(
            result.operations[0]?.resultType.toString(),
            "List",
            `${first} declared first`,
        )
    }
})

Deno.test("elaborate: a construction no reachable type declares a carrier for is rejected", () => {
    // The case with no derivable answer: `Box` declares neither name, and two
    // types unrelated to `Box` each declare it. The emitter could pick the first,
    // the last, or the declared `out:` — each guesses which type the author
    // meant, and picking by declaration order is the defect itself.
    const source = `data Nat
    Zero
    Succ pred: Family

data List
    Nil

data IntList <: List
    Nil

data Box
    B
    fold pick <out: List>
        B -> Nil
`
    const program = new SurfaceParse().parseProgram(source)
    assert(program !== undefined, "the program should parse")
    const resolved = resolveProgram(program)
    assert(resolved.ok, formatResolutionErrors(resolved.errors))
    const elaborated = elaborateProgram(program)
    assertEquals(elaborated.ok, false)
    assertEquals(elaborated.operations.length, 0)
    const message = elaborated.errors[0]?.message ?? ""
    assert(
        message.includes("List and IntList") && message.includes("List Nil"),
        `the diagnostic must name both declarers and the remedy: ${message}`,
    )
})

Deno.test("elaborate: an unresolvable construction in a transform body gets the map's own diagnostic", () => {
    // The same ambiguity in a `map`'s transform body. The fold arm's remedy — write
    // the qualifier — does not apply here: a transform's construction produces the
    // field's value, and no qualifier changes the type that field declares. Telling
    // a map author to qualify it would send them after a spelling that cannot fix
    // the map.
    const source = `data Nat
    Zero
    Succ pred: Family

data A
    Only

data B
    Only

data Src
    Pair a: Nat b: Nat
    map mk <out: Dst>
        a :v -> Only

data Dst
    Pair a: Nat b: Nat
`
    const program = new SurfaceParse().parseProgram(source)
    assert(program !== undefined, "the program should parse")
    const elaborated = elaborateProgram(program)
    assertEquals(elaborated.ok, false)
    const message = elaborated.errors[0]?.message ?? ""
    assert(
        message.includes("A and B") && message.includes("transform produces a field's value"),
        `expected the map's diagnostic, not the fold arm's: ${message}`,
    )
})

Deno.test("elaborate: naming the carrier resolves the ambiguity", () => {
    // The remedy the diagnostic suggests has to work, or the rejection is a dead
    // end. `List Nil` is the qualified form; both declaration orders accept it.
    const source = (first: "List" | "IntList") => {
        const list = `data List
    Nil
`
        const intList = `data IntList <: List
    Nil
    fold pick <out: List>
        Nil -> List Nil
`
        return `data Nat
    Zero
    Succ pred: Family
${first === "List" ? list + intList : intList + list}`
    }
    for (const first of ["List", "IntList"] as const) {
        const { operations, registry, opRegistry } = pipeline(source(first))
        assertEquals(operations.length, 1, `${first} declared first`)
        assert(
            operations[0]?.definition.includes("#List Nil()") === true,
            `${first} declared first: ${operations[0]?.definition}`,
        )
        const forest = [
            ...new LCEval().setRegistry(registry).setOpRegistry(opRegistry)
                .parseWith("#pick(#IntList Nil())", new ValueEnv()),
        ]
        assertEquals(forest.length, 1, `${first} declared first`)
        const value = forest[0]
        assert(value instanceof VariantVal, `${first} declared first: not a variant`)
        assertEquals(value.dataType.name, "List", `${first} declared first: carrier`)
    }
})

Deno.test("elaborate: a qualified zero-field reference names its carrier", () => {
    // The same defect in the no-fields arm: `A Only` must not emit `Only()` and
    // let the core pick whichever type registered last.
    const { operations, registry, opRegistry } = pipeline(`data Nat
    Zero
    Succ pred: Family
data B
    Only
data A
    Only
data Box
    Box1 b: B
    fold pick <out: A>
        Box1 :b -> A Only
`)
    assert(
        operations[0]?.definition.includes("#A Only()") === true,
        operations[0]?.definition,
    )
    const forest = [
        ...new LCEval().setRegistry(registry).setOpRegistry(opRegistry)
            .parseWith("#pick(Box1(#B Only()))", new ValueEnv()),
    ]
    assertEquals(forest.length, 1)
    assert(forest[0] instanceof VariantVal)
    assertEquals(forest[0].dataType.name, "A")
})

// ── An operation reference is a name a body can get wrong ────────────────────

/**
 * `Nat` plus two declared operations, so a body can legitimately apply one.
 *
 * `f` deliberately declares no `in:`, which is what makes `in` an error in its
 * arms while it is fine in `g`'s.
 */
const OPERATION_NAMES = `data Nat
    Zero
    Succ pred: Family

    fold size <out: Nat>
        Zero -> Zero
        Succ :pred -> Succ pred: pred

    fold f <out: Nat>
        Zero -> Zero
        Succ :pred -> pred

    fold g <in: Nat, out: Nat>
        Zero -> in
        Succ :pred -> pred
`

Deno.test("resolve: an operation reference names nothing and is reported", () => {
    // The bare form — a lowercase name in primary position. Without the check
    // the name reaches the emitter, and the failure surfaces as one
    // whole-definition type error with no span and no name.
    assertEquals(reasonsOf(withBody("bogus")), ["unknown-operation"])
})

Deno.test("resolve: every operation position is checked", () => {
    // A bare reference, a postfix send, a word infix, and a symbolic infix all
    // put a lowercase name where an operation is required.
    for (
        const body of [
            "bogus",
            "Zero bogus",
            "Zero bogus Zero",
            "Zero + Zero",
        ]
    ) {
        assertEquals(
            reasonsOf(
                OPERATION_NAMES.replace(
                    "Zero -> Zero\n        Succ :pred -> pred",
                    `Zero -> ${body}\n        Succ :pred -> pred`,
                ),
            ),
            ["unknown-operation"],
            body,
        )
    }
})

Deno.test("resolve: a declared operation is reachable only through a receiver", () => {
    // A send position supplies the receiver, whose type is the operation's owner,
    // so any declared name is admitted. A bare reference supplies no receiver, so
    // it has no owner to select and no core spelling — `surface-syntax.md` §3.1:
    // a function value cannot be passed.
    for (const body of ["Zero size", "Zero size Zero"]) {
        assertEquals(
            reasonsOf(
                OPERATION_NAMES.replace(
                    "Zero -> Zero\n        Succ :pred -> pred",
                    `Zero -> ${body}\n        Succ :pred -> pred`,
                ),
            ),
            [],
            body,
        )
    }
    assertEquals(
        reasonsOf(
            OPERATION_NAMES.replace(
                "Zero -> Zero\n        Succ :pred -> pred",
                "Zero -> size\n        Succ :pred -> pred",
            ),
        ),
        ["unknown-operation"],
        "bare reference",
    )
})

Deno.test("resolve: an operation declared later in the program is in scope", () => {
    // The surface has no declaration ordering rule, so the operation set is
    // collected whole-program. `helper` is declared after the fold that calls it.
    assertEquals(
        reasonsOf(`data Nat
    Zero
    Succ pred: Family
    fold f <out: Nat>
        Zero -> Zero helper
        Succ :pred -> Zero

    fold helper <out: Nat>
        Zero -> Zero
        Succ :pred -> Zero
`),
        [],
    )
})

Deno.test("resolve: an arm's binding is in scope, and another arm's is not", () => {
    // Per-arm scope. `pred` is bound by the `Succ` arm; reading it from the
    // `Zero` arm names nothing, even though a sibling arm binds it.
    assertEquals(
        reasonsOf(OPERATION_NAMES.replace(
            "Zero -> Zero\n        Succ :pred -> pred",
            "Zero -> pred\n        Succ :pred -> pred",
        )),
        ["unknown-operation"],
    )
    assertEquals(reasonsOf(OPERATION_NAMES), [])
})

Deno.test("resolve: `in` is an error only where the fold declares no `in:`", () => {
    // `f` declares none, so its arms have no `in` to read. `g` declares one, so
    // the same spelling is a reference to it.
    const program = reasonsOf(OPERATION_NAMES.replace(
        "Zero -> Zero\n        Succ :pred -> pred",
        "Zero -> in\n        Succ :pred -> pred",
    ))
    assertEquals(program, ["unknown-operation"])
    assertEquals(reasonsOf(OPERATION_NAMES), [])
})

Deno.test("resolve: a `map` transform's parameter is in scope", () => {
    assertEquals(
        reasonsOf(`data P
    P2 x: Any y: Any
    map m
        x :x -> x
`),
        [],
    )
})

Deno.test("resolve: an undeclared operation in a `map` transform is reported", () => {
    assertEquals(
        reasonsOf(`data P
    P2 x: Any y: Any
    map m
        x :x -> bogus
`),
        ["unknown-operation"],
    )
})

Deno.test("resolve: an unknown operation's message names the name and the position", () => {
    const program = new SurfaceParse().parseProgram(withBody("bogus"))!
    const errors = resolveProgram(program).errors
    const error = errors.find((e) => e.reason === "unknown-operation")
    assert(error !== undefined)
    assert(error.message.includes('"bogus"'), error.message)
    assert(error.message.includes("binding in scope"), error.message)
})

// ── A prefixed read's operand, and the scheme that gives it a meaning ────────

/**
 * `Nat` plus one carrier holding a single-field variant, so an arm head binds
 * exactly one author-chosen name.
 *
 * The spec record is the variable: every test below differs only in which scheme
 * the fold declares, which is what `surface-grammar.md` §2.9 makes the operand's
 * meaning depend on.
 */
/**
 * The `@read` an arm head must declare for the body to be allowed to read it.
 *
 * Nothing in a body is ambient (`surface-grammar.md` §4.1): a fold declaring
 * `<para>` makes `@old` *available*, and the arm that reads it writes `@old` in
 * its head. These fixtures vary the body, so the declaration is derived from it.
 */
const declaring = (body: string): string => {
    const read = /^@(old|prev|aux)\b/.exec(body.trim())
    return read === null ? "" : ` @${read[1]}`
}

const SCHEME_READ = (spec: string, body: string) =>
    `data Nat
    Zero
    Succ pred: Family

data S
    E
    Q a: Nat

    fold f <${spec}>
        E -> Zero
        Q :a${declaring(body)} -> ${body}
`

/**
 * `S` declaring a legitimate companion `d`, so an `aux` read has a carrier-local
 * operation to name.
 *
 * A companion cannot be the fold itself (`requireCompanion`), and it cannot be
 * another carrier's operation (`elaboration.md` §4.3) — so a fixture wanting a
 * readable `aux` needs a sibling on the same type.
 */
const AUX_SCHEME = (body: string) =>
    `data Nat
    Zero
    Succ pred: Family

data S
    E
    Q a: Nat

    fold d <out: Nat>
        E -> Zero
        Q :a -> Zero

    fold f <aux: #d, out: Nat>
        E -> Zero
        Q :a${declaring(body)} -> ${body}
`

Deno.test("resolve: a scheme read's operand is checked, per scheme", () => {
    // `old`/`prev` take a binder in scope; `aux` takes a carrier-local operation.
    // All three resolved clean before, and surfaced as one whole-definition type
    // error at elaboration with no span (`surface-grammar.md` §2.9).
    assertEquals(
        reasonsOf(SCHEME_READ("para, out: Nat", "@old notAField")),
        ["unknown-operation"],
    )
    assertEquals(
        reasonsOf(SCHEME_READ("histo, out: Nat", "@prev notAField")),
        ["unknown-operation"],
    )
    assertEquals(
        reasonsOf(AUX_SCHEME("@aux notARealFold")),
        ["unknown-operation"],
    )
})

Deno.test("resolve: a scheme read's operand is accepted where it names something", () => {
    // The positive control for each rule: a binder for `old`/`prev`, a declared
    // operation for `aux`. Without these the rejections above could pass for the
    // wrong reason (the gate firing rather than the operand check).
    assertEquals(reasonsOf(SCHEME_READ("para, out: Nat", "@old a")), [])
    assertEquals(reasonsOf(SCHEME_READ("histo, out: Nat", "@prev a")), [])
    assertEquals(
        reasonsOf(`data Nat
    Zero
    Succ pred: Family

data S
    E
    Q a: Nat

    fold d <out: Nat>
        E -> Zero
        Q :a -> Zero

    fold f <aux: #d, out: Nat>
        E -> Zero
        Q :a @aux -> @aux d
`),
        [],
    )
})

Deno.test("resolve: `aux` reads an operation, not a binder of the same name", () => {
    // `elaboration.md` §4.3 requires the auxiliary fold to be declared, and §4.1
    // records the hazard: `aux length` denotes the fold `length` even when the
    // arm binds that name. So a binder is NOT a legal operand — even though `d`
    // is both a declared companion and (here) the field's name, the check is
    // against the operations the carrier declares.
    assertEquals(
        reasonsOf(AUX_SCHEME("@aux a")),
        ["unknown-operation"],
    )
    assertEquals(reasonsOf(AUX_SCHEME("@aux d")), [])
})

/**
 * The arm binds `:v` while the variant's field is called `a`, so the operand's
 * two candidate readings have different spellings.
 *
 * This is what makes the rule observable. A fixture whose binder and field share
 * a name — `Q a: Nat` with `Q :a` — cannot distinguish "the operand is a binder in
 * scope" from "the operand is a field of the carrier", because both readings
 * agree on every input.
 */
const SCHEME_DISCRIMINATING = (spec: string, body: string) =>
    `data Nat
    Zero
    Succ pred: Family

data S
    E
    Q a: Nat

    fold f <${spec}>
        E -> Zero
        Q a: v${declaring(body)} -> ${body}
`

Deno.test("resolve: `old` and `prev` read a binder, not a field of the carrier", () => {
    // The binder is `v`, the field is `a`. A scope rule accepts `v` and rejects
    // `a`; a field rule would do the opposite. `surface-grammar.md` §2.9 states
    // the former, because an arm head's names are the author's and need not match
    // the declaration's.
    for (const read of ["old", "prev"]) {
        assertEquals(
            reasonsOf(SCHEME_DISCRIMINATING("para, histo, out: Nat", `@${read} v`)),
            [],
            `${read} of the binder`,
        )
        assertEquals(
            reasonsOf(SCHEME_DISCRIMINATING("para, histo, out: Nat", `@${read} a`)),
            ["unknown-operation"],
            `${read} of the field`,
        )
    }
})

Deno.test("resolve: `aux` names an operation on the declaration's own carrier", () => {
    // `elaboration.md` §4.3 requires the auxiliary fold to be declared "on the
    // same type", so a name-only check is wrong two ways. Both fixtures declare
    // a legitimate companion (`#d`), which isolates the READ SITE: the spec
    // record is satisfied, so the only error left is this rule's.
    //
    // (1) An operation on another carrier is not this type's companion.
    assertEquals(
        reasonsOf(`data Nat
    Zero
    Succ pred: Family

data Other
    O
    fold size <out: Nat>
        O -> Zero

data S
    E
    Q a: Nat
    fold d <out: Nat>
        E -> Zero
        Q :a -> Zero
    fold f <aux: #d, out: Nat>
        E -> Zero
        Q a: v @aux -> @aux size
`),
        ["unknown-operation"],
        "a foreign carrier's operation",
    )
    // (2) A name nothing declares at all.
    assertEquals(
        reasonsOf(AUX_SCHEME("@aux notUsed")),
        ["unknown-operation"],
        "an undeclared name",
    )
    // The control: the declared companion resolves.
    assertEquals(reasonsOf(AUX_SCHEME("@aux d")), [], "the carrier's own companion")
})

Deno.test("resolve: `aux:`'s spec-record operand names a carrier-local operation", () => {
    // The declaration side of the same read. Without this the read site trusts a
    // companion name nothing declares, and `fold f <aux: #f>` claims a companion
    // that is itself.
    const decl = (spec: string) =>
        `data Nat
    Zero
    Succ pred: Family

data Other
    O
    fold size <out: Nat>
        O -> Zero

data S
    E
    fold f <${spec}>
        E -> Zero
`
    // A declaration has to denote something; an undeclared name is the plain case.
    assertEquals(reasonsOf(decl("aux: #noSuchFold, out: Nat")), ["unknown-operation"])
    // A fold cannot be its own companion — there is nothing to fuse it with.
    assertEquals(reasonsOf(decl("aux: #f, out: Nat")), ["unknown-operation"])
    // A real operation on ANOTHER carrier is still not this type's companion.
    assertEquals(reasonsOf(decl("aux: #size, out: Nat")), ["unknown-operation"])
    // The control: a sibling fold on the same type is exactly what `aux:` names.
    assertEquals(
        reasonsOf(`data Nat
    Zero
    Succ pred: Family

data S
    E
    fold d <out: Nat>
        E -> Zero
    fold f <aux: #d, out: Nat>
        E -> Zero
`),
        [],
    )
})

Deno.test("grammar: a clause body derives no prefixed read", () => {
    // A clause runs once per call, not once per subterm, so the three reads have
    // no subject there: `old` is the slot its head binds, and `prev`/`aux` would
    // name a prior result and a companion that no clause ever sees. The family is
    // gated as a whole (`surface-grammar.md` §2.9), which is why this is a parse
    // failure in every position rather than a rejection in some and a reading in
    // others — gating `old` alone is what left `aux d` readable in a clause while
    // `old p` meant a send.
    // The unmarked spellings are no longer reads at all — they are ordinary
    // sends, one derivation each — and the marked ones resolve and are rejected
    // by the resolver, because a clause has no sub-node. Either way a clause
    // body never applies a read, which is the property this pins.
    for (const body of ["prev p", "aux d"]) {
        assertEquals(
            new SurfaceParse().parseToTree(`data Nat
    Zero
    Succ pred: Family

data S
    E
    fold d <out: Nat>
        E -> Zero

    fold f <aux: #d, histo, para, in: Nat, out: Nat>
        ensures @self @old @result @in -> ${body}

        E -> @in
`).forest.size,
            1,
            `a clause body has one reading of: ${body}`,
        )
    }
})

Deno.test("resolve: a scheme read outside its scheme's fold is rejected", () => {
    // Each prefixed read denotes something only under the scheme that gives it a
    // subject (`surface-grammar.md` §2.9). `fold f` declares none of the three,
    // so `f` has no snapshot, no history and no companion to read.
    for (const body of ["@old a", "@prev a", "@aux a"]) {
        assertEquals(
            reasonsOf(SCHEME_READ("out: Nat", body)),
            ["unknown-operation"],
            body,
        )
    }
})

Deno.test("resolve: a scheme's own read is unaffected by another scheme", () => {
    // The gate is per scheme, not "declares any of the three": a `<para>` fold
    // gains `old` and nothing else.
    assertEquals(
        reasonsOf(SCHEME_READ("para, histo, out: Nat", "@prev a")),
        [],
        "<histo> admits `prev`",
    )
    assertEquals(
        reasonsOf(SCHEME_READ("para, out: Nat", "@prev a")),
        ["unknown-operation"],
        "<para> alone does not admit `prev`",
    )
})

Deno.test("resolve: a clause body's `old` is the slot, and a send to it is a send", () => {
    // In a clause, `ensures` binds `old` (`surface-grammar.md` §4.5) and
    // `elaboration.md` §5.2 applies the body to `(old, result, val)` — so `old`
    // is a value in scope and `old size` sends `size` to it, exactly as
    // `result size` sends to `result`. The parser builds a bare `ref` for it, so
    // it resolves as an ordinary scope name and needs no scheme.
    assertEquals(
        reasonsOf(`data Nat
    Zero
    Succ pred: Family
    fold size <out: Nat>
        Zero -> Zero
        Succ :pred -> Zero
    fold f <in: Nat, out: Nat>
        ensures @self @old @result @in -> @old size

        Zero @in -> @in
        Succ :pred @in -> @in
`),
        [],
    )
    // The same body, with the message naming nothing: the slot reads, so the
    // failure is the *send*, never the `@old`.
    assertEquals(
        reasonsOf(`data Nat
    Zero
    Succ pred: Family
    fold f <in: Nat, out: Nat>
        ensures @self @old @result @in -> @old nope

        Zero @in -> @in
        Succ :pred @in -> @in
`),
        ["unknown-operation"],
    )
})

Deno.test("resolve: a clause body's bare `old` is the slot", () => {
    // The slot had no spelling before: `old` was a keyword only in the prefixed
    // read, so a bare `old` had no derivation at all. It is the one slot a body
    // could not read.
    assertEquals(
        reasonsOf(`data Nat
    Zero
    Succ pred: Family
    fold f <in: Nat, out: Nat>
        ensures @self @old @result @in -> @old

        Zero @in -> @in
        Succ :pred @in -> @in
`),
        [],
    )
    // A slot the head does not bind is still not readable.
    assertEquals(
        reasonsOf(`data Nat
    Zero
    Succ pred: Family
    fold f <out: Nat>
        demands @self -> old

        Zero -> Zero
        Succ :pred -> Zero
`),
        ["unknown-operation"],
    )
})

Deno.test("resolve: a clause body cannot apply a prefixed read", () => {
    // `prev` and `aux` have no slot, so a clause has no subject for them. The
    // read is now `@`-marked, so the spelling parses and the **resolver**
    // rejects it — a clause does not declare the parameter, and has no sub-node
    // to read even if it did (`surface-grammar.md` §4.1: nothing in a clause is
    // ambient). That is a better diagnostic than the old parse failure, which
    // could not say why.
    assertEquals(
        reasonsOf(`data Nat
    Zero
    Succ pred: Family
    fold f <histo, out: Nat>
        ensures @self @old @result -> @prev p

        Zero -> Zero
        Succ :pred -> Zero
`),
        // `@prev` has no derivation in a clause at all: the grammar admits the
        // bare `@old` slot there and no prefixed read, because a clause has no
        // sub-node, no prior result and no companion for one to name.
        ["parse-failure"],
    )
    // The arm control: the same spelling one body over, with the parameter
    // declared, resolves.
    assertEquals(
        reasonsOf(`data Nat
    Zero
    Succ pred: Family
    fold f <para, out: Nat>
        Zero -> Zero
        Succ pred: p @old -> @old p
`),
        [],
    )
    // ...and without `<para>` an unmarked `old p` is not a read at all: it is a
    // send of `p` to a binding named `old`, which nothing binds. Both the
    // receiver and the message are reported, which is what an ordinary send with
    // two unknown names does.
    assertEquals(
        reasonsOf(`data Nat
    Zero
    Succ pred: Family
    fold f <out: Nat>
        Zero -> Zero
        Succ :pred -> old p
`),
        ["unknown-operation", "unknown-operation"],
    )
})

Deno.test("resolve: a scheme read's rejection names the read and its subject", () => {
    const program = new SurfaceParse().parseProgram(
        SCHEME_READ("para, out: Nat", "@old notAField"),
    )!
    const error = resolveProgram(program).errors.find(
        (e) => e.reason === "unknown-operation",
    )
    assert(error !== undefined)
    assert(error.message.includes('"notAField"'), error.message)
    assert(error.message.includes("old f"), error.message)
})

Deno.test("resolve: a read with no scheme says the fold declares none", () => {
    const program = new SurfaceParse().parseProgram(
        SCHEME_READ("out: Nat", "@old a"),
    )!
    const error = resolveProgram(program).errors.find(
        (e) => e.reason === "unknown-operation",
    )
    assert(error !== undefined)
    assert(error.message.includes("paramorphism"), error.message)
    assert(error.message.includes("<para>"), error.message)
})

// ── A keyword part's key is a selector, not a binding ────────────────────────

/**
 * `Nat` with a two-argument operation, so a keyword send to a binding has a
 * legal target to compare against, plus a unary one for the message position.
 *
 * The arm body sits in `Succ` because that is where `pred` is bound — the
 * receiver the tests need. `Plus` is declared first so a later `fold` may send
 * to it without a forward reference inside `Ω`.
 */
const SELECTOR_POSITION = (body: string) =>
    `data Nat
    Zero
    Succ pred: Family

    fold size <out: Nat>
        Zero -> Zero
        Succ :pred -> Succ pred: pred

    fold plus <in: Nat, out: Nat>
        Zero -> in
        Succ :pred -> Succ pred: pred

    fold f <out: Nat>
        Zero -> Zero
        Succ :pred -> ${body}
`

Deno.test("resolve: a keyword part naming no operation is reported", () => {
    // The selector IS the operation name (`renderCall` joins its keys), so a key
    // that names nothing but a binding can never be a method call. Without this
    // check the send reached the emitter and failed as one whole-definition
    // error with no span.
    assertEquals(reasonsOf(SELECTOR_POSITION("pred bogus: Zero")), ["unknown-operation"])
})

Deno.test("resolve: a keyword part naming a binding is reported", () => {
    // `pred` is in scope as a value, but a selector names an operation. Reaching
    // the binding is the send's RECEIVER (`pred plus: Zero`), never its key.
    assertEquals(reasonsOf(SELECTOR_POSITION("pred pred: Zero")), ["unknown-operation"])
})

Deno.test("resolve: a keyword part naming a field is reported", () => {
    // The retired `value:` spelling: a field is not a selector
    // (`elaboration.md` §2.5), and the message names the declaring variant so the
    // author can see what they wrote.
    const program = new SurfaceParse().parseProgram(`data Stack
    Empty
    Push value: Any rest: Family
    fold f <out: Any>
        Empty -> Empty
        Push :value :rest -> value value: rest
`)!
    const errors = resolveProgram(program).errors
    assertEquals(errors.map((e) => e.reason), ["unknown-operation"])
    assert(errors[0]!.message.includes("Push"), errors[0]!.message)
})

Deno.test("resolve: a field remedy matches the send form it is offered for", () => {
    // A keyword send calls a method, so the fold it points the author at must
    // declare the argument the send carries. A parameterless fold satisfies the
    // property access instead, and offering it here would name a definition the
    // core rejects on arity.
    const program = new SurfaceParse().parseProgram(`data Stack
    Empty
    Push value: Any rest: Family
    fold f <out: Any>
        Empty -> Empty
        Push :value :rest -> value value: rest
`)!
    const message = resolveProgram(program).errors[0]!.message
    assert(message.includes("<in:"), message)
    assert(!message.includes("<out: T>"), message)
})

Deno.test("resolve: the field remedy's fold satisfies the send it was offered for", () => {
    // Load-bearing check on the remedy's own advice: declare the fold the message
    // names — a field's own name is available to a fold, since `Ω`'s key and a
    // variant's slot are different namespaces — and the identical send must
    // elaborate. The carrier binds a field named exactly as the fold, which is the
    // shape the message tells the author to build.
    const { operations } = pipeline(`data Nat
    Zero
    Succ size: Family
    fold size <in: Nat, out: Nat>
        Zero @in -> @in
        Succ :size @in -> size
    fold f <in: Nat, out: Nat>
        Zero @in -> @in
        Succ :size @in -> size size: @in
`)
    const f = operations.find((o) => o.name === "f")
    assert(f !== undefined)
    assert(f.definition.includes("#size("), f.definition)
})

Deno.test("resolve: a legal keyword send to a binding is accepted", () => {
    // The control for the three above: the receiver is a binding and the key is a
    // declared operation, which is exactly the shape they must not reject.
    assertEquals(reasonsOf(SELECTOR_POSITION("pred plus: Zero")), [])
})

Deno.test("elaborate: a keyword send to a binding applies the named operation", () => {
    // End-to-end, because acceptance alone would not prove the receiver becomes
    // the first argument. `plus` returns its `in:` value, so the value identifies
    // which slot the receiver took.
    const { operations } = pipeline(`data Nat
    Zero
    Succ pred: Family
    fold plus <in: Nat, out: Nat>
        Zero @in -> @in
        Succ :pred @in -> Succ pred: pred
    fold f <in: Nat, out: Nat>
        Zero @in -> @in
        Succ :pred @in -> pred plus: @in
`)
    const f = operations.find((o) => o.name === "f")
    assertEquals(
        f?.definition,
        "\\e:Nat. \\in_:Nat. fold [Nat] e { Zero() -> in_, Succ(pred) -> #plus(pred, in_) }",
    )
})

Deno.test("resolve: several keyword parts are `selector-arity`, whatever they name", () => {
    // `elaboration.md` §2.3: a selector has one keyword part at most, because an
    // operation takes the receiver and at most one `in:` value. A multi-part
    // selector therefore names no operation at all — one reason, not one per key.
    // The reason is its own, not `arity-mismatch`, which is the arm-head rule
    // against a variant's field count (`surface-grammar.md` §4.1): two different
    // judgments must not be confusable in a diagnostic stream.
    assertEquals(
        reasonsOf(SELECTOR_POSITION("pred plus: Zero plus: Zero")),
        ["selector-arity"],
    )
    assertEquals(
        reasonsOf(SELECTOR_POSITION("pred bogus: Zero alsoBogus: Zero")),
        ["selector-arity"],
    )
})

Deno.test("resolve: a binding is not a selector in any send position", () => {
    // Each send spelling reads its name as an operation, so a binding in that
    // position names nothing. The binding is still a legal RECEIVER, which is
    // the control below: the rule is about the name, not the value it is sent to.
    assertEquals(reasonsOf(SELECTOR_POSITION("pred pred")), ["unknown-operation"])
    assertEquals(reasonsOf(SELECTOR_POSITION("pred pred pred")), ["unknown-operation"])
    assertEquals(reasonsOf(SELECTOR_POSITION("pred pred: Zero")), ["unknown-operation"])
    assertEquals(reasonsOf(SELECTOR_POSITION("pred size")), [])
})

Deno.test("resolve: a declared operation is still a legal message and operator", () => {
    // The controls for the send-position rule: a declared operation is reachable
    // through a receiver in every send spelling — unlabelled, infix, and with a
    // keyword part.
    assertEquals(reasonsOf(SELECTOR_POSITION("pred size")), [])
    assertEquals(reasonsOf(SELECTOR_POSITION("pred size pred")), [])
    assertEquals(reasonsOf(SELECTOR_POSITION("pred plus: pred")), [])
    assertEquals(reasonsOf(SELECTOR_POSITION("Zero size")), [])
})

// ── The prelude's `not`, and `self` outside an unfold ────────────────────────

Deno.test("resolve: `not` is a declaration, not a keyword", () => {
    // `prelude.md` §3.3 declares `not` on `Bool`. A keyword cannot be declared,
    // so the two roles have one token and a keyword cannot have it.
    assertEquals(
        reasonsOf(`data Bool
    True
    False
    fold not <out: Bool>
        True -> False
        False -> True
`),
        [],
    )
})

Deno.test("elaborate: `b not` sends the declared fold and computes", () => {
    // The end-to-end property: the prelude's own spelling parses, installs, and
    // negates a value.
    const { registry, opRegistry } = pipeline(`data Bool
    True
    False
    fold not <out: Bool>
        True -> False
        False -> True

data Q
    Q b: Bool
    fold run <out: Bool>
        Q :b -> b not
`)
    const value = (term: string) => {
        const forest = [
            ...new LCEval().setRegistry(registry).setOpRegistry(opRegistry)
                .parseWith(term, new ValueEnv()),
        ]
        assertEquals(forest.length, 1, term)
        return forest[0] as VariantVal
    }
    assertEquals(value("#run(Q(True()))").variantName, "False")
    assertEquals(value("#run(Q(False()))").variantName, "True")
})

Deno.test("resolve: `self` denotes nothing in a fold arm", () => {
    // `self` names the codata value an unfold generator constructs; the core
    // builds a fold handler's context from field bindings alone. Admitting it
    // would defer the failure to elaboration with no span.
    assertEquals(
        reasonsOf(`data Nat
    Zero
    fold f <out: Nat>
        Zero -> self
`),
        ["unknown-operation"],
    )
})

Deno.test("resolve: `self` in a contract clause is the declaration's receiver", () => {
    // The control for the fold arm above: a clause's `self` is bound (a default
    // body's receiver), so the same spelling is legal there.
    assertEquals(
        reasonsOf(`data P
    P1 x: Any
    fold f <out: Any>
        demands @self -> self

        P1 :x -> x
`),
        [],
    )
})

Deno.test("resolve: `self` denotes nothing in a map transform", () => {
    // A transform receives ONE FIELD'S value, never the instance being rebuilt,
    // so there is no `self` for it to name — the same reason a fold arm has none.
    // Without this the spelling resolves and emits `#T C(self)`, which the core
    // rejects as one whole-definition error with no span.
    assertEquals(
        reasonsOf(`data P
    P1 x: Any
    map m <out: P>
        x :v -> self
`),
        ["unknown-operation"],
    )
})

Deno.test("resolve: `self` in a map's clause is the declaration's receiver", () => {
    // The control for the transform above, and the reason the check is about the
    // POSITION rather than about the operation kind: a map is an operation with a
    // receiver, so its clause may send to `self` while its transform may not.
    assertEquals(
        reasonsOf(`data P
    P1 x: Any
    map m <out: P>
        demands @self -> self

        x :v -> v
`),
        [],
    )
})

Deno.test("resolve: a repeated clause kind is a conjunction, not a conflict", () => {
    // Design by Contract composes several `demands` on one operation with `and`
    // — "several clauses of a single requirement, and every clause must hold" —
    // so a second one narrows the precondition rather than competing with the
    // first. Nothing here is ambiguous, so nothing is reported.
    assertEquals(
        reasonsOf(`data Nat
    Zero
    fold f <out: Nat>
        demands @self -> Zero
        demands @self -> Zero

        Zero -> Zero
`),
        [],
    )
})

Deno.test("resolve: `rescue` is one handler, so a second is unreachable", () => {
    // Every other kind is a condition and repeats conjoin. A rescue is a
    // handler: two of them would be two candidates for one failure with no rule
    // saying which runs, and a runtime holding one handler per operation keeps
    // the last and drops the rest silently. Alternatives belong inside one
    // handler, which is where the retry budget is declared.
    assertEquals(
        reasonsOf(`data Nat
    Zero
    fold f <out: Nat>
        rescue @self @err @retry -> retry
        rescue @self @err @retry -> retry

        Zero -> Zero
`),
        ["duplicate-rescue"],
    )
})

Deno.test("resolve: a single `rescue` is unaffected", () => {
    // The negative control: the rule fires on the second declaration, not the
    // kind.
    assertEquals(
        reasonsOf(`data Nat
    Zero
    fold f <out: Nat>
        rescue @self @err @retry -> retry

        Zero -> Zero
`),
        [],
    )
})

Deno.test("resolve: a map's `rescue` is one handler too", () => {
    assertEquals(
        reasonsOf(`data P
    P1 x: Any
    map m <out: P>
        rescue @self @err @retry -> retry
        rescue @self @err @retry -> retry

        x :v -> v
`),
        ["duplicate-rescue"],
    )
})

Deno.test("resolve: a map may also stack a clause kind", () => {
    assertEquals(
        reasonsOf(`data P
    P1 x: Any
    map m <out: P>
        demands @self -> self
        demands @self -> self

        x :v -> v
`),
        [],
    )
})

Deno.test("resolve: a repeated kind keeps its run order", () => {
    // The grouping rule has one requirement left: a kind's clauses sit together
    // in the block's run order. Splitting a group — `demands`, `ensures`,
    // `demands` — puts the second precondition after the postcondition, which is
    // the ordering the block exists to state.
    assertEquals(
        reasonsOf(`data Nat
    Zero
    fold f <out: Nat>
        demands @self -> Zero
        ensures @self @old @result -> result
        demands @self -> Zero

        Zero -> Zero
`),
        ["out-of-order-clause"],
    )
})

Deno.test("resolve: clauses are written in the order they run", () => {
    // `ensures` above `demands` reads as though the postcondition ran first.
    // Nothing in the semantics would agree: `elaboration.md` §5.5 runs the
    // invariant, then demands, then the body or its rescue, then ensures.
    assertEquals(
        reasonsOf(`data Nat
    Zero
    fold f <out: Nat>
        ensures @self @old @result -> result
        demands @self -> Zero

        Zero -> Zero
`),
        ["out-of-order-clause"],
    )
})

Deno.test("resolve: the firing order is accepted", () => {
    // The negative control for the rule above: the canonical order is legal.
    assertEquals(
        reasonsOf(`data Nat
    Zero
    fold f <out: Nat>
        demands @self -> Zero
        rescue @self @err @retry -> retry
        ensures @self @old @result -> result

        Zero -> Zero
`),
        [],
    )
})

Deno.test("grammar: `invariant` is not an operation clause", () => {
    // An invariant describes the INSTANCE — `self size >= 0` holds of a Stack
    // however many operations it has — so it is declared once at the declaration
    // level and runs around every operation (`elaboration.md` §5.4). Restating it
    // per operation would duplicate one claim N times, and the copies would drift.
    // A clause belongs to an operation, so only the three operation-scoped kinds
    // have a production.
    for (
        const clauses of [
            `        invariant self -> Zero\n        demands :self -> Zero\n`,
            `        invariant self -> Zero\n`,
        ]
    ) {
        const source = `data Nat
    Zero
    fold f <out: Nat>
${clauses}
        Zero -> Zero
`
        assertEquals(
            new SurfaceParse().parseToTree(source).forest.size,
            0,
            `expected no derivation for:\n${source}`,
        )
    }
})

Deno.test("grammar: the three operation clauses still parse", () => {
    // The control: removing `invariant` leaves exactly `demands`, `rescue` and
    // `ensures`, all three written in the run order and each head spelling its
    // own slots.
    assertEquals(
        reasonsOf(`data Nat
    Zero
    fold f <out: Nat>
        demands @self -> Zero
        rescue @self @err @retry -> retry
        ensures @self @old @result -> result

        Zero -> Zero
`),
        [],
    )
})

Deno.test("resolve: a map's clauses follow the same order", () => {
    assertEquals(
        reasonsOf(`data P
    P1 x: Any
    map m <out: P>
        ensures @self @old @result -> result
        demands @self -> self

        x :v -> v
`),
        ["out-of-order-clause"],
    )
})

// ── A field is not a selector ─────────────────────────────────────────────────

/**
 * `Point` with a projection fold per field, and a `Holder` that reads through it.
 *
 * `x` and `y` name both the variant's fields and the folds that project them —
 * a fold and a field are in different namespaces, so the send reads as it looks.
 */
const FIELD_PROJECTION = `data Nat
    Zero
    Succ pred: Family

data Point
    Point2D x: Nat y: Nat
    fold x <out: Nat>
        Point2D :x :y -> x
    fold y <out: Nat>
        Point2D :x :y -> y

data Holder
    H p: Point
    fold getX <out: Nat>
        H :p -> p x
`

Deno.test("elaborate: a field is read through its declared projection fold", () => {
    // The reading the decision prescribes: `p x` names the declared fold `x` and
    // computes that slot, not `y`'s. It holds independently of the resolver's
    // diagnostic — it is the property the rejection points authors *toward*.
    const { registry, opRegistry } = pipeline(FIELD_PROJECTION)
    const forest = [
        ...new LCEval().setRegistry(registry).setOpRegistry(opRegistry)
            .parseWith(
                "#getX(H(Point2D(Succ(Zero()), Succ(Succ(Zero())))))",
                new ValueEnv(),
            ),
    ]
    assertEquals(forest.length, 1)
    assertEquals((forest[0] as VariantVal).renderSource(), "Succ(Zero())")
    const y = [
        ...new LCEval().setRegistry(registry).setOpRegistry(opRegistry)
            .parseWith("#y(Point2D(Succ(Zero()), Succ(Succ(Zero()))))", new ValueEnv()),
    ]
    assertEquals(y.length, 1)
    assertEquals((y[0] as VariantVal).renderSource(), "Succ(Succ(Zero()))")
})

Deno.test("resolve: a field's name in a send is rejected at the name, with a remedy", () => {
    // The defect this closes: `p x` reaches the emitter as an operation
    // reference and fails as one whole-definition type error. Resolution knows
    // the name is a field, so it says which field and how to read it.
    const program = new SurfaceParse().parseProgram(`data Nat
    Zero
    Succ pred: Family

data Point
    Point2D x: Nat y: Nat

data Holder
    H p: Point
    fold getX <out: Nat>
        H :p -> p x
`)!
    const errors = resolveProgram(program).errors
    const error = errors.find((e) => e.reason === "unknown-operation")
    assert(error !== undefined)
    assert(error.message.includes('"x"'), error.message)
    assert(error.message.includes("names a field"), error.message)
    assert(error.message.includes("Point2D"), error.message)
    assert(error.message.includes("fold x"), error.message)
})

Deno.test("resolve: a name no variant declares keeps the general diagnostic", () => {
    // The control: the field remedy must not swallow the ordinary case.
    const program = new SurfaceParse().parseProgram(`data Nat
    Zero
    Succ pred: Family

data Point
    Point2D x: Nat y: Nat

data Holder
    H p: Point
    fold getX <out: Nat>
        H :p -> p nonexistent
`)!
    const error = resolveProgram(program).errors
        .find((e) => e.reason === "unknown-operation")
    assert(error !== undefined)
    assert(!error.message.includes("names a field"), error.message)
    assert(error.message.includes("names an operation some type declares"), error.message)
})

Deno.test("resolve: a name that is both a field and an operation denotes the operation", () => {
    // `Box` declares a field `size` and a fold `size`. A send must select the
    // operation — a field names no selector — so `b size` is the fold, and the
    // value discriminates: the fold returns `other` (slot 2), a field read
    // would return slot 1.
    const { registry, opRegistry } = pipeline(`data Nat
    Zero
    Succ pred: Family

data Box
    B size: Nat other: Nat
    fold size <out: Nat>
        B :size :other -> other

data Q
    Q b: Box
    fold probe <out: Nat>
        Q :b -> b size
`)
    const forest = [
        ...new LCEval().setRegistry(registry).setOpRegistry(opRegistry)
            .parseWith(
                "#probe(Q(B(Succ(Succ(Succ(Succ(Succ(Succ(Succ(Zero()))))))), " +
                    "Succ(Succ(Succ(Zero()))))))",
                new ValueEnv(),
            ),
    ]
    assertEquals(forest.length, 1)
    // The fold's arm returns slot 2 (3), not the field `size` (7).
    assertEquals((forest[0] as VariantVal).renderSource(), "Succ(Succ(Succ(Zero())))")
})

// ── Comb inheritance: `data T <: Parent` (surface-syntax.md §4.1) ──────────────

Deno.test("elaborate: a declared parent reaches the built type", () => {
    // `<:` used to be parsed, validated, and then discarded: every type was
    // built parentless, so a declared subtype relation had no effect at all and
    // no diagnostic said so. The three facts below are the relation itself —
    // an instance link, the union member set, and the subtyping it implies.
    const { types } = pipeline(`data Point2
    Cartesian2 x: Any
    Polar2 r: Any
data Point3 <: Point2
    Cartesian3 z: Any
`)
    const point2 = types.find((t) => t.name === "Point2")!
    const point3 = types.find((t) => t.name === "Point3")!
    assertEquals(point3.parent, point2)
    assertEquals(point3.allVariants().map((v) => v.name), [
        "Cartesian3",
        "Cartesian2",
        "Polar2",
    ])
    assertEquals(isSubtype(point3, point2), true)
    // Asymmetric: a parent value is not a child value (§4.1).
    assertEquals(isSubtype(point2, point3), false)
})

Deno.test("elaborate: a child may be declared before its parent", () => {
    // The surface has no declaration-ordering rule, and `buildAll` constructs a
    // group whose members may reference each other. A parent is the one slot
    // that cannot be knotted after construction — the constructor reads the
    // parent's primed pattern cache — so the group orders construction instead.
    // Both declaration orders must produce the same relation.
    for (
        const source of [
            `data Derived <: Base
    C
data Base
    A
    B
`,
            `data Base
    A
    B
data Derived <: Base
    C
`,
        ]
    ) {
        const { types } = pipeline(source)
        const base = types.find((t) => t.name === "Base")!
        const derived = types.find((t) => t.name === "Derived")!
        assertEquals(derived.parent, base)
        assertEquals(isSubtype(derived, base), true)
    }
})

Deno.test("resolve: a fold arm may name an inherited variant", () => {
    // A comb child's member set is the parent's plus its own, so the arm names
    // a variant the child has. Searching only the child's own slot reported
    // `unknown-variant` on the first arm an author writes after `data D <: B`.
    assertEquals(
        reasonsOf(`data Base
    A
    B
data Derived <: Base
    C
    fold show <out: Any>
        A -> A
        C -> C
`),
        [],
    )
})

Deno.test("elaborate: a child fold inherits its parent's handlers", () => {
    // §4.1 fold inheritance, override mode: the child writes arms only for its
    // new variants and the inherited ones dispatch to the parent's handlers.
    // The core's dispatch is static and variant-keyed (`lc.md` §3.1), so the
    // emitter inlines a handler per combined variant — `elaboration.md` §9.1
    // option (b).
    const { operations, registry, opRegistry } = pipeline(`data Base
    A
    B
    fold show <out: Any>
        A -> A
        B -> B
data Derived <: Base
    C
    fold show <out: Any>
        C -> C
`)
    const derived = operations.find((op) => op.paramTypes[0]?.toString() === "Derived")!
    // Every variant has a handler, in the child's carrier, from the child's arms
    // plus the parent's.
    assertEquals(
        derived.definition,
        "\\e:Derived. fold [Derived] e { C() -> #Derived C(), A() -> #Derived A(), " +
            "B() -> #Derived B() }",
    )
    // And it computes: an inherited-variant value runs the parent's arm.
    const run = (term: string) =>
        [
            ...new LCEval().setRegistry(registry).setOpRegistry(opRegistry)
                .parseWith(term, new ValueEnv()),
        ][0]
    assertEquals((run("#show(#Derived A())") as VariantVal).variantName, "A")
    assertEquals((run("#show(#Derived C())") as VariantVal).variantName, "C")
})

Deno.test("elaborate: an inherited arm rebinds `Family` to the child", () => {
    // The parent's arm was written against the parent's carrier, where `Family`
    // means "a Parent". Re-emitted under the child it must mean "a Child", or a
    // recursive field arrives at the wrong type and the definition fails its own
    // signature. The narrowing makes the two observable apart.
    const { operations } = pipeline(`data Base
    Box v: Any rest: Family
    Empty
    fold rewrap <out: Base>
        Box :v :rest -> Box v: v rest: rest
        Empty -> Empty
data Derived <: Base
    Extra
    fold rewrap <out: Base>
        Extra -> Extra
`)
    const derived = operations.find((op) => op.paramTypes[0]?.toString() === "Derived")!
    // The inherited arm's UNQUALIFIED construction now names the child, because
    // the emitting declaration is the child. A qualifier the author wrote is
    // honoured verbatim, so the test deliberately leaves it off: the carrier
    // choice is what is under test, not the qualifier.
    assertEquals(
        derived.definition.includes("Box(v rest) -> #Derived Box(v, rest)"),
        true,
        derived.definition,
    )
    // And `Family` rebound: the parent's recursive field arrives at the child,
    // which is only visible because `Base` and `Derived` are distinct carriers.
    assertEquals(derived.definition.includes("#Base"), false, derived.definition)
})

Deno.test("elaborate: a child arm overrides the inherited one for its variant", () => {
    // "The child may also override an inherited arm outright" (§4.1). One
    // variant, one handler — the child's — not both.
    const { operations, registry, opRegistry } = pipeline(`data Base
    A
    B
    fold show <out: Any>
        A -> A
        B -> B
data Derived <: Base
    C
    fold show <out: Any>
        B -> C
        C -> C
`)
    const derived = operations.find((op) => op.paramTypes[0]?.toString() === "Derived")!
    assertEquals(
        derived.definition,
        "\\e:Derived. fold [Derived] e { B() -> #Derived C(), C() -> #Derived C(), " +
            "A() -> #Derived A() }",
    )
    // `B` runs the child's arm (producing `C`), not the parent's (producing `B`).
    const value = [
        ...new LCEval().setRegistry(registry).setOpRegistry(opRegistry)
            .parseWith("#show(#Derived B())", new ValueEnv()),
    ][0]
    assertEquals((value as VariantVal).variantName, "C")
})

Deno.test("elaborate: a fold with no matching ancestor fold must be exhaustive alone", () => {
    // Inheritance supplies handlers only from an ancestor that declares the
    // SAME fold. Without one, the child is an ordinary fold over the combined
    // variant set and owes an arm per variant.
    const program = new SurfaceParse().parseProgram(`data Base
    A
data Derived <: Base
    C
    fold show <out: Any>
        C -> C
`)!
    const { ok, errors } = elaborateProgram(program)
    assertEquals(ok, false)
    // The diagnostic names the variant, not just "not well-formed".
    const message = errors[0]?.message ?? ""
    assert(message.includes('"A"'), message)
})

Deno.test("elaborate: an intermediate ancestor that adds a variant owes it a fold", () => {
    // The grandparent declares `show`; the middle type adds `B` but no fold, so
    // nothing anywhere supplies a `B` handler. Reported at the variant, because
    // the core's whole-definition verdict names neither it nor the omission.
    const program = new SurfaceParse().parseProgram(`data A0
    A
    fold show <out: Any>
        A -> A
data B0 <: A0
    B
data C0 <: B0
    C
    fold show <out: Any>
        C -> C
`)!
    const { ok, errors } = elaborateProgram(program)
    assertEquals(ok, false)
    const message = errors[0]?.message ?? ""
    assert(message.includes('"B"'), message)
    // Giving the middle type the fold closes it.
    const fixed = elaborateProgram(
        new SurfaceParse().parseProgram(`data A0
    A
    fold show <out: Any>
        A -> A
data B0 <: A0
    B
    fold show <out: Any>
        B -> B
data C0 <: B0
    C
    fold show <out: Any>
        C -> C
`)!,
    )
    assertEquals(fixed.ok, true)
})

Deno.test("elaborate: an inherited fold must agree on `out:` and `in:`", () => {
    // An inherited arm is typed against the parent's signature. A child that
    // changes either cannot be covered by it, and the mismatch is reported
    // naming both folds rather than as a definition that fails its own check.
    const base = `data Base
    A
    fold show <out: Any>
        A -> A
`
    const outMismatch = elaborateProgram(
        new SurfaceParse().parseProgram(`${base}data Derived <: Base
    C
    fold show <out: Base>
        C -> Base A
`)!,
    )
    assertEquals(outMismatch.ok, false)
    assert((outMismatch.errors[0]?.message ?? "").includes("out:"), "expected `out:` named")

    const inMismatch = elaborateProgram(
        new SurfaceParse().parseProgram(`${base}data Derived <: Base
    C
    fold show <in: Any, out: Any>
        C :i -> C
`)!,
    )
    assertEquals(inMismatch.ok, false)
    assert((inMismatch.errors[0]?.message ?? "").includes("in:"), "expected `in:` named")
})

Deno.test("resolve: `[<: Any]` and `[<: Nothing]` are rejected", () => {
    // §4.1 rejects both, and each adds no relation a declaration can state:
    // every data type is already a subtype of `Any`, and `Nothing` has none.
    assertEquals(reasonsOf("data D <: Any\n    C\n"), ["invalid-parent"])
    assertEquals(reasonsOf("data D <: Nothing\n    C\n"), ["invalid-parent"])
})

Deno.test("resolve: a parent chain may not be a cycle", () => {
    assertEquals(reasonsOf("data A <: A\n    X\n"), ["parent-cycle"])
    // Each declaration is the diagnosis for its own clause, so one malformed
    // pair yields one error per declaration rather than one for the program.
    assertEquals(reasonsOf("data A <: B\n    X\ndata B <: A\n    Y\n"), [
        "parent-cycle",
        "parent-cycle",
    ])
})

Deno.test("resolve: a narrowing may restate a field, never widen or add one", () => {
    // Covariance is what makes depth subtyping sound: the child's field type
    // must be a subtype of the parent's, so a widened (or new) field would make
    // the child's value invalid where the parent's was expected.
    //
    // No declaration here names its own type in a field position. A field typed
    // with the type being declared is the carrier rather than the recursive
    // position, and resolution rejects it (`invalid-field-type`) — so a fixture
    // spelled that way would report the narrowing verdict *and* the field
    // verdict. `Leaf` is unrelated to the `Base`/`Derived` lineage, so narrowing
    // a field to it is a real subtype, and widening it back is not.
    const LEAF = "data Leaf\n    L\n"
    assertEquals(
        reasonsOf(`${LEAF}data Base\n    Box v: Any\ndata Derived <: Base\n    Box v: Leaf\n`),
        [],
    )
    assertEquals(
        reasonsOf(`${LEAF}data Base\n    Box v: Leaf\ndata Derived <: Base\n    Box v: Any\n`),
        ["invalid-narrowing"],
    )
    assertEquals(
        reasonsOf(
            `${LEAF}data Base\n    Box v: Any\ndata Derived <: Base\n    Box v: Leaf w: Leaf\n`,
        ),
        ["invalid-narrowing"],
    )
})

Deno.test("resolve: a restated `Family` field is a narrowing, not a no-op", () => {
    // `Family` is the μ-bound of the carrier being *declared*, so `rest: Family`
    // means "a List" in `List` and "an IntList" in `IntList <: List`. A
    // restatement that reads identically is therefore a narrower type — the
    // prelude's own `IntList <: List` is this shape, and calling it a duplicate
    // would make the prelude unelaboratable.
    assertEquals(
        reasonsOf(`data List
    Nil
    Cons head: Any rest: Family
data IntList <: List
    Cons head: Any rest: Family
`),
        [],
    )
})

Deno.test("elaborate: a re-declared variant is one union member, not two", () => {
    // §4.1: "the child's variant set is the parent's variant set plus its own."
    // A re-declared variant is the child's *narrowing* of the inherited one, so
    // it replaces that entry. Concatenating the slots made the union a multiset,
    // and every consumer reads it as a sum — `finiteInhabitants` counted one
    // inhabitant too many per re-declaration.
    const { types } = pipeline(`data P
    A
    B
data C <: P
    B
`)
    const parent = types.find((t) => t.name === "P")!
    const child = types.find((t) => t.name === "C")!
    assertEquals(finiteInhabitants(parent), 2)
    assertEquals(child.allVariants().map((v) => v.name).sort(), ["A", "B"])
    assertEquals(finiteInhabitants(child), 2)
})

Deno.test("elaborate: a re-declared variant keeps the child's narrowed field", () => {
    // Replacing rather than appending must not lose the narrowing: the child's
    // entry is the one the union carries, so a field read sees the narrower type.
    const { types } = pipeline(`data W
    Wv
data X <: W
    Xv
data P
    Box v: W
data C <: P
    Box v: X
`)
    const child = types.find((t) => t.name === "C")!
    assertEquals(child.allVariants().map((v) => v.name), ["Box"])
    assertEquals(child.findVariant("Box")?.fields[0]?.type.toString(), "X")
})

Deno.test("resolve: a field does not narrow to `Any`", () => {
    // `Any` is the lattice's top, so restating a field as `Any` *widens* it: the
    // child's value would hold something the parent's field forbids. Accepting
    // it built a `C` whose field was `Any` over a parent field of `W`, so
    // `#C Box(<any value>)` constructed and `isSubtype(C, P)` was false — a
    // declared subtype no value respects.
    assertEquals(
        reasonsOf(`data W
    Wv
data P
    Box v: W
data C <: P
    Box v: Any
`),
        ["invalid-narrowing"],
    )
    // The bottom narrows every field, and is not a widening.
    assertEquals(
        reasonsOf(`data W
    Wv
data P
    Box v: W
data C <: P
    Box v: Nothing
`),
        [],
    )
})

// ── The wildcard arm (`surface-syntax.md` §4.1, overview §12.46) ───────────────

Deno.test("elaborate: a wildcard arm expands to every uncovered variant", () => {
    // `_` is exhaustiveness over an open variant set. The core has no
    // open-wildcard handler, so elaboration expands it — one named handler per
    // variant the fold does not otherwise cover, all sharing the one body.
    const { operations, registry, opRegistry } = pipeline(`data Base
    A
    B
    fold show <out: Any>
        A -> A
        _ -> B
`)
    assertEquals(
        operations[0]?.definition,
        "\\e:Base. fold [Base] e { A() -> #Base A(), B() -> #Base B() }",
    )
    const run = (term: string) =>
        [
            ...new LCEval().setRegistry(registry).setOpRegistry(opRegistry)
                .parseWith(term, new ValueEnv()),
        ][0]
    // The named arm wins where it applies; the wildcard covers the rest.
    assertEquals((run("#show(#Base A())") as VariantVal).variantName, "A")
    assertEquals((run("#show(#Base B())") as VariantVal).variantName, "B")
})

Deno.test("elaborate: a wildcard-only fold covers every variant", () => {
    const { operations } = pipeline(`data Base
    A
    B
    fold show <out: Any>
        _ -> A
`)
    assertEquals(
        operations[0]?.definition,
        "\\e:Base. fold [Base] e { A() -> #Base A(), B() -> #Base A() }",
    )
})

Deno.test("elaborate: a wildcard does not shadow an inherited handler", () => {
    // A wildcard is a fallback, so a variant the parent already supplies a
    // handler for must keep the parent's arm — otherwise adding `_` to a child
    // would silently change what an inherited variant computes.
    const { operations } = pipeline(`data Base
    A
    B
    fold show <out: Any>
        A -> A
        B -> B
data Derived <: Base
    C
    fold show <out: Any>
        _ -> C
`)
    const derived = operations.find((op) => op.paramTypes[0]?.toString() === "Derived")!
    assertEquals(
        derived.definition,
        "\\e:Derived. fold [Derived] e { A() -> #Derived A(), B() -> #Derived B(), " +
            "C() -> #Derived C() }",
    )
})

Deno.test("resolve: a wildcard arm binds nothing", () => {
    // A wildcard matches variants with different field lists, so it has no fields
    // to destructure; naming one would promise a value nothing supplies.
    assertEquals(
        reasonsOf(`data A
    X
    Y
    fold f <out: Any>
        _ :v -> v
`),
        ["arity-mismatch"],
    )
})

// ── Protocol declarations and conformance ────────────────────────────────────

Deno.test("parse: only fold and map are protocol member kinds", () => {
    // A member is an obligation on every conforming type, and no `data` body can
    // declare an `unfold`, `merge` or `scan`, so a member of one of those kinds
    // would be an obligation nothing could discharge. The production admits the
    // two a conformer can supply.
    assert(
        new SurfaceParse().parseProgram(
            `protocol Semigroup
    fold combine <in: Self, out: Self>
    map fmap <out: Self>
`,
        ) !== undefined,
    )
    for (const kind of ["unfold", "merge", "scan"]) {
        assertEquals(
            new SurfaceParse().parseProgram(
                `protocol P
    ${kind} thing <out: Self>
`,
            ),
            undefined,
            `${kind} is not a member kind`,
        )
    }
})

Deno.test("parse: a protocol member's spec record is required", () => {
    // The spec is the member's type, and a signature without one says nothing a
    // conformer could provide. Both admitted kinds are reached through an
    // instance, so neither needs the spec to tell its name's case.
    assert(
        new SurfaceParse().parseProgram(
            `protocol Eq
    fold compare <in: Self, out: Self>
`,
        ) !== undefined,
    )
    for (const kind of ["fold", "map"]) {
        assertEquals(
            new SurfaceParse().parseProgram(
                `protocol Eq
    ${kind} thing
`,
            ),
            undefined,
            `a ${kind} member without a spec record does not parse`,
        )
    }
})

Deno.test("resolve: a protocol member's name is declared once", () => {
    assertEquals(
        reasonsOf(`protocol Eq
    fold compare <in: Self, out: Self>
    fold compare <in: Self, out: Self>
`),
        ["duplicate-member"],
    )
})

Deno.test("resolve: a satisfies claim names a protocol, not a type", () => {
    // The two namespaces are separate: a protocol is what `satisfies:` names,
    // and a type is not one. Naming a type here would otherwise resolve clean
    // and then have no constraint to check against.
    assertEquals(
        reasonsOf(`data A
    X
    satisfies: A
`),
        ["unknown-protocol"],
    )
})

Deno.test("resolve: a protocol parent must be a declared protocol", () => {
    assertEquals(
        reasonsOf(`data A
    X
protocol Eq <: A
    fold compare <in: Self, out: Self>
`),
        ["unknown-protocol"],
    )
})

Deno.test("resolve: a protocol parent chain is acyclic", () => {
    // Each member of the cycle is reported, because each declaration is the
    // cycle's starting point: fixing one alone would leave the other broken, and
    // a conformance fact that is true of nothing satisfies no requirement.
    assertEquals(
        reasonsOf(`protocol A <: B
    fold f <in: Self, out: Self>
protocol B <: A
    fold g <in: Self, out: Self>
`),
        ["parent-cycle", "parent-cycle"],
    )
})

Deno.test("elaborate: a conforming type that provides every member passes", () => {
    // The positive control: a protocol whose single requirement the type
    // declares. `lookupBy` walks the carrier chain, so the operation being the
    // type's own is the simplest case that satisfies it.
    const { errors, protocols } = pipeline(`protocol Eq
    fold compare <in: Self, out: Nat>

data Nat
    Zero
    Succ pred: Family
    satisfies: Eq
    fold compare <in: Self, out: Nat>
        Zero -> @in
        Succ :pred -> Zero
`)
    assertEquals(protocols.map((p) => p.name), ["Eq"])
    assertEquals(errors, [])
})

Deno.test("elaborate: a missing required operation is reported", () => {
    // Not silently counted: a conformance claim nothing discharges would let a
    // later body send to an operation that does not exist.
    const { errors } = pipeline(`protocol Eq
    fold compare <in: Self, out: Nat>

data Nat
    Zero
    Succ pred: Family
    satisfies: Eq
`)
    assertEquals(errors.map((e) => e.reason), ["missing-operation"])
    assertEquals(errors[0]?.operation, "compare")
})

Deno.test("elaborate: an inherited operation satisfies a requirement", () => {
    // Comb inheritance makes the parent's operation the child's, so a child that
    // declares nothing of its own still conforms. This is the precedence that
    // makes a default a fallback rather than an override.
    const { errors } = pipeline(`protocol Eq
    fold compare <in: Self, out: Any>

data Base
    A
    fold compare <in: Self, out: Any>
        A -> A

data Derived <: Base
    B
    satisfies: Eq
`)
    assertEquals(errors, [])
})

Deno.test("elaborate: a default is not installed, so it is reported as missing", () => {
    // A default body would elaborate to a fold over the conforming type with its
    // clauses wrapped around it, and contract elaboration is a later stage. So the
    // requirement is reported rather than counted as met — the message names the
    // default and the remedy.
    const { errors } = pipeline(`protocol Eq
    fold compare <in: Self, out: Nat>
        @self

data Nat
    Zero
    satisfies: Eq
`)
    assertEquals(errors.map((e) => e.reason), ["missing-operation"])
    assert(errors[0]!.message.includes("declares a default"))
})

Deno.test("elaborate: a default's contract clause is reported, not silently dropped", () => {
    // A `demands:` reads as a check, and accepting one nothing evaluates makes
    // the precondition syntax a comment. The clause is parsed — so the member's
    // form is real — and reported exactly as a fold's is.
    const { errors } = pipeline(`protocol Eq
    fold compare <in: Self, out: Nat>
        demands @self -> @self

        @self

data Nat
    Zero
    satisfies: Eq
    fold compare <in: Self, out: Nat>
        Zero -> Zero
`)
    assertEquals(errors.map((e) => e.reason), ["unevaluated-contract"])
    assert(errors[0]!.message.includes("carries a contract clause"))
})

Deno.test("elaborate: a same-named operation of the wrong kind does not conform", () => {
    // A signature fixes the kind as well as the shape. A `map` rebuilds the
    // carrier and a `fold` collapses it, so a type satisfying "provide a map"
    // with a fold has not provided the obligation the protocol states — even
    // though the name matches and the signature may type.
    const { errors } = pipeline(`protocol Rebuild
    map fmap <out: Self>

data Nat
    Zero
    Succ pred: Family
    satisfies: Rebuild
    fold fmap <out: Any>
        Zero -> Zero
        Succ :pred -> Zero
`)
    assertEquals(errors.map((e) => e.reason), ["kind-mismatch"])
    assert(errors[0]!.message.includes('declares "fmap" as a fold'))
})

Deno.test("resolve: a protocol member cannot type a field `Family`", () => {
    // `Family` is the μ-bound recursive position of a variant, and a protocol
    // declares no variants, so a member's signature has no μ binder to refer to.
    // `Self` is the spelling that names the conforming type.
    assertEquals(
        reasonsOf(`protocol P
    fold f <in: Family, out: Self>
`),
        ["invalid-field-type"],
    )
    assertEquals(
        reasonsOf(`protocol P
    fold f <in: Self, out: Self>
`),
        [],
    )
})

Deno.test("resolve: a repeated `satisfies:` claim is one obligation, not two", () => {
    // The claim is a set membership, so writing it twice adds nothing. Reporting it
    // matters because the conformance check would otherwise run twice over the same
    // requirements and report every missing member twice — one mistake, two
    // diagnostics, which is the precedence rule every other binding site follows.
    assertEquals(
        reasonsOf(`protocol P
    fold f <in: Self, out: Any>

data N
    N
    satisfies: P
    satisfies: P
    fold f <in: Self, out: Any>
        N -> N
`),
        ["duplicate-satisfies"],
    )
    // The control: two DIFFERENT claims are legal, and both are checked.
    assertEquals(
        reasonsOf(`protocol P
    fold f <in: Self, out: Any>
protocol Q
    fold g <in: Self, out: Any>

data N
    N
    satisfies: P
    satisfies: Q
    fold f <in: Self, out: Any>
        N -> N
    fold g <in: Self, out: Any>
        N -> N
`),
        [],
    )
})

Deno.test("resolve: a protocol member's spec record is closed, like a fold's", () => {
    // A member is a `fold`/`map` signature, so the key set a `data` body's record
    // obeys applies to it too. Without this a member accepted any name at all —
    // the retired `properties:` and a plain typo were both silently dropped, one
    // mistake with no diagnostic between them.
    assertEquals(
        reasonsOf(`protocol P
    fold compare <in: Self, out: Any, properties: commutative>
`),
        ["unknown-spec-key"],
    )
    assertEquals(
        reasonsOf(`protocol P
    fold compare <in: Self, out: Any, bogusKey: 1>
`),
        ["unknown-spec-key"],
    )
    // The control: the keys a member does read are accepted.
    assertEquals(
        reasonsOf(`protocol P
    fold compare <in: Self, out: Any, associative>
`),
        [],
    )
})

Deno.test("elaborate: a member's signature fixes the arity the conformer must meet", () => {
    // `elaboration.md` §3.3 says a member requires "a fold `equals : Self → Bool`",
    // so a getter has not provided the binary operation the protocol names.
    const { errors } = pipeline(`protocol Eq
    fold equals <in: Self, out: Any>

data N
    N
    satisfies: Eq
    fold equals <out: Any>
        N -> N
`)
    assertEquals(errors.map((e) => e.reason), ["arity-mismatch"])
})

Deno.test("elaborate: a member's declared types bound the conformer's", () => {
    // The declared types are the rest of the signature: a member saying `out: A`
    // requires a conformer whose `out:` is a subtype of `A`. Answering with an
    // unrelated type has not provided the operation the protocol names.
    const { errors } = pipeline(`data A
    A
data B
    B

protocol P
    fold f <in: Self, out: A>

data N
    N
    satisfies: P
    fold f <in: Self, out: B>
        N -> B
`)
    assertEquals(errors.map((e) => e.reason), ["signature-mismatch"])
    // The control: a conformer whose `out:` IS the required type conforms.
    const ok = pipeline(`data A
    A

protocol P
    fold f <in: Self, out: A>

data N
    N
    satisfies: P
    fold f <in: Self, out: A>
        N -> A
`)
    assertEquals(ok.errors, [])
})

// ── A protocol member's law keys install, and union across the ancestry ─────

Deno.test("elaborate: a protocol member's law keys install on the conforming type", () => {
    // `elaboration.md` §3.3/§6.2 state the union rule, and a claim read only off
    // the operation the *conformer* declares leaves a member's record parsed,
    // validated and dropped (`overview.md` §12.122).
    const { laws, errors } = pipeline(`protocol Monoid
    fold combine <in: Self, out: Self, associative>

data Nat
    Zero
    Succ pred: Family
    fold combine <in: Self, out: Self>
        Zero -> in
        Succ :pred -> in
    satisfies: Monoid
`)
    assertEquals(errors, [])
    assertEquals(laws.all().map((l) => `${l.target}:${l.kind}`), ["combine:associative"])
})

Deno.test("elaborate: a member law and a conformer law union, neither overriding", () => {
    // The Liskov direction: re-declaring an operation may ADD a property, never
    // remove one. Both records contribute, so `E` holds two axioms.
    const { laws, errors } = pipeline(`protocol Monoid
    fold combine <in: Self, out: Self, associative>

data Nat
    Zero
    Succ pred: Family
    fold combine <in: Self, out: Self, commutative>
        Zero -> in
        Succ :pred -> in
    satisfies: Monoid
`)
    assertEquals(errors, [])
    assertEquals(laws.all().map((l) => `${l.target}:${l.kind}`).sort(), [
        "combine:associative",
        "combine:commutative",
    ])
})

Deno.test("elaborate: a child protocol's re-declaration unions its parent's laws", () => {
    // `elaboration.md` §3.3: "a member re-declared in the child keeps the
    // parent's laws and unions the child's."
    const { laws, errors } = pipeline(`protocol Monoid
    fold combine <in: Self, out: Self, associative>

protocol Group <: Monoid
    fold combine <in: Self, out: Self, commutative>

data Nat
    Zero
    Succ pred: Family
    fold combine <in: Self, out: Self>
        Zero -> in
        Succ :pred -> in
    satisfies: Group
`)
    assertEquals(errors, [])
    assertEquals(laws.all().map((l) => `${l.target}:${l.kind}`).sort(), [
        "combine:associative",
        "combine:commutative",
    ])
})

Deno.test("elaborate: the same law on a member and its conformer installs once", () => {
    // A restated claim is one obligation, not two. Without the identity test the
    // union would push the same axiom into `E` twice — `LawRegistry.declareLaw`
    // has no duplicate rule of its own.
    const { laws } = pipeline(`protocol Monoid
    fold combine <in: Self, out: Self, associative>

data Nat
    Zero
    Succ pred: Family
    fold combine <in: Self, out: Self, associative>
        Zero -> in
        Succ :pred -> in
    satisfies: Monoid
`)
    assertEquals(laws.all().map((l) => `${l.target}:${l.kind}`), ["combine:associative"])
})

Deno.test("elaborate: a conformer's own law is unchanged when no protocol is claimed", () => {
    // The control: the pre-existing path, which is what makes the four tests
    // above discriminators rather than restatements of it.
    const { laws, errors } = pipeline(`data Nat
    Zero
    Succ pred: Family
    fold combine <in: Self, out: Self, commutative>
        Zero -> in
        Succ :pred -> in
`)
    assertEquals(errors, [])
    assertEquals(laws.all().map((l) => `${l.target}:${l.kind}`), ["combine:commutative"])
})

Deno.test("elaborate: a member law the operation cannot bear is reported, not installed", () => {
    // The claim is the member's own, so it is judged against the operation's
    // signature like any other: `commutative` instantiates over two operands.
    const { laws, errors } = pipeline(`protocol Monoid
    fold unary <out: Self, commutative>

data Nat
    Zero
    Succ pred: Family
    fold unary <out: Self>
        Zero -> Zero
        Succ :pred -> Zero
    satisfies: Monoid
`)
    assertEquals(errors.map((e) => e.reason), ["invalid-law"])
    assertEquals(laws.all(), [])
})

// ── Multi-parent protocols ───────────────────────────────────────────────────

Deno.test("parse: a protocol head admits a parent list, every comma spelling once", () => {
    // A protocol's obligation set is a union of obligations, so two parents ask for
    // one thing (`design-decisions.md` §"A protocol's parents are a set; a data
    // type's is a link"). Each spelling must have exactly ONE derivation: the
    // comma's `hws` sits inside the repeated group, so a run of spaces cannot split
    // between two productions.
    for (
        const parents of [
            "Group",
            "Group, CommutativeMonoid",
            "Group,CommutativeMonoid",
            "Group ,CommutativeMonoid",
            "Group , CommutativeMonoid",
        ]
    ) {
        const source = `protocol AbelianGroup <: ${parents}\n    fold inverse <out: Self>\n`
        const forest = [...new SurfaceParse().parse(source)]
        assertEquals(forest.length, 1, `${parents} has one derivation`)
        const program = forest[0] as SurfaceProgram
        const decl = program.declarations[0] as ProtocolDecl
        assertEquals(decl.parents, parents.split(",").map((p) => p.trim()))
    }
})

Deno.test("parse: a data head still admits exactly one parent", () => {
    // The asymmetry is deliberate: a variant set is a chain's union, so a second
    // parent would have to say which chain a constructor belongs to.
    assert(
        new SurfaceParse().parseProgram(`data Child <: Parent
    X
`) !== undefined,
    )
    assertEquals(
        new SurfaceParse().parseProgram(`data Child <: P1, P2
    X
`),
        undefined,
    )
})

Deno.test("resolve: a cycle through a parent set is reported per offending parent", () => {
    assertEquals(
        reasonsOf(`protocol A <: B
    fold f <out: Self>

protocol B <: A
    fold g <out: Self>
`),
        ["parent-cycle", "parent-cycle"],
    )
    // A diamond is not a cycle: two paths to one ancestor terminate.
    assertEquals(
        reasonsOf(`protocol Root
    fold size <out: Self>

protocol L <: Root
    fold left <out: Self>

protocol R <: Root
    fold right <out: Self>

protocol Both <: L, R
    fold other <out: Self>
`),
        [],
    )
})

Deno.test("resolve: an incomparable pair declaring one member differently is a diamond mismatch", () => {
    // A difference between two parents is an ambiguity with no order to settle it,
    // unlike a chain where the nearer declaration rightly wins.
    for (
        const source of [
            // differing `out:`
            `protocol P1
    fold size <out: Self>

protocol P2
    fold size <out: Any>

protocol Both <: P1, P2
    fold other <out: Self>
`,
            // differing kind
            `protocol P1
    fold size <out: Self>

protocol P2
    map size <out: Self>

protocol Both <: P1, P2
    fold other <out: Self>
`,
            // differing arity
            `protocol P1
    fold size <in: Self, out: Self>

protocol P2
    fold size <out: Self>

protocol Both <: P1, P2
    fold other <out: Self>
`,
            // differing contract presence
            `protocol P1
    fold size <out: Self>

protocol P2
    fold size <out: Self>
        demands @self -> Zero

        self

protocol Both <: P1, P2
    fold other <out: Self>
`,
        ]
    ) {
        assertEquals(reasonsOf(source), ["diamond-mismatch"])
    }
})

Deno.test("resolve: a settled member, an agreeing pair and a chain are not diamond mismatches", () => {
    // Each is a control the rule must not fire on.
    for (
        const source of [
            // the child re-declares the member
            `protocol P1
    fold size <out: Self>

protocol P2
    fold size <out: Any>

protocol Both <: P1, P2
    fold size <out: Self>
    fold other <out: Self>
`,
            // the two parents agree
            `protocol P1
    fold size <in: Self, out: Self>

protocol P2
    fold size <in: Self, out: Self>

protocol Both <: P1, P2
    fold other <out: Self>
`,
            // a chain re-declaration is an override, not an ambiguity
            `protocol A
    fold size <out: Any>

protocol B <: A
    fold size <out: Self>

protocol C <: B
    fold other <out: Self>
`,
            // the same re-declaration reached through TWO parents — the only shape
            // that exercises the incomparability test, because `B` is `A`'s
            // descendant and so the pair is an order rather than an ambiguity
            `protocol A
    fold size <out: Any>

protocol B <: A
    fold size <out: Self>

protocol C <: B, A
    fold other <out: Self>
`,
            // two parents supplying the SAME clause kind compose
            `protocol P1
    fold size <out: Self>
        demands @self -> Zero

        self

protocol P2
    fold size <out: Self>
        demands @self -> Zero

        self

protocol Both <: P1, P2
    fold other <out: Self>
`,
        ]
    ) {
        assertEquals(reasonsOf(source), [])
    }
})

Deno.test("elaborate: a diamond's requirement is the union of both ancestries' members", () => {
    // `AbelianGroup` is the canonical multi-parent protocol: a conformer must
    // provide every member either parent's ancestry names. `commutes` is declared
    // only by the SECOND parent, so visiting one parent cannot satisfy the claim.
    const conforming = pipeline(`protocol Semigroup
    fold combine <in: Self, out: Self>

protocol Monoid <: Semigroup
    fold identity <out: Self>

protocol Group <: Monoid
    fold inverse <out: Self>

protocol CommutativeMonoid <: Semigroup
    fold commutes <in: Self, out: Self>

protocol AbelianGroup <: Group, CommutativeMonoid
    fold square <out: Self>

data Nat
    Zero
    Succ pred: Family
    fold combine <in: Self, out: Self>
        Zero -> in
        Succ :pred -> in
    fold identity <out: Self>
        Zero -> Zero
        Succ :pred -> Zero
    fold inverse <out: Self>
        Zero -> Zero
        Succ :pred -> Zero
    fold commutes <in: Self, out: Self>
        Zero -> in
        Succ :pred -> in
    fold square <out: Self>
        Zero -> Zero
        Succ :pred -> Zero
    satisfies: AbelianGroup
`)
    assertEquals(conforming.errors, [])

    // Omitting the member the SECOND parent alone declares is reported.
    const missing = pipeline(`protocol Semigroup
    fold combine <in: Self, out: Self>

protocol Monoid <: Semigroup
    fold identity <out: Self>

protocol Group <: Monoid
    fold inverse <out: Self>

protocol CommutativeMonoid <: Semigroup
    fold commutes <in: Self, out: Self>

protocol AbelianGroup <: Group, CommutativeMonoid
    fold square <out: Self>

data Nat
    Zero
    Succ pred: Family
    fold combine <in: Self, out: Self>
        Zero -> in
        Succ :pred -> in
    fold identity <out: Self>
        Zero -> Zero
        Succ :pred -> Zero
    fold inverse <out: Self>
        Zero -> Zero
        Succ :pred -> Zero
    fold square <out: Self>
        Zero -> Zero
        Succ :pred -> Zero
    satisfies: AbelianGroup
`)
    const reasons = [...new Set(missing.errors.map((e) => e.reason))]
    assertEquals(reasons, ["missing-operation"])
    assert(
        missing.errors.some((e) => e.message.includes("commutes")),
        `the reported member is the one the second parent alone declares, got: ${
            missing.errors.map((e) => e.message).join(" / ")
        }`,
    )
})

Deno.test("elaborate: a member's law reaches an operation the conformer inherits", () => {
    // An inherited operation satisfies the member — `elaboration.md` §3.3, "an
    // inherited one always wins too" — so the member's axioms attach to it. Skipping
    // the law step on the inherited path drops the axiom of every conformer that
    // inherits the operation, which is the ordinary comb-inheritance case.
    const { laws, errors } = pipeline(`protocol Monoid
    fold combine <in: Self, out: Self, associative>

data Base
    Zero
    Succ pred: Family
    fold combine <in: Self, out: Self>
        Zero -> in
        Succ :pred -> in

data Nat <: Base
    Neg
    satisfies: Monoid
`)
    assertEquals(errors, [])
    assertEquals(laws.all().map((l) => `${l.target}:${l.kind}`), ["combine:associative"])
})

Deno.test("elaborate: a claim the machinery rejected is reported once, not once per record", () => {
    // `validateLaw` has no duplicate rule, so a claim stated by both the conformer's
    // record and a member's must be judged once: `installMemberLaws` seeds its
    // dedupe with every claim the declaration stated, installed or reported.
    const { errors } = pipeline(`protocol P
    fold size <out: Self, commutative>

data Nat
    Zero
    Succ pred: Family
    fold size <out: Self, commutative>
        Zero -> Zero
        Succ :pred -> Zero
    satisfies: P
`)
    assertEquals(errors.map((e) => `${e.reason}@${e.operation}`), ["invalid-law@size"])
})

Deno.test("elaborate: a claim stated only by the member is reported once", () => {
    // The control for the test above: the conformer states nothing, so the single
    // report comes from the member and no dedupe is involved.
    const { errors } = pipeline(`protocol P
    fold size <out: Self, commutative>

data Nat
    Zero
    Succ pred: Family
    fold size <out: Self>
        Zero -> Zero
        Succ :pred -> Zero
    satisfies: P
`)
    assertEquals(errors.map((e) => `${e.reason}@${e.operation}`), ["invalid-law@size"])
})

// ── `merge` and `scan` (`surface-grammar.md` §4.7, §4.8) ─────────────────────

const COMPOSED_LIST = `data Nat
    Zero
    Succ pred: Family

data List
    Nil
    Cons head: Nat tail: Family
    map keep <out: Self>
        head :h -> h
    fold sum <out: Nat>
        Nil -> Zero
        Cons :head :tail -> head
`

const MERGE_STACK = `data Nat
    Zero
    Succ pred: Family

data Stack
    Empty
    Push value: Nat rest: Family
    fold sum <out: Nat>
        Empty -> Zero
        Push :value :rest -> rest
    fold twice <out: Self>
        Empty -> Empty
        Push :value :rest -> Push value: value rest: rest
`

Deno.test("parse: a merge's stage list admits every comma spelling once", () => {
    // The comma separator carries its own `hws` inside the repeated group, so a
    // space before, after, both or neither gives exactly one derivation — the
    // rule `surface-grammar.md` §4.6 states for a protocol's parent list.
    for (
        const stages of [
            "#twice, #sum",
            "#twice,#sum",
            "#twice ,#sum",
            "#twice , #sum",
        ]
    ) {
        const source = `${MERGE_STACK}    merge sumTwice <${stages}>\n`
        assertEquals(
            new SurfaceParse().parseToTree(source).forest.size,
            1,
            stages,
        )
    }
})

Deno.test("parse: a merge name may be PascalCase", () => {
    // A hylomorphic merge takes a seed and is a static construction, so its name
    // is PascalCase; the grammar admits both casings and resolution decides.
    assertEquals(
        new SurfaceParse().parseToTree(
            `${MERGE_STACK}    merge SumTwice <#twice, #sum>\n`,
        ).forest.size,
        1,
    )
})

Deno.test("parse: a scan names one fold, not a list", () => {
    assertEquals(
        new SurfaceParse().parseToTree(`${MERGE_STACK}    scan cum <#sum>\n`)
            .forest.size,
        1,
    )
    assertEquals(
        new SurfaceParse().parseToTree(
            `${MERGE_STACK}    scan cum <#sum, #twice>\n`,
        ).forest.size,
        0,
    )
})

Deno.test("resolve: a merge whose stages exceed the composition limits is rejected", () => {
    // Two folds are legal only as a Horner pair, which needs the inner one to
    // declare `distributive:` for the outer. Without that claim the pipeline
    // says nothing one fold with composed arms cannot.
    assertEquals(
        reasonsOf(`${MERGE_STACK}    merge both <#sum, #twice>\n`),
        ["invalid-composition"],
    )
})

Deno.test("resolve: a Horner pair is a legal composition", () => {
    assertEquals(reasonsOf(`${COMPOSED_LIST}    merge sumKept <#keep, #sum>\n`), [])
})

Deno.test("resolve: a merge stage must be a declared operation", () => {
    assertEquals(
        reasonsOf(`${MERGE_STACK}    merge bad <#nope, #sum>\n`),
        ["unknown-operation"],
    )
})

Deno.test("resolve: a merge that is not hylomorphic names its instance casing", () => {
    // A Horner pair keeps the composition legal, so the case rule is the only
    // thing left to report — one mistake, one message.
    const { reasons, message } = diagnosisOf(`${COMPOSED_LIST}    merge SumKept <#keep, #sum>\n`)
    assertEquals(reasons, ["operation-case"])
    // The remedy names the spelling, not just the rule: the case is the reader's
    // only signal for whether the operation is constructed or sent.
    assert(message.includes("`sumKept`"), message)
})

Deno.test("resolve: a scan must target a declared fold of its own type", () => {
    assertEquals(
        reasonsOf(`${MERGE_STACK}    scan cum <#nope>\n`),
        ["unknown-operation"],
    )
})

Deno.test("resolve: a scan's target must be a getter", () => {
    // A parameterised target would make the scan a method, and the `in:` value's
    // role at inner nodes is not decided.
    const source = `data Nat
    Zero
    Succ pred: Family

data Stack
    Empty
    Push value: Nat rest: Family
    fold addTo <in: Nat, out: Nat>
        Empty -> @in
        Push :value :rest -> rest
    scan cum <#addTo>
`
    assertEquals(reasonsOf(source), ["scan-target"])
})

Deno.test("elaborate: a merge elaborates to a composition of its stages", () => {
    const { operations, opRegistry } = pipeline(
        `${COMPOSED_LIST}    merge sumKept <#keep, #sum>\n`,
    )
    const merged = operations.find((op) => op.name === "sumKept")
    assert(merged !== undefined)
    // Composition, not fusion: both stage definitions appear in the emitted term,
    // applied in turn, so each stage traverses.
    assert(
        merged.definition.includes("#sum") || merged.definition.includes("fold"),
        merged.definition,
    )
    assert(merged.definition.includes(") (e)"), merged.definition)
    assertEquals(String(opRegistry.unique("sumKept")?.resultType), "Nat")
})

Deno.test("elaborate: a merge installs in `Ω` with its stages' composed type", () => {
    const { ok, opRegistry } = pipeline(
        `${COMPOSED_LIST}    merge sumKept <#keep, #sum>\n`,
    )
    assertEquals(ok, true)
    // The composition's parameter is the receiver and its result is the LAST
    // stage's, which is why a two-fold merge lands on the outer fold's type.
    assertEquals(String(opRegistry.unique("sumKept")?.paramTypes[0]), "List")
    assertEquals(String(opRegistry.unique("sumKept")?.resultType), "Nat")
})

Deno.test("elaborate: a scan reports the carrier it cannot state", () => {
    // A scan's traversal is decided; the sequence it yields has no type the
    // calculus can name, so the declaration resolves and elaboration says so
    // rather than installing a term that means something else.
    const { errors } = pipeline(`${MERGE_STACK}    scan cum <#sum>\n`)
    assertEquals(errors.map((e) => `${e.reason}@${e.operation}`), [
        "not-well-formed@cum",
    ])
    assert(errors[0]!.message.includes("array"), errors[0]!.message)
})

// ── `unfold` in a `data` body (`surface-grammar.md` §4.9) ─────────────────────

const UNFOLD_LIST = `data Nat
    Zero
    Succ pred: Family

data NatList
    Nil
    Cons head: Nat rest: Family
`

Deno.test("parse: an unfold arm is a seed variant head with a payload", () => {
    // The head names a variant of the SEED type and the body is the payload that
    // builds the declaring type's fields for that seed. One derivation: there is
    // no optional guard for the arm to be read two ways.
    const source = `${UNFOLD_LIST}    unfold Grow <in: Nat>
        Zero -> Nil
        Succ :pred -> Cons head: in rest: pred
`
    assertEquals(new SurfaceParse().parseToTree(source).forest.size, 1)
})

Deno.test("parse: an unfold arm carries no guard", () => {
    // A `|` in an arm body would be the shape a guard had. It parses as the
    // operator it is, which `T-Unfold` has no rule for, so an arm can hold only
    // the payload — the variant that selected the arm is the condition.
    const program = new SurfaceParse().parseProgram(
        `${UNFOLD_LIST}    unfold Grow <in: Nat>
        Zero -> Nil
        Succ :pred -> Cons head: in rest: pred
`,
    )
    assert(program !== undefined)
    const data = program.declarations.find(
        (d): d is DataDecl => d.kind === "data" && d.name === "NatList",
    )
    const unfold = data?.items.find((item) => item.kind === "unfoldDecl")
    assert(unfold?.kind === "unfoldDecl")
    assertEquals(unfold.arms.length, 2)
    assertEquals("guard" in unfold.arms[0]!, false)
})

Deno.test("resolve: an unfold must cover every SEED variant", () => {
    // **This is the totality rule, and it is decidable.** A seed is always one of
    // its type's variants, so one arm per variant is total by construction. Missing
    // one leaves a seed shape with no result, and the checker knows that without
    // evaluating anything.
    const source = `${UNFOLD_LIST}    unfold Grow <in: Nat>
        Zero -> Nil
`
    assertEquals(reasonsOf(source), ["incomplete-arms"])
})

Deno.test("resolve: an unfold arm must name a SEED variant", () => {
    // The head is a pattern over the seed, not a choice of what to build, so a
    // target variant's name is `unknown-variant` here.
    const source = `${UNFOLD_LIST}    unfold Grow <in: Nat>
        Zero -> Nil
        Succ :pred -> Cons head: in rest: pred
        Nil -> Nil
`
    assertEquals(reasonsOf(source), ["unknown-variant"])
})

Deno.test("resolve: an unfold handles each seed variant once", () => {
    // One arm per seed variant, so a declaration is a function on the seed's shape
    // and reading it never depends on which arm came first.
    const source = `${UNFOLD_LIST}    unfold Grow <in: Nat>
        Zero -> Nil
        Succ :pred -> Cons head: in rest: pred
        Succ :pred -> Nil
`
    assertEquals(reasonsOf(source), ["duplicate-arm"])
})

Deno.test("resolve: a seed with no variants cannot key an unfold", () => {
    // A seed with no variant set has no case split, so there is no finite set to be
    // exhaustive over and the construct could not be shown total. `Family` is the
    // reachable instance: it is a recursive position, never a carrier with variants,
    // and `validateSpec` already rejects it as a seed type — the two rules agree,
    // which is why the signature is checked twice rather than trusted once.
    const source = `${UNFOLD_LIST}    unfold Grow <in: Family>
        Nil -> Nil
`
    assertEquals(reasonsOf(source), ["unknown-type"])
})

Deno.test("resolve: an unfold with no `in:` is rejected", () => {
    // An unfold takes a seed: `lc.md` §2.2's term grammar is `unfold [T] s {…}`
    // and `T-Unfold-Data` premises one, so a seedless form has no rule to emit
    // into. A prior revision of this file asserted the opposite (a "constant
    // constructor"); that shape does not exist in the calculus and is withdrawn
    // in `elaboration.md` §3.1.
    const source = `${UNFOLD_LIST}    unfold Identity
        Nil -> Nil
`
    assertEquals(reasonsOf(source), ["invalid-composition"])
})

Deno.test("resolve: a data unfold declares no `out:`", () => {
    // The result is the declaring type. An `out:` could only ever say `Family`,
    // which no arm can produce, so accepting it would leave the declaration
    // asserting something false and ignoring it would leave the author thinking
    // they had chosen.
    const written = `${UNFOLD_LIST}    unfold Grow <in: Nat, out: Family>
        Zero -> Nil
        Succ :pred -> Cons head: in rest: pred
`
    assertEquals(reasonsOf(written), ["invalid-field-type"])
    const omitted = `${UNFOLD_LIST}    unfold Grow <in: Nat>
        Zero -> Nil
        Succ :pred -> Cons head: in rest: pred
`
    assertEquals(reasonsOf(omitted), [])
})

Deno.test("resolve: an unfold arm's payload is resolved against the arm's scope", () => {
    // The head's binders are the seed variant's fields, so they are what the
    // payload may read. A name the head did not bind is an error here rather than
    // a term that fails later in the core.
    const source = `${UNFOLD_LIST}    unfold Grow <in: Nat>
        Zero -> Nil
        Succ :pred -> Cons head: absent rest: pred
`
    assertEquals(reasonsOf(source).includes("unknown-operation"), true)
})

Deno.test("parse: an unfold's name is PascalCase and a fold's is camelCase", () => {
    // The casing is a property of the DECLARATION, and the grammar owns it: an
    // unfold CONSTRUCTS, so it is named the way a type is; a fold is SENT to a
    // value that already exists, so it is a camelCase message. Each is enforced
    // at its own lexeme, so the wrong spelling is unspellable there rather than
    // parsed and then rejected — the two forms are different declarations, not
    // one declaration with a casing mistake.
    const unfoldLower = `${UNFOLD_LIST}    unfold range <in: Nat>
        Zero -> Nil
        Succ :pred -> Cons head: in rest: pred
`
    assertEquals(new SurfaceParse().parseToTree(unfoldLower).forest.size, 0)

    const unfoldUpper = `${UNFOLD_LIST}    unfold Range <in: Nat>
        Zero -> Nil
        Succ :pred -> Cons head: in rest: pred
`
    assertEquals(new SurfaceParse().parseToTree(unfoldUpper).forest.size, 1)

    const foldUpper = `${UNFOLD_LIST}    fold Size <out: Nat>
        Nil -> Zero
        Cons :head :rest -> head
`
    assertEquals(new SurfaceParse().parseToTree(foldUpper).forest.size, 0)
})

Deno.test("resolve: a merge can compose an unfold, which is its sharpest shape", () => {
    // An unfold is a stage like any other, and fusing one with a fold is what a
    // merge exists for (`overview.md`'s `merge Total <#From, #sum>`). Both the
    // stage reference and the operation table have to admit it, or the one
    // composition the construct is *for* is unspellable.
    const source = `data Nat
    Zero
    Succ pred: Family

data NatList
    Nil
    Cons head: Nat rest: Family

    fold sum <out: Nat>
        Nil -> Zero
        Cons :head :rest -> head

    unfold Range <in: Nat>
        Zero -> Nil
        Succ :pred -> Cons head: in rest: pred

    merge Total <#Range, #sum>
`
    assertEquals(reasonsOf(source), [])

    // A PascalCase stage reference parses, so a wrong stage is a resolver
    // diagnostic rather than a parse failure with no remedy.
    const unknown = `${source}    merge Other <#Range, #nope>\n`
    assertEquals(reasonsOf(unknown).includes("unknown-operation"), true)
})

Deno.test("resolve: an unfold arm head binds the SEED variant's fields", () => {
    // The head is a field pattern over the seed, so its arity is the seed variant's
    // — the same rule a fold's arm has, one type over. A target-keyed head could not
    // check this: it bound the whole seed as one value, so the count said nothing.
    const missing = `${UNFOLD_LIST}    unfold Grow <in: Nat>
        Zero -> Nil
        Succ -> Cons head: Zero rest: Nil
`
    assertEquals(reasonsOf(missing), ["arity-mismatch"])

    const extra = `${UNFOLD_LIST}    unfold Grow <in: Nat>
        Zero :x -> Nil
        Succ :pred -> Cons head: in rest: pred
`
    assertEquals(reasonsOf(extra), ["arity-mismatch"])
})

Deno.test("resolve: an unfold payload may name the seed or the arm's binder", () => {
    // Both positions are ordinary expressions in the arm's scope, which is the
    // head's binders plus `in` when the declaration takes a seed. The two are not
    // interchangeable in meaning: `in` is the whole seed, and a binder is one of its
    // parts. `head: in` puts this seed in the field, while `head: pred` puts the
    // predecessor there and builds a list shifted down by one — so the choice is a
    // semantic one the checker must allow both of, not a spelling it can pick for
    // the author.
    const wholeSeed = `${UNFOLD_LIST}    unfold Range <in: Nat>
        Zero -> Nil
        Succ :pred -> Cons head: in rest: pred
`
    assertEquals(reasonsOf(wholeSeed), [])
    const predecessor = `${UNFOLD_LIST}    unfold Range <in: Nat>
        Zero -> Nil
        Succ :pred -> Cons head: pred rest: pred
`
    assertEquals(reasonsOf(predecessor), [])
})

Deno.test("resolve: an unfold payload reads nothing the arm did not bind", () => {
    // The scope is the head's binders plus `@in`. A name the arm did not bind is an
    // error at the reference, rather than a term the core would fail on later.
    const unbound = `${UNFOLD_LIST}    unfold Range <in: Nat>
        Zero -> Nil
        Succ :pred -> Cons head: absent rest: pred
`
    assertEquals(reasonsOf(unbound).includes("unknown-operation"), true)

    // `@in` is bound — it names the whole seed — so a payload may read it.
    const bound = `${UNFOLD_LIST}    unfold Range <in: Nat>
        Zero -> Nil
        Succ :pred -> Cons head: @in rest: pred
`
    assertEquals(reasonsOf(bound), [])
})

Deno.test("elaborate: a data unfold emits and installs the core term", () => {
    // `lc.md` §5.4's `T-Unfold-Data` is implemented and `Ω` admits a
    // construction-named operation, so the emission installs: `unfold [T] s {Cᵢ(x⃗)
    // → bᵢ}` with the seed as the lambda's parameter and the declaring type as the
    // annotation. That is the whole difference from a fold — an unfold is
    // CONSTRUCTED rather than sent to a value that already exists.
    const { operations, errors } = pipeline(`${UNFOLD_LIST}    unfold Range <in: Nat>
        Zero -> Nil
        Succ :pred -> Cons head: @in rest: pred
`)
    assertEquals(errors, [])
    const emitted = operations.find((op) => op.name === "Range")
    assert(emitted !== undefined, "the unfold must elaborate to an operation")
    assert(
        emitted.definition.includes("unfold [NatList]"),
        emitted.definition,
    )
    // One arm per SEED variant, in the core's `Name(bindings) → body` form — the
    // arrow, not a colon (`lc.md` §2.2's `unfoldProd`).
    assert(emitted.definition.includes("Zero()→"), emitted.definition)
    assert(emitted.definition.includes("Succ(pred)→"), emitted.definition)
    // `@in` is the whole seed, which is the lambda's parameter.
    assert(emitted.definition.includes("Cons(seed, pred)"), emitted.definition)
})
