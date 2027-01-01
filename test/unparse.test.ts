/**
 * Unparse round-trip tests — `parseToTree` → `Grammar.unparse` → compare.
 *
 * `Grammar.unparse` reconstructs source from spans (`UnparsePass.defaultHandler`
 * slices `node.span`), so it is faithful exactly when a root's span covers the
 * text it denotes. Every pass defines `start()` as `programProd`/`exprProd`,
 * both `@rule` productions, so input the pass ACCEPTED always yields one root
 * spanning the whole input — that is the property under test, for the surface
 * and the core alike (`design-decisions.md` §"A derivation tree records spans,
 * and the forest records the verdict").
 *
 * Every case asserts the forest size FIRST. An empty forest means the pass
 * rejected the input, and then there is no spanning tree to unparse: the
 * comparison would fail for a reason that has nothing to do with round-tripping
 * (`overview.md` §12.55, §12.129).
 */

import { assert, assertEquals } from "@std/assert"
import {
    type DerivationTree,
    EvalErrorValue,
    LCEval,
    LCTypeCheck,
    SurfaceParse,
    TypeEnv,
    ValueEnv,
} from "../src/index.ts"
import { createTestFixtures } from "./fixtures.ts"

/**
 * The one root of `trees` whose span covers the whole input, or `undefined`.
 *
 * A spanning root is the round-trip's precondition, so a missing one is worth
 * reporting distinctly from a wrong unparsed string: the first means the pass
 * did not accept the input, the second means a production's span is off.
 */
function spanningRoot(
    trees: readonly DerivationTree[],
    source: string,
): DerivationTree | undefined {
    return trees.find((t) => t.root.span.start === 0 && t.root.span.end === source.length)
}

/** Every root's label and span — the diagnostic when no root spans. */
function describeRoots(trees: readonly DerivationTree[]): string {
    return trees
        .map((t) => `${t.root.label}[${t.root.span.start},${t.root.span.end})`)
        .join(", ")
}

// ── The surface half ────────────────────────────────────────────────────────

/**
 * Programs whose spans are representative: a declaration with a recursive
 * `Family` field and a fold (the corpus's own shape), two declarations where
 * one inherits, and the non-`data` declaration forms the surface admits.
 */
const SURFACE_PROGRAMS: Record<string, string> = {
    "a data declaration with a fold": `data Nat
    Zero
    Succ pred: Family

    fold size <out: Nat>
        Zero -> Zero
        Succ :pred -> Succ pred: pred
`,
    "two data declarations, one inheriting": `data List
    Nil
    Cons head: Any rest: Family

data IntList <: List
    Neg
`,
    "a protocol with a member": `protocol Monoid
    fold combine <in: Self, out: Self>
`,
    "a data declaration satisfying a protocol": `protocol Monoid
    fold combine <in: Self, out: Self>

data Pair
    P a: Any b: Any
    satisfies: Monoid
`,
    "a map with a marked transform parameter": `data Pair
    P a: Any b: Any

    map swap <out: Pair>
        a :b -> b
`,
}

for (const [label, source] of Object.entries(SURFACE_PROGRAMS)) {
    Deno.test(`unparse: the surface round-trips ${label}`, () => {
        const grammar = new SurfaceParse()
        const { forest, trees } = grammar.parseToTree(source)

        // The precondition: the program parsed. Without this the comparison
        // below could only report "no tree to compare", not a span defect.
        assertEquals(forest.size, 1, "the program must parse exactly once")

        const root = spanningRoot(trees, source)
        assert(root, `no derivation root spans the program: ${describeRoots(trees)}`)

        assertEquals(grammar.unparse(root), source)
    })
}

// ── The core half ───────────────────────────────────────────────────────────

/**
 * One term per expression form the core's grammar admits, each well FORMED, so
 * the pass accepts them and a spanning root exists: a lambda, a `let`, a
 * zero-field construction, a qualified construction (`#T C(…)`), a
 * one-argument construction, and a fold with a handler per variant.
 *
 * `createTestFixtures()` registers `Nat` as `Zero`/`Succ(pred: Family)`, so
 * `Succ(Zero())` is the recursive position's inhabitant. The registry must be
 * attached before parsing: without it `Nat` is unknown, the variant branch
 * fails, and every term looks like a parse rejection.
 */
const CORE_TERMS: Record<string, string> = {
    "a lambda": `\\x:Nat. x`,
    "a let": `let x:Nat = Zero() in x`,
    "a zero-field construction": "Zero()",
    "a qualified construction": "#Nat Zero()",
    "a recursive-field construction": "Succ(Zero())",
    "a fold with a handler per variant":
        "fold [Nat] Zero() { Zero() -> Zero(), Succ(pred) -> pred }",
}

for (const [label, source] of Object.entries(CORE_TERMS)) {
    Deno.test(`unparse: the core round-trips ${label}`, () => {
        const { registry } = createTestFixtures()
        const grammar = new LCTypeCheck().setRegistry(registry)
        const { forest, trees } = grammar.parseToTree(source)

        assertEquals(forest.size, 1, "the term must type-check exactly once")

        const root = spanningRoot(trees, source)
        assert(root, `no derivation root spans the term: ${describeRoots(trees)}`)

        assertEquals(grammar.unparse(root), source)
    })
}

// ── The rejected half ───────────────────────────────────────────────────────

/**
 * An ill-formed term has no spanning root, and that is a statement about the
 * tree rather than about `unparse`: the forest is empty (the pass rejected the
 * term) and only fragment roots remain.
 *
 * The cases are well-formed SYNTAX the pass declines — a non-function applied,
 * self-application, a wrong arity — which is the boundary between a parse
 * rejection and a typing one. Recorded so the distinction is pinned rather than
 * rediscovered: a round-trip is a claim about accepted input.
 */
const REJECTED_TERMS: Record<string, string> = {
    "applying a value that is not a function": "Zero() Zero()",
    "self-application": `\\x:Nat. x x`,
    "a construction with the wrong arity": "Succ(Zero(), Zero())",
}

for (const [label, source] of Object.entries(REJECTED_TERMS)) {
    Deno.test(`unparse: ${label} leaves no spanning root`, () => {
        const { registry } = createTestFixtures()
        const grammar = new LCTypeCheck().setRegistry(registry)
        const { forest, trees } = grammar.parseToTree(source)

        // The pass's RESULT lives in the forest, and it is empty here.
        assertEquals(forest.size, 0, "the term must be rejected")

        // No tree covers it, though the syntax parsed far enough to record
        // fragment productions — which is what makes an empty forest a poor
        // diagnostic on its own (`overview.md` §12.55).
        assertEquals(
            spanningRoot(trees, source),
            undefined,
            "a rejected term must not produce a spanning root",
        )
        assert(
            trees.length > 0,
            "fragment productions are recorded; the tree is not empty, only unspanning",
        )
    })
}
// ── The span an evaluation failure carries ─────────────────────────────────

/**
 * A handler body that fails to EVALUATE: `Nope` names no variant, so the
 * construction cannot be built.
 *
 * The two passes disagree about this term, and the disagreement is measured:
 * `LCTypeCheck` rejects the whole fold (0 types, and no spanning root at all),
 * while `LCEval` accepts the term and reports a failure value. So this is a
 * failure only the evaluator reaches, and only the evaluator can locate — the
 * checker has no tree over the term to point into.
 *
 * That is what makes the tests below worth having: an `EvalErrorValue` is a
 * VALUE, so a caller holding it can name the region that failed instead of the
 * whole definition.
 */
const FAILING_HANDLER = "fold [Nat] Zero() { Zero() -> Nope(), Succ(pred) -> pred }"

Deno.test("unparse: an evaluation failure names the region it happened in", () => {
    const { registry } = createTestFixtures()
    const evaluator = new LCEval().setRegistry(registry)
    const values = [...evaluator.parseWith(FAILING_HANDLER, new ValueEnv())]

    // A failure is a value, not an empty forest: the term was accepted.
    assertEquals(values.length, 1)

    const value = values[0]
    assert(
        value instanceof EvalErrorValue,
        `expected an evaluation failure, got ${value?.constructor.name}`,
    )
    assertEquals(value.message, "unknown variant: Nope")

    // The site names the smallest region the evaluator could attribute the
    // failure to — the replayed handler body — so it reads back to the failing
    // text rather than to the whole fold.
    assert(value.site, "the failure must carry the region it happened in")
    assertEquals(
        value.site.source.slice(value.site.span.start, value.site.span.end),
        "Nope()",
    )
})

// ── Every failure site is inside the spanning tree ─────────────────────────

Deno.test("unparse: a failure's site lies inside a spanning root of its term", () => {
    // The two halves of this issue fit together: the tree covers the term, and
    // the failure points inside it. A span the tree does not contain would be
    // unusable for a diagnostic even though both facts held separately.
    const { registry } = createTestFixtures()
    const evaluator = new LCEval().setRegistry(registry)

    const { trees } = evaluator.parseToTree(FAILING_HANDLER)
    const root = spanningRoot(trees, FAILING_HANDLER)
    assert(root, `no derivation root spans the term: ${describeRoots(trees)}`)

    const values = [...evaluator.parseWith(FAILING_HANDLER, new ValueEnv())]
    const value = values[0]
    assert(value instanceof EvalErrorValue && value.site)

    assert(
        value.site.span.start >= root.root.span.start &&
            value.site.span.end <= root.root.span.end,
        `the failure span [${value.site.span.start},${value.site.span.end}) is outside ` +
            `the term's [${root.root.span.start},${root.root.span.end})`,
    )
})

// ── Every entry point reads the same text ──────────────────────────────────

Deno.test("unparse: every entry point parses a fold the same way", () => {
    // A handler body is re-parsed by `_forward`, which needs the parse's own
    // source text. The engine has three entry points and they do not share a
    // driver, so each must record it — a fold is the term that exposes a
    // missing one, because its body is the span being re-parsed.
    const { registry } = createTestFixtures()
    const source = "fold [Nat] Zero() { Zero() -> Zero(), Succ(pred) -> Zero() }"
    const types = (checker: LCTypeCheck) => [...checker.parseWith(source, new TypeEnv())].length

    assertEquals(types(new LCTypeCheck().setRegistry(registry)), 1, "parseWith")
    assertEquals(
        new LCTypeCheck().setRegistry(registry).parseToTree(source).forest.size,
        1,
        "parseToTree",
    )
    assertEquals(
        [...new LCTypeCheck().setRegistry(registry).parse(source)].length,
        1,
        "parse — the base entry point, which drives start() directly",
    )
})

// ── A nested re-parse restores the enclosing window ─────────────────────────

Deno.test("unparse: a nested handler body's failure names the inner region", () => {
    // The outer fold's handler body is ITSELF a fold. The outer replay switches
    // the source text and offset to its own body; the inner replay does the
    // same again. When the inner one finishes it must restore the outer's
    // window, or the outer's attribution reads the wrong text and reports a
    // slice that is not where the failure happened.
    const { registry } = createTestFixtures()
    const source = "fold [Nat] Zero() { Zero() -> fold [Nat] Zero() " +
        "{ Zero() -> Nope(), Succ(pred) -> pred }, Succ(pred) -> pred }"

    const values = [...new LCEval().setRegistry(registry).parseWith(source, new ValueEnv())]
    assertEquals(values.length, 1)

    const value = values[0]
    assert(value instanceof EvalErrorValue && value.site)
    assertEquals(value.message, "unknown variant: Nope")
    assertEquals(
        value.site.source.slice(value.site.span.start, value.site.span.end),
        "Nope()",
    )
})

// ── Every replay window attaches its own source and span ────────────────────
//
// A failure raised inside a replayed body names a variant, not a span, so the
// window that replayed it is the only thing that can supply one. Each of the
// three below is a DIFFERENT window from the fold handlers above — a closure
// application, a cofold handler, and a direct observation — and each reports
// the region it actually replayed rather than an enclosing one.

/** Evaluate `source` and assert the single value is a failure with this site slice. */
function attributionOf(source: string): string {
    const { registry } = createTestFixtures()
    const values = [...new LCEval().setRegistry(registry).parseWith(source, new ValueEnv())]
    assertEquals(values.length, 1, "a failure is a value, not an empty forest")
    const value = values[0]
    assert(
        value instanceof EvalErrorValue,
        `expected an evaluation failure, got ${value?.constructor.name}`,
    )
    assertEquals(value.message, "unknown variant: Nope")
    assert(value.site, "the failure must carry the region it happened in")
    return value.site.source.slice(value.site.span.start, value.site.span.end)
}

Deno.test("unparse: an applied closure's failure names the closure body", () => {
    // The closure was captured with its own input and body span, so applying it
    // opens a window narrower than any enclosing fold's handler.
    assertEquals(attributionOf(`(\\x:Nat. Nope()) Zero()`), "Nope()")
})

Deno.test("unparse: a cofold handler's failure names the handler body", () => {
    const scrutinee = "(unfold [Stream] Zero() { head -> self, tail -> self })"
    assertEquals(
        attributionOf(`cofold [Stream] ${scrutinee} { head(h) -> Nope() }`),
        "Nope()",
    )
})

Deno.test("unparse: a direct observation's failure names the generator body", () => {
    // The generator's span indexes into the codata value's own input, which can
    // be a different source than the enclosing parse.
    assertEquals(
        attributionOf("(unfold [Stream] Zero() { head -> Nope(), tail -> self }).head"),
        "Nope()",
    )
})
