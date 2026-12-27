/**
 * The spec record's key set and the law claims it carries.
 *
 * A law is a **claim key**, so these tests sit between the two judgements the
 * pipeline makes about one. Resolution owns *which keys the record reads* — a key
 * it does not read is a spelling mistake — while elaboration owns *whether the
 * claim fits the operation*, which needs `Ω` and therefore the signature. A test
 * that asserted one for the other would pass for the wrong reason.
 */

import { assert, assertEquals } from "@std/assert"
import { SurfaceParse } from "../src/surface/index.ts"
import { resolveProgram } from "../src/surface/resolve.ts"
import { elaborateProgram, type ElaborationResult } from "../src/surface/elaborate.ts"
import { REF_SPEC_KEYS, SPEC_KEYS } from "../src/surface/spec_keys.ts"

/**
 * `Nat` with a binary `add` and a unary `size`.
 *
 * Both are needed. `add` is the operation an arity-2 schema fits, so a
 * well-formed `commutative` is stated over it; `size` is unary, so the same claim
 * against it is the one shape the *record* cannot reject — arity is a fact about
 * `Ω`, not about the spec.
 */
const NAT = `data Nat
    Zero
    Succ pred: Family

    fold add <in: Nat, out: Nat>
        Zero -> @in
        Succ :pred -> Succ pred: pred
`

/** The claims under test, stated over the binary `add`. */
function onAdd(claims: string): string {
    return NAT.replace("fold add <in: Nat, out: Nat>", `fold add <in: Nat, out: Nat, ${claims}>`)
}

/** The same claims stated over the unary `size`, for the arity check. */
function onSize(claims: string): string {
    return `${NAT}
    fold size <out: Nat, ${claims}>
        Zero -> Zero
        Succ :pred -> Zero
`
}

function parsed(source: string) {
    const ast = new SurfaceParse().parseProgram(source)
    assert(ast !== undefined, `did not parse:\n${source}`)
    return ast
}

/** The resolution verdict, as its distinct reasons. */
function reasonsOf(source: string): string[] {
    return [...new Set(resolveProgram(parsed(source)).errors.map((e) => e.reason))]
}

function elaborate(source: string): ElaborationResult {
    return elaborateProgram(parsed(source))
}

/** The messages a source produces across both passes. */
function messagesOf(source: string): string[] {
    const ast = parsed(source)
    return [...resolveProgram(ast).errors, ...elaborateProgram(ast).errors].map((e) => e.message)
}

// ── The closed key set ──────────────────────────────────────────────────────

Deno.test("resolve: a key the record does not read is reported", () => {
    // The key dispatch falls through to an expression, so before the closure an
    // unknown name reached the AST and was dropped with no diagnostic at all.
    assertEquals(reasonsOf(onAdd("bogusKey")), ["unknown-spec-key"])
})

Deno.test("resolve: an unknown key suggests the nearest declared key", () => {
    // A misspelt law is the commonest case, and every law name is one edit away
    // from another, so the hint is what makes the diagnostic actionable.
    const [message] = messagesOf(onAdd("commutive"))
    assert(message?.includes("did you mean `commutative`"), message)
})

Deno.test("resolve: `properties:` is retired, and the remedy is the flat form", () => {
    assertEquals(reasonsOf(onAdd("properties: (commutative)")), ["unknown-spec-key"])
    // A retired spelling needs the restructure named, not a "did you mean".
    const [message] = messagesOf(onAdd("properties: (commutative)"))
    assert(message?.includes("written as its own claim"), message)
})

Deno.test("resolve: a reference-taking key with no value is reported", () => {
    // `aux` is a scheme opt-in *and* names the companion the scheme reads, so a
    // bare occurrence states no operand. Without this it is the one key that is
    // both a legal flag and a legal reference, and neither check fires.
    assertEquals(reasonsOf(onSize("aux")), ["invalid-law"])
})

Deno.test("resolve: a misspelt key with nothing in common gets no suggestion", () => {
    // A flat edit-distance bound suggests `in` for `zzz`, because a three-letter
    // word is within three edits of almost anything — and a wrong hint reads as
    // the answer. The bound scales with the name's length instead.
    const [message] = messagesOf(onAdd("zzz"))
    assert(!message?.includes("did you mean"), message)
})

Deno.test("resolve: an unknown key is reported even when it is repeated", () => {
    // The key comes before the multiplicity check: reporting only the duplicate
    // leaves the name itself unexplained, which is the defect the closure fixes.
    assertEquals(reasonsOf(onAdd("bogusKey, bogusKey")), ["unknown-spec-key"])
})

Deno.test("resolve: every key the record reads is accepted", () => {
    // The positive control for the closure: a set that rejected everything would
    // pass the three tests above.
    assertEquals(reasonsOf(onSize("para, histo, aux: #add, commutative")), [])
})

// ── A claim's shape follows from its kind ───────────────────────────────────

Deno.test("resolve: a repeated law is one `duplicate-law`, not a spec-key duplicate", () => {
    // A law key is a *claim*, so a repeat reads as two assertions rather than as
    // a typo — and one mistake keeps one message.
    assertEquals(reasonsOf(onAdd("commutative, commutative")), ["duplicate-law"])
})

Deno.test("elaborate: a flag law takes no argument", () => {
    // The grammar builds the value for the key's shape, so `commutative: Zero`
    // parses as an expression and reaches `Ω` as a claim with an argument. The
    // schema is what rejects it: `commutative` instantiates over no argument.
    const result = elaborate(onAdd("commutative: Zero"))
    assertEquals(result.errors.map((e) => e.reason), ["invalid-law"])
    assertEquals(result.laws.lookup("add"), [])
})

Deno.test("elaborate: a term-taking law requires a term", () => {
    // `identity` instantiates a schema's element, so a bare flag states nothing.
    const result = elaborate(onAdd("identity"))
    assertEquals(result.errors.map((e) => e.reason), ["invalid-law"])
    assertEquals(result.laws.lookup("add"), [])
})

Deno.test("resolve: a term-taking law rejects a reference", () => {
    // `#name` denotes an operation, and a law's element is a value. The whole
    // program is a no-parse because the reference arm is unreachable for this
    // key — which is the shape saying the two spellings are distinct.
    assertEquals(new SurfaceParse().parseProgram(onAdd("identity: #add")), undefined)
})

Deno.test("resolve: a term-taking law accepts a term", () => {
    assertEquals(reasonsOf(onAdd("identity: Zero")), [])
})

Deno.test("resolve: a term argument's names are resolved", () => {
    // The argument is an ordinary expression, so it is walked like one rather
    // than accepted as opaque text.
    assertEquals(reasonsOf(onAdd("identity: Nonexistent")), ["unknown-constructor"])
})

Deno.test("resolve: an operation-taking law's argument must name an operation", () => {
    assertEquals(reasonsOf(onAdd("distributive: #nope")), ["unknown-operation"])
})

Deno.test("resolve: a declared operation satisfies an operation argument", () => {
    assertEquals(reasonsOf(onAdd("distributive: #add")), [])
})

Deno.test("resolve: `distributive` takes a `#name`, not a bare name", () => {
    // A bare name falls through to the expression production, so admitting it
    // would give one argument two spellings — and only one of them is the
    // reference form the other operation-taking keys use.
    assertEquals(new SurfaceParse().parseProgram(onAdd("distributive: add")), undefined)
})

// ── Installation ────────────────────────────────────────────────────────────

Deno.test("elaborate: a well-formed claim installs as `asserted`", () => {
    // `asserted` is the honest tier: validated structurally, not yet screened
    // against samples (`elaboration.md` §6.1).
    const result = elaborate(onAdd("associative, commutative, identity: Zero"))
    assertEquals(result.ok, true)
    const installed = result.laws.lookup("add")
    assertEquals(installed.map((l) => l.kind), ["associative", "commutative", "identity"])
    assertEquals(installed.map((l) => l.provenance), ["asserted", "asserted", "asserted"])
})

Deno.test("elaborate: a claim's target is the operation that declared it", () => {
    // The target is what `E` is keyed by, so reading it back is what proves the
    // claim is reachable rather than merely parsed.
    const installed = elaborate(onAdd("commutative")).laws.all()
    assert(installed.length === 1, JSON.stringify(installed))
    assertEquals(installed[0]?.target, "add")
})

Deno.test("elaborate: a claim the operation's arity contradicts is `invalid-law`", () => {
    // `commutative` is an arity-2 schema and `size` is unary. This is the check
    // the record cannot make: it needs the signature `Ω` holds.
    const result = elaborate(onSize("commutative"))
    assertEquals(result.ok, false)
    assertEquals(result.errors.map((e) => e.reason), ["invalid-law"])
    assertEquals(result.errors[0]?.operation, "size")
})

Deno.test("elaborate: an `invalid-law` still installs the operation", () => {
    // A rejected *claim* says nothing about the definition, so withholding the
    // operation would make every later body calling it fail as undeclared —
    // blaming the wrong declaration for the absence.
    const result = elaborate(onSize("commutative"))
    assert(result.operations.some((o) => o.name === "size"), "size must still be installed")
})

Deno.test("elaborate: an `invalid-law` installs no claim", () => {
    assertEquals(elaborate(onSize("commutative")).laws.lookup("size"), [])
})

Deno.test("elaborate: `distributive` installs the operation it names", () => {
    // The relational kinds carry the partner's name into `E`, which is what a
    // fusion rule would later consult.
    const result = elaborate(onAdd("distributive: #add"))
    assertEquals(result.ok, true)
    assertEquals(
        result.laws.lookup("add").map((l) => [l.kind, l.argument]),
        [["distributive", "add"]],
    )
})

Deno.test("elaborate: a term argument reaches `E` as LC source", () => {
    // `LawDecl.argument` is concrete syntax in the same form as a definition, so
    // a nullary construction arrives with its carrier named — the spelling every
    // other emitted construction uses.
    const result = elaborate(onAdd("identity: Zero"))
    assertEquals(result.ok, true)
    assertEquals(result.laws.lookup("add").map((l) => l.argument), ["#Nat Zero()"])
})

Deno.test("elaborate: a term argument that does not type is `invalid-law`", () => {
    // The argument is checked by the core's own checker, so a term naming nothing
    // is caught here rather than stored as text nothing can evaluate.
    const result = elaborate(onAdd("identity: Nonexistent"))
    assertEquals(result.errors.map((e) => e.reason), ["invalid-law"])
    assertEquals(result.laws.lookup("add"), [])
})

Deno.test("elaborate: the operation without a claim contributes none", () => {
    // The control for the tests above: `size` carries no claims, so `E` holds
    // only what `add` declared.
    assertEquals(elaborate(onSize("commutative")).laws.lookup("size"), [])
})

// ── A map carries claims too ────────────────────────────────────────────────

Deno.test("elaborate: a map installs its claims like a fold's", () => {
    // Both are operations, so both take the same claim set — the parity
    // `surface-grammar.md` §2.10 states. `involutory` is the arity-1 kind a map
    // can actually claim: a map has one parameter, so the arity-2 schemas do not
    // fit it (`SCHEMA_ARITY`).
    const result = elaborate(`${NAT}
data List
    Nil
    Cons head: Nat rest: Family

    map inc <out: List, involutory>
        head :h -> Succ pred: h
`)
    assertEquals(result.ok, true)
    assertEquals(result.laws.lookup("inc").map((l) => l.kind), ["involutory"])
})

Deno.test("elaborate: a term argument's construction names its carrier", () => {
    // A law's term is rendered outside any operation's arms, so the emitter has
    // to be given the program's published types for the same carrier rule every
    // other construction follows (`overview.md` §12.78). Without them the term
    // degrades to a bare name the core resolves by its name-keyed index — the
    // declaration-order dependence the emitter exists to remove.
    //
    // `Zero` is written QUALIFIED at both depths it appears bare-by-default: two
    // unrelated types declare it, so a bare `Zero` has no derivable carrier and
    // the claim is reported instead of installed. A single-declarer name needs no
    // qualifier — see the test below, which is the control.
    const result = elaborate(`${NAT}
data Int
    Zero
    I value: Any

data Num
    N value: Int

    fold scale <in: Self, out: Self, identity: (Num N value: (I value: Nat Zero))>
        N :value -> N value: value
`)
    const [claim] = result.laws.lookup("scale")
    assertEquals(claim?.kind, "identity")
    assert(claim?.argument?.includes("#Num"), claim?.argument)
    assert(claim?.argument?.includes("#Int"), claim?.argument)
    assert(claim?.argument?.includes("#Nat Zero()"), claim?.argument)
})

Deno.test("elaborate: a term argument with no derivable carrier is reported, not installed", () => {
    // The negative control for the test above: the same program with the inner
    // `Zero` left bare. Two unrelated types declare it, so the emitted term would
    // mean whichever carrier the core's index answers — declaration order. The
    // claim is reported and nothing enters `E`; the operation itself still
    // installs, exactly as an `invalid-law` claim leaves it alone.
    const result = elaborate(`${NAT}
data Int
    Zero
    I value: Any

data Num
    N value: Int

    fold scale <in: Self, out: Self, identity: (Num N value: (I value: Zero))>
        N :value -> N value: value
`)
    assertEquals(result.errors.map((e) => e.reason), ["not-well-formed"])
    assertEquals(result.laws.lookup("scale"), [])
    assertEquals(result.opRegistry.unique("scale")?.name, "scale")
})

Deno.test("elaborate: a single declarer needs no qualifier in a term argument", () => {
    // The control in the other direction: one type declares `Zero`, so the name
    // alone is unambiguous and the emitter names the carrier anyway. Nothing is
    // reported, so the reporting rule above is about ambiguity and not about
    // qualifiers being required.
    const result = elaborate(`${NAT}
data Num
    N value: Nat

    fold scale <in: Self, out: Self, identity: (Num N value: (Succ pred: Zero))>
        N :value -> N value: value
`)
    assertEquals(result.errors, [])
    const [claim] = result.laws.lookup("scale")
    assert(claim?.argument?.includes("#Nat Zero()"), claim?.argument)
})

// ── The vocabulary has one owner ────────────────────────────────────────────

/**
 * A `map`, which is the subject both vocabulary tests use.
 *
 * The vocabulary is not owner-blind: `inverse` belongs to a map and is
 * `unknown-spec-key` on a fold. Asserting the closed set on a fold would test
 * that rule rather than this one. The map also declares a sibling fold, because
 * `aux:` names a **companion on the same carrier** rather than any declared
 * operation — a different judgement from the one these tests make.
 */
function onMap(claim: string): string {
    return `${NAT}
data List
    Nil
    Cons head: Nat rest: Family

    fold depth <out: Nat>
        Nil -> Zero
        Cons :head :rest -> Zero

    map inc <out: List, ${claim}>
        head :h -> h
`
}

Deno.test("resolve: every declared spec key is a key the record reads", () => {
    // The closure is only honest if its list is the list the passes read. Driving
    // the check from `SPEC_KEYS` itself means a key added to the vocabulary
    // without a reader fails here, rather than silently rejecting every program
    // that writes it.
    const rejectedAsUnknown = SPEC_KEYS.filter((key) =>
        reasonsOf(onMap(key)).includes("unknown-spec-key")
    )
    assertEquals(rejectedAsUnknown, [])
})

Deno.test("resolve: a reference-taking key's value must be a reference", () => {
    // The grammar builds a `ref` for these keys, so a non-reference value cannot
    // parse at all. This binds the grammar's dispatch to the vocabulary list: a
    // key that moved out of the reference arm would accept a value here.
    for (const key of REF_SPEC_KEYS) {
        // `aux:` takes a *companion on the same carrier*, so the operand differs
        // per key; the shape being asserted is the same for all three.
        const operand = key === "aux" ? "#depth" : "#add"
        assertEquals(
            reasonsOf(onMap(`${key}: ${operand}`)),
            [],
            `${key}: ${operand} should be accepted`,
        )
        assertEquals(
            new SurfaceParse().parseProgram(onMap(`${key}: depth`)),
            undefined,
            `${key} accepted a bare name`,
        )
    }
})
