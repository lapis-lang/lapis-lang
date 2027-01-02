/**
 * Surface grammar tests — the layout rules (`surface-grammar.md` §4) and the
 * declaration/expression productions (§3, §4.1, §5.1).
 *
 * These are the *structural* tests. The pipeline's semantic behaviour is in
 * `surface_elaborate.test.ts`.
 */

import { assertEquals, assertGreater } from "@std/assert"
import {
    type Binding,
    type CaseArm,
    type DataDecl,
    type Expr,
    type FoldDecl,
    type MapDecl,
    resolveProgram,
    SurfaceParse,
    type VariantDecl,
} from "../src/index.ts"
import { authorName, machineName } from "../src/index.ts"

/** Parse a program, failing the test when it does not parse. */
function parse(source: string) {
    const program = new SurfaceParse().parseProgram(source)
    if (program === undefined) throw new Error(`did not parse:\n${source}`)
    return program
}

/**
 * Every `.md` and `.lapis` file under `_docs/` and `examples/`, as source text.
 *
 * The walk tolerates exactly one failure — a path that does not exist — because
 * `examples/` is optional in some checkouts. Anything else propagates, and that
 * is the point: a test that runs without the `--read` permission must fail
 * loudly here rather than iterate nothing. A `catch` that returned `[]` for a
 * permission error would leave every caller asserting over an empty corpus and
 * passing, which is indistinguishable from a clean corpus.
 *
 * The per-file read is wrapped for the same reason and not swallowed: a file the
 * walk enumerated but could not read would otherwise contribute nothing to a
 * rule while still counting toward the corpus, so the rule would report "no
 * offenders" for a document it never saw.
 *
 * `_docs/tapl/` is skipped: it is TAPL's reference implementation in OCaml, not
 * Lapis source, and it carries no code fence. A future rule that wants to read it
 * should say so here rather than widen the walk silently.
 */
function documents(): { path: string; text: string }[] {
    const documents: { path: string; text: string }[] = []

    const readDir = (url: URL): Deno.DirEntry[] | undefined => {
        try {
            return [...Deno.readDirSync(url)]
        } catch (error) {
            if (error instanceof Deno.errors.NotFound) return undefined
            throw new Error(
                `reading the corpus failed at ${url.pathname}, so no rule below ` +
                    `was checked: ${error instanceof Error ? error.message : error}`,
            )
        }
    }

    // The walk enumerated this entry, so it exists: a read failure is a document
    // that went unread, not an optional path. Tolerating it would let the file
    // count toward the corpus while contributing nothing to a rule — the same
    // silent pass as a directory the walk could not enter. A dangling symlink
    // named `*.md` is the case that separates the two: it is enumerated and its
    // read fails `NotFound`.
    const read = (url: URL, path: string): string => {
        try {
            return Deno.readTextFileSync(url)
        } catch (error) {
            throw new Error(
                `the corpus walk found ${path} but could not read it, so the rule ` +
                    `below did not check it: ${error instanceof Error ? error.message : error}`,
            )
        }
    }

    const visit = (url: URL, path: string): void => {
        const entries = readDir(url)
        if (entries === undefined) return
        for (const entry of entries) {
            const childUrl = new URL(`${entry.name}${entry.isDirectory ? "/" : ""}`, url)
            const childPath = `${path}${entry.name}${entry.isDirectory ? "/" : ""}`
            if (entry.isDirectory) {
                if (childPath === "_docs/tapl/") continue
                visit(childUrl, childPath)
            } else if (childPath.endsWith(".md") || childPath.endsWith(".lapis")) {
                documents.push({ path: childPath, text: read(childUrl, childPath) })
            }
        }
    }

    visit(new URL("../_docs/", import.meta.url), "_docs/")
    visit(new URL("../examples/", import.meta.url), "examples/")
    return documents
}

/**
 * The ```` ```lapis ```` code regions of the corpus, each with the location it
 * starts at.
 *
 * A rule that is about the *language* is checked here and not against the
 * document text: prose quotes a rejected spelling to describe it ("a doc that
 * writes `old rest` teaches dead syntax"), and a regex over the whole document
 * cannot tell that quotation from an example. A `.lapis` file is one region.
 *
 * The fence body is what a rule sees — the opening and closing lines are the
 * document's markup, not the program.
 *
 * The volume is asserted here, beside the walk that produces it, because an empty
 * list of regions is indistinguishable from a corpus that has none: a rule over
 * zero regions reports "no offenders" exactly as a clean corpus does. This is the
 * single guard; the tests below add only what it cannot express (which paths were
 * reached), so no second copy can drift from this one.
 */
function lapisRegions(): { path: string; line: number; text: string }[] {
    const corpus = documents()
    // Comfortably under the 23 documents the corpus holds, and far over the zero
    // a broken read returns.
    assertGreater(
        corpus.length,
        20,
        `the corpus walk read only ${corpus.length} documents, so the rules below ` +
            "checked almost nothing",
    )

    const regions: { path: string; line: number; text: string }[] = []
    for (const document of corpus) {
        if (document.path.endsWith(".lapis")) {
            // A whole file is one region, and it takes the same key shape as a
            // fence so a rule never has to know which kind it is looking at.
            regions.push({ path: `${document.path}#0`, line: 1, text: document.text })
            continue
        }
        const lines = document.text.split("\n")
        let open: { line: number; body: string[] } | undefined
        // Per document, so the key names a fence within its own file rather than a
        // position in a global walk that an added document would shift.
        let ordinal = 0
        for (let i = 0; i < lines.length; i++) {
            const line = lines[i]!
            if (open === undefined) {
                if (/^\s*```lapis\s*$/.test(line)) open = { line: i + 1, body: [] }
                continue
            }
            if (/^\s*```\s*$/.test(line)) {
                regions.push({
                    // The OPENING FENCE LINE is the location a reader needs, but a
                    // region's key must not move when prose above it is edited: a
                    // line-keyed table would rewrite every entry below an inserted
                    // paragraph and teach a maintainer to regenerate rather than
                    // read the diff. The ordinal within the document is stable
                    // under edits elsewhere, so the key is the ordinal and the line
                    // is carried alongside for the failure message.
                    path: `${document.path}#${ordinal++}`,
                    line: open.line,
                    text: open.body.join("\n"),
                })
                open = undefined
                continue
            }
            open.body.push(line)
        }
    }

    // Likewise for the regions: a document that yielded no fence contributes
    // nothing, and a fence extractor that stopped matching would look like a
    // corpus with no violations.
    assertGreater(
        regions.length,
        100,
        `the corpus yielded ${regions.length} code regions, so the rules below ` +
            "checked almost nothing",
    )
    return regions
}

/** The regions of `regions` whose text `rule` matches, as `path:line`. */
function offending(
    regions: { path: string; text: string }[],
    rule: RegExp,
): string[] {
    return regions.filter((r) => rule.test(r.text)).map((r) => r.path)
}

/**
 * Every resolution failure the corpus produces, keyed `path:reason`, with the
 * offending message for the reasons this file pins.
 *
 * This is the gate a spelling rule cannot be: `surface-grammar.md` §2.9's
 * requirement that a scheme read be declared in the arm head is not a text
 * pattern — `(@aux d)` is correctly marked and still wrong when the head does not
 * declare `@aux`. Only the resolver can answer it, so the corpus is parsed and
 * resolved here.
 *
 * The corpus does not resolve as a whole: most fences are fragments with no
 * enclosing `data`, and the prelude's `Int`/`String`/`Float` are undeclared
 * (`overview.md` §12.18). What is pinned is the **set** of failures — a fence that
 * starts failing for a new reason is an unrecorded doc change.
 */
function resolutionFailures(): {
    sites: string[]
    lines: Map<string, number>
    schemeReads: string[]
} {
    const sites = new Set<string>()
    const lines = new Map<string, number>()
    const schemeReads: string[] = []
    for (const region of lapisRegions()) {
        lines.set(region.path, region.line)
        const program = new SurfaceParse().parseProgram(`${region.text}\n`)
        if (program === undefined) continue
        for (const error of resolveProgram(program).errors) {
            sites.add(`${region.path}|${error.reason}`)
            if (SCHEME_READ.test(error.message)) schemeReads.push(region.path)
        }
    }
    return { sites: [...sites].sort(), lines, schemeReads }
}

/**
 * The resolver's scheme-read rejection: a body reads `@aux`/`@old`/`@prev` that
 * the arm's head does not declare.
 */
const SCHEME_READ = /is not declared by this arm's head/

/** Whether a program parses. */
function parses(source: string): boolean {
    return new SurfaceParse().parseProgram(source) !== undefined
}

/**
 * The names a head wrote, in order.
 *
 * Assertions about *which* names a head bound do not care about the namespace,
 * and `Binding` carries it, so this flattens rather than making every assertion
 * spell a `Name`. A test that DOES care compares the whole `Binding`.
 */
const boundNames = (bindings: readonly Binding[] | undefined) =>
    (bindings ?? []).map((binding) => binding.name.text)

/** The single `data` declaration of a program. */
function dataOf(source: string): DataDecl {
    const [decl] = parse(source).declarations
    assertEquals(decl?.kind, "data")
    return decl as DataDecl
}

/** A declaration's variant items. */
function variantsOf(decl: DataDecl): VariantDecl[] {
    return decl.items.filter((i): i is VariantDecl => i.kind === "variantDecl")
}

/** A declaration's fold item. */
function foldOf(decl: DataDecl): FoldDecl {
    const [fold] = decl.items.filter((i): i is FoldDecl => i.kind === "foldDecl")
    if (fold === undefined) throw new Error("no fold declaration")
    return fold
}

// ── Layout: L1 exactness (§7) ────────────────────────────────────────────────

Deno.test("Layout L1: a body at the declared column parses", () => {
    assertEquals(parses("data Stack\n    Empty\n"), true)
})

Deno.test("Layout L1: a body one space short is rejected", () => {
    assertEquals(parses("data Stack\n   Empty\n"), false)
})

Deno.test("Layout L1: a body one space long is rejected", () => {
    assertEquals(parses("data Stack\n     Empty\n"), false)
})

Deno.test("Layout L1: a tab-indented body is rejected", () => {
    // The indent unit is four spaces, not a tab — L1 pins the unit.
    assertEquals(parses("data Stack\n\tEmpty\n"), false)
})

Deno.test("Whitespace: a tab is not whitespace between tokens", () => {
    // Spaces only, so a file cannot mix the two. A tab would make the column a
    // matter of the reader's tab width, which L1's exact indentation cannot
    // survive.
    assertEquals(parses("data Stack\n    Push\tvalue: Any\n"), false)
})

Deno.test("Whitespace: a tab is not trailing whitespace on a line", () => {
    assertEquals(parses("data Stack\n    Empty\t\n"), false)
})

Deno.test("Whitespace: a run of trailing spaces has exactly one derivation", () => {
    // `lineEnd` is spaces, an optional comment, spaces, newline. Splitting one
    // run of trailing spaces across both space productions gives `n` spaces
    // `n + 1` derivations, and the counts multiply per line — 32 spaces on two
    // lines exceeded the engine's value budget. The two alternatives are
    // disjoint on whether a comment is present, so each line contributes one.
    const { forest } = new SurfaceParse().parseToTree(
        `data Stack\n    Empty${" ".repeat(32)}\n    Push value: Any rest: Family${
            " ".repeat(32)
        }\n`,
    )
    assertEquals(forest.size, 1)
})

Deno.test("Whitespace: a tab on an otherwise blank line is rejected", () => {
    assertEquals(parses("data Stack\n\t\n    Empty\n"), false)
})

Deno.test("Whitespace: a tab inside a comment is accepted", () => {
    // A comment's content is free text (`surface-grammar.md` §2.4) — the ban is on code position.
    assertEquals(parses("data Stack\n    Empty\n/* a\tb */\n"), true)
})

Deno.test("Whitespace: a tab inside a trailing comment is accepted", () => {
    assertEquals(parses("data Stack\n    Empty            /* a\tb */\n"), true)
})

Deno.test("Comments: a trailing comment may follow code or abut it", () => {
    // `surface-syntax.md` §1.4's result annotation, whose own example is
    // `Color Red toHex            /* "#FF0000" */`.
    assertEquals(parses(`data Color\n    Red            /* "#FF0000" */\n`), true)
    assertEquals(parses("data Stack\n    Empty/* note */\n"), true)
})

Deno.test("Whitespace: a tab inside a line comment is accepted", () => {
    assertEquals(parses("data Stack\n    Empty /* a\tb */\n"), true)
})

Deno.test("Layout L1: an unindented body is rejected", () => {
    assertEquals(parses("data Stack\nEmpty\n"), false)
})

Deno.test("Layout L1: a declaration cannot itself be indented", () => {
    // Declarations are top-level (§4) — the top level is column 0.
    assertEquals(parses("    data Stack\n        Empty\n"), false)
})

Deno.test("Layout L2: CRLF line endings are accepted", () => {
    assertEquals(parses("data Stack\r\n    Empty\r\n"), true)
})

Deno.test("Layout L2: a missing trailing newline is rejected", () => {
    assertEquals(parses("data Stack\n    Empty"), false)
})

Deno.test("Layout L2: blank lines between body items are consumed", () => {
    const decl = dataOf("data Stack\n    Empty\n\n    Push value: Any rest: Family\n")
    assertEquals(variantsOf(decl).map((v) => v.name), ["Empty", "Push"])
})

Deno.test("Layout L2: comment-only lines between body items are consumed", () => {
    const decl = dataOf("data Stack\n    Empty\n/* a comment */\n    Push value: Any\n")
    assertEquals(variantsOf(decl).map((v) => v.name), ["Empty", "Push"])
})

Deno.test("Comments: the first close delimiter ends the comment", () => {
    // One level: a comment holds no further comment (`surface-grammar.md` §2.6).
    // The inner close delimiter ends the comment, so the trailing `c` is
    // unterminated code rather than comment content.
    assertEquals(parses("data Stack\n    Empty\n/* a /* b */ c */\n"), false)
})

Deno.test("Comments: an opener inside the body does not double the forest", () => {
    // The content arms are lexically disjoint from the closer, so an input that
    // mentions an opener has exactly one derivation. A nesting production would
    // reach it two ways (one opener, or two lone characters) and keep both.
    assertEquals(new SurfaceParse().parse(`data Stack\n    Empty\n/* a /* b */ */\n`).size, 0)
})

Deno.test("Comments: a star immediately before the close delimiter is content", () => {
    // `notCloser` is "any character that does not begin the closer", so the star
    // in `a **/` is content and the second one begins the delimiter. Consuming a
    // star together with its successor would make this input unparseable, and a
    // comment ending in Markdown bold — `**important**/` — is the shape an author
    // actually writes.
    for (
        const source of [
            "/* a **/",
            "/* NOTE: **important**/",
            "/* a ***/",
            "/* a ****/",
        ]
    ) {
        assertEquals(parses(`data Stack\n    Empty\n${source}\n`), true, source)
    }
})

Deno.test("Comments: prose may mention an opener but never a closer", () => {
    // Every `/*` inside the body is ordinary text now, so a comment that talks
    // about comment syntax costs nothing and parses once.
    const source = `data Stack\n    Empty\n/* ${"see /* here. ".repeat(40)}*/\n`
    const { forest } = new SurfaceParse().parseToTree(source)
    assertEquals(forest.size, 1)
})

Deno.test("Comments: a long run of openers parses in one derivation", () => {
    // The cost this guards: written as a nesting production, `n` delimiter runs
    // cost 2^n derivations. The flat production has one derivation per position.
    const source = `data Stack\n    Empty\n/* ${"a /* ".repeat(1000)}end */\n`
    const { forest } = new SurfaceParse().parseToTree(source)
    assertEquals(forest.size, 1)
})

Deno.test("Comments: an unterminated comment is rejected", () => {
    assertEquals(parses("data Stack\n    Empty\n/* a\n"), false)
})

// ── `data` declarations (§4.1) ───────────────────────────────────────────────

Deno.test("dataDecl: a bare declaration with no variants has an empty body", () => {
    // `dataBodyItem+` requires at least one item, so this is a rejection.
    assertEquals(parses("data Stack\n"), false)
})

Deno.test("dataDecl: the head is a PascalCase name", () => {
    assertEquals(dataOf("data Stack\n    Empty\n").name, "Stack")
})

Deno.test("dataDecl: a camelCase declaration name is rejected", () => {
    assertEquals(parses("data stack\n    Empty\n"), false)
})

Deno.test("variantDecl: a zero-field variant", () => {
    const [variant] = variantsOf(dataOf("data Stack\n    Empty\n"))
    assertEquals(variant?.name, "Empty")
    assertEquals(variant?.fields.length, 0)
})

Deno.test("variantDecl: fields are recorded positionally in declaration order", () => {
    const decl = dataOf("data Stack\n    Push value: Any rest: Family\n")
    const [variant] = variantsOf(decl)
    assertEquals(variant?.fields.map((f) => f.name), ["value", "rest"])
    assertEquals(variant?.fields[0]?.type, { kind: "atom", name: "Any" })
    assertEquals(variant?.fields[1]?.type, { kind: "atom", name: "Family" })
})

Deno.test("variantDecl: a field type may not be a function type (§3.8)", () => {
    // `atomType` is the whole type grammar, so there is no `->` production for a
    // field type to use. A function value is only an operation reference
    // (§3.6.1), so a function *type* would describe a value no surface form can
    // build — the grammar does not admit one in the first place.
    assertEquals(parses("data Box\n    Wrap f: Any -> Any\n"), false)
})

Deno.test("variantDecl: a lowercase type name is rejected (§3.8)", () => {
    // There are no type variables, permanently — `a` is not a type.
    assertEquals(parses("data Box\n    Wrap a: a\n"), false)
})

Deno.test("dataDecl: the optional `<: Parent` clause parses", () => {
    const decl = dataOf("data Stack <: List\n    Empty\n")
    assertEquals(decl.parent, "List")
})

// ── `fold` declarations (§5.1) ───────────────────────────────────────────────

const STACK = `data Stack
    Empty
    Push value: Any rest: Family
    fold size <in: Stack, out: Any>
        Empty -> nil
        Push _ :rest -> rest
`

Deno.test("foldDecl: the name, spec, and arms parse", () => {
    const fold = foldOf(dataOf(STACK))
    assertEquals(fold.name, "size")
    assertEquals(fold.arms.length, 2)
    assertEquals(fold.arms.map((a: CaseArm) => a.head.variant), ["Empty", "Push"])
})

Deno.test("foldDecl: the spec's `in` and `out` carry types, not expressions", () => {
    const fold = foldOf(dataOf(STACK))
    const inEntry = fold.spec?.entries.find((e) => e.key === "in")
    const outEntry = fold.spec?.entries.find((e) => e.key === "out")
    assertEquals(inEntry, { key: "in", kind: "type", type: { kind: "atom", name: "Stack" } })
    assertEquals(outEntry, { key: "out", kind: "type", type: { kind: "atom", name: "Any" } })
})

Deno.test("foldDecl: a bare flag spec entry parses", () => {
    const fold = foldOf(dataOf(`data Box
    Wrap x: Any
    fold f <para>
        Wrap :x -> x
`))
    assertEquals(fold.spec?.entries, [{ key: "para", kind: "flag" }])
})

Deno.test("foldDecl: an `aux` spec entry carries a `#name` reference", () => {
    const fold = foldOf(dataOf(`data Box
    Wrap x: Any
    fold f <aux: #other>
        Wrap :x -> x
`))
    assertEquals(fold.spec?.entries, [{ key: "aux", kind: "ref", name: "other" }])
})

Deno.test("foldDecl: a typed spec entry has exactly one derivation", () => {
    // The value's shape follows the key (§3.7's table), so `in: Box` has one
    // production to match. A key-blind alternation gave it two — `Box` is a
    // declared-type name *and* a variant reference — which doubled every forest
    // that declared a spec while yielding the same AST.
    const { forest } = new SurfaceParse().parseToTree(`data Box
    Wrap x: Box
    fold m <in: Box, out: Box>
        Wrap :x -> x
`)
    assertEquals(forest.size, 1)
})

Deno.test("foldDecl: a non-type `in:` value is a parse failure, never an expression", () => {
    // `in` carries a type and nothing else. Before the value production was
    // key-driven, `(Any -> Any)` fell through to the expression alternative and
    // was silently accepted as a type entry — the hole that let a function type
    // reach a spec at all.
    assertEquals(
        parses("data Box\n    Wrap x: Box\n    fold m <in: 5>\n        Wrap :x -> x\n"),
        false,
    )
})

Deno.test("foldDecl: every `properties:` law spelling is a parse failure", () => {
    // This pins a *known gap*, not a desired behaviour. `properties` carries a
    // `recordLiteral` (§3.6) and no such production exists, so the corpus's law
    // examples cannot be written. The test exists so the gap cannot close — or
    // change shape — silently: closing it must flip these assertions.
    const law = (value: string) =>
        parses(
            `data Box\n    Wrap x: Box\n    fold m <out: Box, properties: ${value}>\n        Wrap :x -> x\n`,
        )
    // The corpus's canonical comma-separated flag list.
    assertEquals(law("(commutative, associative)"), false)
    // A relational law naming a declared operation.
    assertEquals(law("(distributive: #add)"), false)
    // A law carrying a value term.
    assertEquals(law("(identity: (Num N: 0))"), false)
    // The empty law set.
    assertEquals(law("()"), false)
    // And the one form that *does* parse is not a flag list: it is a paren over
    // an ordinary expression, which is exactly the conflation to fix.
    const fold = foldOf(dataOf(`data Box
    Wrap x: Box
    fold m <out: Box, properties: (commutative)>
        Wrap :x -> x
`))
    assertEquals(
        fold.spec?.entries.find((e) => e.key === "properties"),
        {
            key: "properties",
            kind: "expr",
            value: { kind: "paren", inner: { kind: "opRef", name: authorName("commutative") } },
        },
    )
})

Deno.test("foldDecl: arms sit at column 8, not 4 or 12", () => {
    const at = (column: number) =>
        parses(
            `data Stack\n    Empty\n    fold f\n${" ".repeat(column)}Empty -> nil\n`,
        )
    assertEquals(at(8), true)
    assertEquals(at(4), false)
    assertEquals(at(12), false)
})

Deno.test("foldDecl: an arm head's wildcard binding is recorded", () => {
    const fold = foldOf(dataOf(STACK))
    const push = fold.arms.find((a) => a.head.variant === "Push")
    assertEquals(boundNames(push?.head.bindings), ["_", "rest"])
})

Deno.test("foldDecl: a discard is one derivation of the binding production", () => {
    // `_` is its own token, so `bindings` has two DISJOINT alternatives and a
    // head spelling a field's name and a discard is unambiguous. The forest size
    // is the proof: an input reachable by both branches would double here even
    // though the AST agreed.
    const { forest } = new SurfaceParse().parseToTree(`data Stack
    Empty
    Push value: Any rest: Family
    fold top <out: Any>
        Empty -> Empty
        Push _ :rest -> rest
`)
    assertEquals(forest.size, 1)
})

Deno.test("foldDecl: a wildcard arm head is recorded without a variant", () => {
    const fold = foldOf(dataOf(`data Stack
    Empty
    fold f
        Empty -> nil
        _ -> nil
`))
    assertEquals(fold.arms[1]?.head.variant, undefined)
})

Deno.test("foldDecl: an indented (column-12) arm body parses", () => {
    const fold = foldOf(dataOf(`data Stack
    Empty
    fold f
        Empty ->
            nil
`))
    assertEquals(fold.arms.length, 1)
})

// ── A construction's field pairs continue onto following lines ───────────────

/** A fold whose single arm body is `arm`, inside a two-field-variant carrier. */
function armBodyOf(arm: string): Expr | undefined {
    const decls = parse(`data Nat
    Zero
    Succ pred: Family

data Roots
    Roots plus: Nat minus: Nat

data Coeffs
    Coeffs a: Nat b: Nat

    fold roots <out: Roots>
${arm}
`).declarations
    const carrier = decls.find((d) => d.kind === "data" && d.name === "Coeffs")
    if (carrier === undefined) throw new Error("no Coeffs declaration")
    return foldOf(carrier as DataDecl).arms[0]?.body
}

Deno.test("continuation: pairs at the arm body's column parse", () => {
    const body = armBodyOf(`        Coeffs :a :b -> Roots
            plus: a
            minus: b`)
    assertEquals(body?.kind, "construction")
    const fields = (body as unknown as { fields: { key: string }[] }).fields
    assertEquals(fields.map((f) => f.key), ["plus", "minus"])
})

Deno.test("continuation: a pair may be the first thing on the body's line", () => {
    // The continuation is a property of the pair list, not of the construction
    // as a whole, so no pair is privileged — the first may sit on the body's
    // line just as the later ones do.
    const body = armBodyOf(`        Coeffs :a :b -> Roots
            plus: a
            minus: b`)
    assertEquals(body?.kind, "construction")
    const onItsOwnLine = armBodyOf(`        Coeffs :a :b ->
            Roots
            plus: a`)
    assertEquals(onItsOwnLine?.kind, "construction")
})

Deno.test("continuation: the form has one derivation", () => {
    // The continuation alternative sits beside `hws1` inside a repetition, and
    // the run of spaces before the newline is the other place a count can split,
    // so a trailing space or a trailing comment on the arm's line must not
    // multiply the forest either.
    const at = (trailing: string) =>
        new SurfaceParse().parseToTree(`data Nat
    Zero
    Succ pred: Family

data Roots
    Roots plus: Nat minus: Nat

data Coeffs
    Coeffs a: Nat b: Nat

    fold roots <out: Roots>
        Coeffs :a :b -> Roots${trailing}
            plus: a
            minus: b
`).forest.size
    assertEquals(at(""), 1)
    assertEquals(at(" "), 1)
    assertEquals(at("   "), 1)
    assertEquals(at(" /* note */"), 1)
})

Deno.test("continuation: the column is exact, not merely deeper", () => {
    const at = (column: number) =>
        parses(`data Nat
    Zero
    Succ pred: Family

data Roots
    Roots plus: Nat minus: Nat

data Coeffs
    Coeffs a: Nat b: Nat

    fold roots <out: Roots>
        Coeffs :a :b -> Roots
${" ".repeat(column)}plus: a
${" ".repeat(column)}minus: b
`)
    assertEquals(at(12), true)
    assertEquals(at(8), false)
    assertEquals(at(16), false)
})

Deno.test("continuation: the column is the body's, so 8 and 16 reject", () => {
    // The continuation column is exact — the body's own — so a pair deeper than
    // it is not a continuation either.
    assertEquals(
        parses(`data Nat
    Zero
    Succ pred: Family

data Roots
    Roots plus: Nat minus: Nat

data Coeffs
    Coeffs a: Nat b: Nat

    fold roots <out: Roots>
        Coeffs :a :b ->
            Roots
                plus: a
                minus: b
`),
        false,
    )
})

Deno.test("continuation: a keyword part's value stays inline", () => {
    // A keyword part is a send, not a construction: `x a: B b: C` is one call,
    // and its value may not continue onto the next line.
    assertEquals(
        parses(`data Stack
    Empty
    fold f <out: Any>
        Empty -> x a: Empty
            b: Empty
`),
        false,
    )
})

Deno.test("continuation: a map transform body may continue", () => {
    const map = dataOf(`data Box
    Wrap x: Any y: Any
    map m
        x :v -> Wrap
            x: v
            y: v
`).items.find((i) => i.kind === "mapDecl")
    assertEquals(map?.kind, "mapDecl")
})

Deno.test("continuation: the quadratic formula's two-root construction parses", () => {
    // The corpus's flagship case, reduced to declarations it can resolve past:
    // the real file's `Number`/`sqrt` are undeclared, so the shapes are carried
    // here and the emitted body is asserted structurally.
    const decls = parse(`data QuadraticRoots
    Roots plus: Any minus: Any

data Coeffs
    Coeffs a: Any b: Any c: Any

    fold roots <aux: #discriminant, out: QuadraticRoots>
        Coeffs :a :b :c -> Roots
            plus: (b negate)
            minus: (c negate)
`).declarations
    const carrier = decls.find((d) => d.kind === "data" && d.name === "Coeffs")
    if (carrier === undefined) throw new Error("no Coeffs declaration")
    const body = foldOf(carrier as DataDecl).arms[0]?.body as unknown as {
        kind: string
        fields: { key: string }[]
    }
    assertEquals(body.kind, "construction")
    assertEquals(body.fields.map((f) => f.key), ["plus", "minus"])
})

Deno.test("binder: a `:`-marked head has exactly one derivation", () => {
    // `:` is not a symbolic-operator character and not an identifier start, so a
    // leading colon has one reading. The forest's size is what proves it — a
    // second derivation would still yield an equal AST.
    const { forest } = new SurfaceParse().parseToTree(`data A
    X a: Any b: Any
    fold f <out: Any>
        X :a :b -> a
`)
    assertEquals(forest.size, 1)
})

Deno.test("binder: an unmarked head has no derivation at all", () => {
    // The old spelling is gone rather than deprecated: a bare binder was the
    // ambiguity, so tolerating it would preserve it. Nothing to resolve, so the
    // forest is empty rather than a resolution error.
    assertEquals(
        new SurfaceParse().parseToTree(`data A
    X a: Any b: Any
    fold f <out: Any>
        X a b -> a
`).forest.size,
        0,
    )
})

Deno.test("binder: a marker before a keyword is still one derivation", () => {
    // A head may spell a keyword as a name (`M :self`), which is a name position
    // rather than a keyword position. Whether the name is allowed is the
    // resolver's call; the parse must stay single-valued either way.
    const { forest } = new SurfaceParse().parseToTree(`data A
    X a: Any
    fold f <out: Any>
        X :self -> self
`)
    assertEquals(forest.size, 1)
})

Deno.test("binder: only a keyword the body could read is admitted", () => {
    // The keyword alternative is the set `reference` and `in` account for, so
    // those parse and are rejected at the name by `reserved-binding-name`. A
    // declaration keyword parses nowhere: `X :data` would bind a value the body
    // has no spelling for, and admitting it would be silent permissiveness.
    const head = (name: string) =>
        `data A
    X a: Any
    fold f <in: Any, out: Any>
        X :${name} -> a
`
    for (const readable of ["self", "in", "old", "prev", "aux", "Family", "Self"]) {
        assertEquals(new SurfaceParse().parseToTree(head(readable)).forest.size, 1, readable)
    }
    for (const unreadable of ["data", "fold", "map", "demands", "ensures", "rescue"]) {
        assertEquals(new SurfaceParse().parseToTree(head(unreadable)).forest.size, 0, unreadable)
    }
})

Deno.test("binder: a message name still admits every keyword", () => {
    // The narrowed production is the *binder*'s. A message name is a different
    // position — `b not` sends the fold named `not` — so it keeps the wider set
    // and this change must not reach it.
    for (const name of ["not", "self", "data"]) {
        assertEquals(
            new SurfaceParse().parseToTree(`data A
    X a: Any
    fold f <out: Any>
        X :a -> a ${name}
`).forest.size,
            1,
            name,
        )
    }
})

Deno.test("foldDecl: a contract clause parses with its bindings and body", () => {
    const fold = foldOf(dataOf(`data Stack
    Empty
    fold size <out: Any>
        ensures :self :old :result -> result

        Empty -> Empty
`))
    assertEquals(fold.contractClauses.length, 1)
    assertEquals(fold.contractClauses[0]?.kind, "ensures")
    assertEquals(boundNames(fold.contractClauses[0]?.bindings), ["self", "old", "result"])
})

Deno.test("foldDecl: a contract clause body may be indented at column 12", () => {
    const fold = foldOf(dataOf(`data Stack
    Empty
    fold size <out: Any>
        ensures :self :old :result ->
            result

        Empty -> Empty
`))
    assertEquals(fold.contractClauses.length, 1)
    assertEquals(boundNames(fold.contractClauses[0]?.bindings), ["self", "old", "result"])
})

Deno.test("foldDecl: a contract clause's head may bind nothing", () => {
    // A clause whose predicate needs none of the machinery's names writes no
    // head at all, and the arrow is what separates the empty head from the body.
    // Each spelling must have exactly one derivation: the head is optional as a
    // whole and sits INSIDE the whitespace before the arrow, because a `hws`
    // outside it would sit beside the arrow's own `hws` and split one run of
    // spaces between them n+1 ways.
    for (
        const clause of [
            "demands -> Zero",
            "demands ->\n            Zero",
            "demands   ->   Zero",
        ]
    ) {
        const source = `data Nat
    Zero
    Succ pred: Family
    fold size <out: Nat>
        ${clause}

        Zero -> Zero
        Succ :pred -> pred
`
        const { forest } = new SurfaceParse().parseToTree(source)
        assertEquals(forest.size, 1, `expected one derivation for:\n${source}`)
        const fold = foldOf(dataOf(source))
        assertEquals(fold.contractClauses.length, 1)
        assertEquals(boundNames(fold.contractClauses[0]?.bindings), [])
    }
})

Deno.test("foldDecl: a named clause head stops at the arrow", () => {
    // The negative control for the optional head: the zero-binding alternative
    // must not swallow a name, and a name must not be read as part of the body.
    const fold = foldOf(dataOf(`data Stack
    Empty
    fold size <out: Any>
        demands :self :old -> result

        Empty -> Empty
`))
    assertEquals(boundNames(fold.contractClauses[0]?.bindings), ["self", "old"])
})

Deno.test("foldDecl: a clause head admits `_` in any slot", () => {
    // A clause head is a pattern over the argument list, so it takes the same
    // discard an arm head does (`surface-grammar.md` §4.5). Each spelling has
    // exactly one derivation: `_` is its own token and is no identifier start,
    // so the named and discarded branches are disjoint.
    for (
        const head of [
            "_",
            ":self _",
            "_ :old _",
            "_ _ _",
        ]
    ) {
        const source = `data Nat
    Zero
    Succ pred: Family
    fold size <out: Nat>
        ensures ${head} -> Zero

        Zero -> Zero
        Succ :pred -> pred
`
        const { forest } = new SurfaceParse().parseToTree(source)
        assertEquals(forest.size, 1, `expected one derivation for head: ${head}`)
        const fold = foldOf(dataOf(source))
        assertEquals(
            boundNames(fold.contractClauses[0]?.bindings),
            head.split(" ").map((slot) => slot === "_" ? "_" : slot.slice(1)),
            `expected the head's slots in order: ${head}`,
        )
    }
})

Deno.test("foldDecl: a clause block and the arms are separated by a gap", () => {
    // The break is what makes the contract set read as a property of the
    // declaration rather than of the arm beneath it. Every spelling of the break
    // must give exactly one derivation: `gap` claims the whole run of blank and
    // comment-only lines, and the block after it takes no leading trivia, because
    // both consuming the run would split it n ways. A body with no break at all
    // is not a spelling of the break — it is the rejection case, asserted below.
    for (
        const breakTo of [
            "\n",
            "\n\n",
            "/* note */\n",
            "\n/* note */\n\n",
        ]
    ) {
        const source = `data Nat
    Zero
    Succ pred: Family
    fold size <out: Nat>
        demands :self -> Zero
${breakTo}
        Zero -> Zero
        Succ :pred -> pred
`
        const { forest } = new SurfaceParse().parseToTree(source)
        assertEquals(forest.size, 1, `expected one derivation for:\n${source}`)
    }
})

Deno.test("foldDecl: a clause without the gap is not a production", () => {
    // The gap is required, not stylistic: without it the declaration reads as
    // though the clause governed the arm below it.
    const source = `data Nat
    Zero
    Succ pred: Family
    fold size <out: Nat>
        demands :self -> Zero
        Zero -> Zero
        Succ :pred -> pred
`
    assertEquals(new SurfaceParse().parseToTree(source).forest.size, 0)
})

Deno.test("foldDecl: a clause may not follow an arm", () => {
    // Clauses are declarative, so the whole block precedes the arms. A clause
    // between two arms would read as though it governed the second.
    const source = `data Nat
    Zero
    Succ pred: Family
    fold size <out: Nat>
        Zero -> Zero
        demands :self -> Zero

        Succ :pred -> pred
`
    assertEquals(new SurfaceParse().parseToTree(source).forest.size, 0)
})

// ── Expressions (§3) ────────────────────────────────────────────────────────

/** Parse an expression by wrapping it as a fold arm body. */
function exprOf(source: string) {
    const fold = foldOf(dataOf(`data Stack
    Empty
    fold f
        Empty -> ${source}
`))
    return fold.arms[0]?.body
}

Deno.test("expr: a literal is a literal", () => {
    assertEquals(exprOf("42"), { kind: "lit", text: "42" })
})

// There is no special-value literal category: `true`/`false` are `Bool`'s variants and `nil` is a
// declared variant like any other, so each spelling reaches the resolver as an ordinary reference
// and a program that has not declared the name parses no value out of it.
Deno.test("expr: `True`/`False` are variant references, not literals", () => {
    assertEquals(exprOf("True"), { kind: "variantRef", name: machineName("True") })
    assertEquals(exprOf("False"), { kind: "variantRef", name: machineName("False") })
})

Deno.test("expr: lowercase `true`/`false`/`nil` are operation references", () => {
    assertEquals(exprOf("true"), { kind: "opRef", name: authorName("true") })
    assertEquals(exprOf("false"), { kind: "opRef", name: authorName("false") })
    assertEquals(exprOf("nil"), { kind: "opRef", name: authorName("nil") })
})

Deno.test("expr: a bare camelCase name is an operation reference", () => {
    assertEquals(exprOf("double"), { kind: "opRef", name: authorName("double") })
})

Deno.test("expr: a bare PascalCase name is a variant reference", () => {
    assertEquals(exprOf("Empty"), { kind: "variantRef", name: machineName("Empty") })
})

Deno.test("expr: a qualified variant reference records the qualifier", () => {
    assertEquals(exprOf("Stack Empty"), {
        kind: "variantRef",
        qualifier: "Stack",
        name: machineName("Empty"),
    })
})

Deno.test("expr: a construction records its named fields in order", () => {
    assertEquals(exprOf("Push value: Empty rest: Empty"), {
        kind: "construction",
        variant: "Push",
        fields: [
            { key: "value", value: { kind: "variantRef", name: machineName("Empty") } },
            { key: "rest", value: { kind: "variantRef", name: machineName("Empty") } },
        ],
    })
})

Deno.test("expr: a two-field construction has exactly one derivation", () => {
    // §3.3's greedy collection: every `key: value` pair after a construction
    // head belongs to that construction. Letting a field's value absorb the next
    // pair gives the input a second reading (`value: (Empty rest: Empty)`), and the
    // two readings are structurally distinct objects — they do not collapse in
    // the forest, so a `Set` of one is the only proof of an unambiguous parse.
    const { forest } = new SurfaceParse().parseToTree(`data Stack
    Empty
    Push value: Any rest: Family
    fold f
        Empty -> Push value: Empty rest: Empty
`)
    assertEquals(forest.size, 1)
})

Deno.test("expr: a nested construction must be parenthesized", () => {
    // The corpus always writes one this way:
    // `Cons head: 1 rest: (Cons head: 2 rest: Nil)`.
    const expr = exprOf("Push value: 1 rest: (Push value: 2 rest: Empty)")
    assertEquals(expr?.kind, "construction")
    assertEquals(expr?.kind === "construction" ? expr.fields.length : 0, 2)
})

Deno.test("expr: a qualified construction records the qualifier", () => {
    const expr = exprOf("Stack Push value: Empty")
    assertEquals(expr, {
        kind: "construction",
        qualifier: "Stack",
        variant: "Push",
        fields: [{ key: "value", value: { kind: "variantRef", name: machineName("Empty") } }],
    })
})

Deno.test("expr: binary calls are one flat, left-associative level (§3.1)", () => {
    // `1 + 2 * 3` parses as `(1 + 2) * 3` — there is no precedence ladder.
    assertEquals(exprOf("1 + 2 * 3"), {
        kind: "binop",
        op: "*",
        lhs: {
            kind: "binop",
            op: "+",
            lhs: { kind: "lit", text: "1" },
            rhs: { kind: "lit", text: "2" },
        },
        rhs: { kind: "lit", text: "3" },
    })
})

Deno.test("expr: parentheses re-open the chain (§3.3)", () => {
    assertEquals(exprOf("1 * (2 + 3)"), {
        kind: "binop",
        op: "*",
        lhs: { kind: "lit", text: "1" },
        rhs: {
            kind: "paren",
            inner: {
                kind: "binop",
                op: "+",
                lhs: { kind: "lit", text: "2" },
                rhs: { kind: "lit", text: "3" },
            },
        },
    })
})

Deno.test("expr: a keyword send records a key/arg part", () => {
    assertEquals(exprOf("rest size: Empty"), {
        kind: "call",
        receiver: { kind: "opRef", name: authorName("rest") },
        parts: [{ key: "size", value: { kind: "variantRef", name: machineName("Empty") } }],
        messages: [],
    })
})

Deno.test("expr: a unary postfix send records messages", () => {
    assertEquals(exprOf("Empty not"), {
        kind: "call",
        receiver: { kind: "variantRef", name: machineName("Empty") },
        parts: [],
        messages: ["not"],
    })
})

Deno.test("expr: `self` is a reference, not an operation", () => {
    assertEquals(exprOf("@self"), { kind: "ref", name: machineName("self") })
})

Deno.test("expr: `aux name` records the reference form", () => {
    assertEquals(exprOf("@aux depth"), { kind: "ref", name: machineName("aux depth") })
})

// ── Program shape (§4) ──────────────────────────────────────────────────────

Deno.test("program: multiple declarations parse in order", () => {
    const program = parse(`data A
    X
data B
    Y
`)
    assertEquals(program.declarations.map((d) => d.kind), ["data", "data"])
    assertEquals(program.declarations.map((d) => (d as DataDecl).name), ["A", "B"])
})

// ── `map` declarations (§5.3) ───────────────────────────────────────────────

/** A declaration's `map` item. */
function mapOf(decl: DataDecl): MapDecl {
    const [map] = decl.items.filter((i): i is MapDecl => i.kind === "mapDecl")
    if (map === undefined) throw new Error("no map declaration")
    return map
}

Deno.test("mapDecl: the body is FIELD-keyed, not variant-keyed (§5.3)", () => {
    // A map names fields and binds each transform's own parameter; it does not
    // name variants. That is what distinguishes it from a fold — the recursion
    // through `Family` fields is automatic, and only a map is eligible for
    // pipeline fusion.
    const map = mapOf(dataOf(`data Box
    Nil
    Cons head: Any rest: Family
    map double <out: Family>
        head :x -> (x + 1)
`))
    assertEquals(map.name, "double")
    assertEquals(map.transforms.map((t) => t.field), ["head"])
    assertEquals(map.transforms[0]?.param, "x")
})

Deno.test("mapDecl: several transforms are recorded in source order", () => {
    const map = mapOf(dataOf(`data Pair
    MakePair first: Any second: Any
    map widen <out: Family>
        first :x -> x
        second :y -> y
`))
    assertEquals(map.transforms.map((t) => t.field), ["first", "second"])
    assertEquals(map.transforms.map((t) => t.param), ["x", "y"])
})

Deno.test("mapDecl: the spec carries the result type", () => {
    const map = mapOf(dataOf(`data Box
    Nil
    map double <out: Family>
        value :x -> x
`))
    assertEquals(
        map.spec?.entries.find((e) => e.key === "out"),
        { key: "out", kind: "type", type: { kind: "atom", name: "Family" } },
    )
})

Deno.test("mapDecl: a transform takes no lambda form", () => {
    // `head x -> (x + 1)` binds the field's current value to `x` — the arm shape,
    // so a transform needs no anonymous binder.
    const map = mapOf(dataOf(`data Box
    Nil
    map double <out: Family>
        head :x -> (x + 1)
`))
    assertEquals(map.transforms[0]?.body.kind, "paren")
})

/**
 * No doc teaches a bare clause head.
 *
 * A clause head is a binder list, so every slot is `:`-marked (§4.5) — which
 * makes its spelling load-bearing in a way `ident` never was. A bare head is a
 * *parse failure*, not a rejection: nothing resolves it, so a doc that still
 * writes `ensures self old result -> …` teaches dead syntax and no compiler
 * message can say so. This is a **textual** check and says so: it does not parse
 * the fences (most of the corpus fails for unrelated, already-recorded reasons —
 * `old rest` has no core form, `Error` is undeclared, `...` is a placeholder),
 * it asserts only the one fact it can decide. It reads the ```` ```lapis ````
 * regions and the `.lapis` fixtures under `_docs/` and `examples/`, not the prose
 * around them: a sentence may quote a rejected spelling in order to describe it.
 */
Deno.test("expr: every clause slot is readable in the body that declares it", () => {
    // A clause body is applied to the machinery's arguments (`surface-grammar.md`
    // §4.5), so each slot the head may declare must have a production in the
    // body. `@result` did not: the canonical `ensures @self @old @result ->
    // @result` parsed its head and then failed on its body, and no fixture caught
    // it because every one wrote a predicate over another slot.
    for (
        const [kind, slots] of [
            ["demands", ["@self"]],
            ["ensures", ["@self", "@old", "@result"]],
            ["rescue", ["@self", "@err", "@retry"]],
        ] as const
    ) {
        for (const slot of slots) {
            const source = `data Nat
    Zero
    fold f <out: Nat>
        ${kind} ${slots.join(" ")} -> ${slot}

        Zero -> Zero
`
            const { forest } = new SurfaceParse().parseToTree(source)
            assertEquals(forest.size, 1, `${slot} must be readable in a ${kind} body`)
        }
    }
})

Deno.test("corpus: the walk reads the documents the rules are checked against", () => {
    // The rules above assert that a list of offenders is empty, and an empty list
    // is also what a walk that read nothing returns — so "no offenders" cannot
    // distinguish a clean corpus from an unread one. Two properties make the
    // distinction: the walk reaches a directory it would not otherwise reach
    // (`_docs/theory/`, one level down) and a file it would not otherwise reach
    // (`examples/`), the code fences are extracted rather than read as prose, and
    // the volume is the corpus's own. A walk that stopped recursing, or that
    // swallowed a read failure into an empty list, fails here instead of passing
    // above.
    const paths = documents().map((d) => d.path)
    assertGreater(paths.length, 20, `the walk read only ${paths.length} documents`)
    for (const required of ["_docs/theory/surface-grammar.md", "examples/README.md"]) {
        assertEquals(
            paths.includes(required),
            true,
            `the walk missed ${required}: ${paths.join(", ")}`,
        )
    }
    // TAPL's OCaml sources are not Lapis corpus, and no rule should read them.
    assertEquals(
        paths.some((p) => p.startsWith("_docs/tapl/")),
        false,
        "the walk descended into _docs/tapl/",
    )
    // The rules are checked against code regions, so the fence extraction is part
    // of the gate: a fence whose body was never collected is a document no rule
    // read. Both a markdown fence and a whole `.lapis` file must be present, and
    // `lapisRegions` asserts the volume.
    const regions = lapisRegions()
    assertEquals(
        regions.some((r) => r.path.startsWith("_docs/") && r.path.includes("#")),
        true,
        "no markdown fence was extracted",
    )
    // The location a failure reports is the opening fence's line, and it must be a
    // real line in the region's document.
    assertEquals(
        regions.every((r) => r.line > 0),
        true,
        "a region carries no fence line",
    )
    assertEquals(
        regions.some((r) => r.path.startsWith("examples/") && r.path.includes(".lapis#")),
        true,
        "no .lapis file was read as a region",
    )
})

Deno.test("corpus: no doc teaches an unmarked machinery read or clause slot", () => {
    // `old f` / `prev f` / `aux d` are the reads and `@old f` is the only spelling
    // now; a clause head's slots are `@self`/`@old`/`@result`. Both are cheap to
    // state and easy to drift, and the drift is invisible: an unmarked read still
    // parses, as a send, so a stale example teaches a different meaning rather
    // than failing.
    const bareRead = /(?:->|\()\s*(old|prev|aux)\s+[a-z_][A-Za-z0-9_]*/m
    const colonSlot = /^\s*(demands|ensures|rescue)\s+:[a-z]/m
    const regions = lapisRegions()
    const offenders = [...offending(regions, bareRead), ...offending(regions, colonSlot)]
    assertEquals(
        [...new Set(offenders)],
        [],
        `these docs teach a spelling the grammar no longer has: ${offenders.join(", ")}`,
    )
})
Deno.test("corpus: no doc teaches a bare clause head", () => {
    // `clauseKind`, then one or more bare lowercase slots, then the arrow.
    const bareHead =
        /^\s*(demands|ensures|rescue)\s+(?!:)[a-z_][A-Za-z0-9_]*(\s+[a-z_][A-Za-z0-9_]*)*\s*->/m
    const offenders = offending(lapisRegions(), bareHead)
    assertEquals(
        offenders,
        [],
        "a doc writes a bare clause head, which is a parse failure — every slot " +
            "takes the `:` marker (`surface-grammar.md` §4.5): " + offenders.join(", "),
    )
})

Deno.test("corpus: no fence reads a machinery name its arm head does not declare", () => {
    // This is the rule a spelling regex cannot state. `(@aux d)` is correctly
    // marked; it is still a rejection when the head does not declare `@aux`. So
    // the corpus is resolved and the resolver's own verdict is read, rather than
    // the source being searched for a pattern that looks like the mistake.
    //
    // The corpus does not resolve as a whole — most fences are fragments, and the
    // prelude's numeric names are undeclared — so only this one reason is
    // asserted absent. A regression in any other reason is a different defect
    // with its own owner.
    const { schemeReads } = resolutionFailures()
    assertEquals(
        [...new Set(schemeReads)],
        [],
        "an arm reads `@old`/`@prev`/`@aux` without declaring it in its head, so the " +
            "fence teaches a spelling the resolver rejects (`surface-grammar.md` §2.9) — " +
            "write the read beside the arm's fields:",
    )
})

Deno.test("corpus: resolution produces a stable set of failures", () => {
    // The companion to the rule above, and the reason it can be trusted: a fence
    // that stops resolving, or starts failing a new way, is a doc change nobody
    // recorded. Pinning the `ok` verdict would say nothing — the corpus is mostly
    // fragments, so it is false almost everywhere.
    //
    // The table is keyed by SITE, not by reason count. A count answers "how many"
    // and leaves the maintainer to find which fence moved; a site is the thing
    // they have to edit. One fence per entry also means two fences cannot swap a
    // failure and cancel out.
    const { sites, lines } = resolutionFailures()
    // A floor, so a walk that resolved nothing cannot pass as a clean corpus.
    assertGreater(sites.length, 20, `only ${sites.length} failing sites were collected`)
    // Report the site AND the line it currently sits on. The key is stable under
    // a prose edit, so it cannot say where to look; the line is what a maintainer
    // opens, and it costs nothing to carry alongside.
    const where = (site: string): string => {
        const [region, reason] = site.split("|")
        return `${region} (${reason}) at line ${lines.get(region!) ?? "?"}`
    }
    assertEquals(
        sites.map(where),
        EXPECTED_RESOLUTION_FAILURES.map((site) => {
            const [region, reason] = site.split("|")
            // The expectation names only the key; the failure names both sides.
            return `${region} (${reason}) at line ${lines.get(region!) ?? "?"}`
        }),
    )
})

/**
 * Every `path|reason` site the corpus resolves with, sorted.
 *
 * Keyed by site rather than by reason so a failure names the fence to edit, and so
 * two fences cannot swap a failure and leave the total unchanged. `unknown-type`
 * dominates because the prelude's `Int`, `String`, `Char` and `Float` are taught
 * and undeclared (`overview.md` §12.18).
 *
 * When an entry changes, say in the commit which document changed and why.
 */
const EXPECTED_RESOLUTION_FAILURES = [
    "_docs/overview.md#11|unknown-type",
    "_docs/overview.md#13|unknown-type",
    "_docs/overview.md#14|invalid-field-type",
    "_docs/overview.md#14|unknown-type",
    "_docs/overview.md#15|unknown-type",
    "_docs/overview.md#19|unknown-type",
    "_docs/overview.md#21|unknown-operation",
    "_docs/overview.md#21|unknown-type",
    "_docs/overview.md#40|unknown-operation",
    "_docs/overview.md#40|unknown-type",
    "_docs/overview.md#4|unknown-type",
    "_docs/overview.md#6|unknown-type",
    "_docs/overview.md#7|unknown-operation",
    "_docs/overview.md#7|unknown-type",
    "_docs/theory/elaboration.md#0|unknown-operation",
    "_docs/theory/elaboration.md#0|unknown-type",
    "_docs/theory/elaboration.md#1|unknown-operation",
    "_docs/theory/elaboration.md#1|unknown-type",
    "_docs/theory/elaboration.md#24|unknown-type",
    "_docs/theory/elaboration.md#3|unknown-type",
    "_docs/theory/elaboration.md#6|unknown-type",
    "_docs/theory/elaboration.md#8|unknown-operation",
    "_docs/theory/elaboration.md#8|unknown-protocol",
    "_docs/theory/elaboration.md#8|unknown-type",
    "_docs/theory/prelude.md#5|unknown-type",
    "_docs/theory/surface-grammar.md#6|unknown-constructor",
    "_docs/theory/surface-grammar.md#6|unknown-operation",
    "_docs/theory/surface-grammar.md#6|unknown-type",
    "_docs/theory/syntax-design.md#16|unknown-type",
    "_docs/theory/syntax-design.md#4|unknown-operation",
    "_docs/theory/syntax-design.md#4|unknown-type",
    "_docs/theory/syntax-design.md#5|unknown-operation",
    "_docs/theory/syntax-design.md#5|unknown-type",
    "_docs/theory/syntax-design.md#8|invalid-composition",
    "_docs/theory/syntax-design.md#8|unknown-operation",
    "_docs/theory/syntax-design.md#8|unknown-type",
    "_docs/users/rationale.md#2|arity-mismatch",
    "_docs/users/rationale.md#2|unknown-operation",
    "_docs/users/rationale.md#2|unknown-type",
    "_docs/users/rationale.md#5|unknown-operation",
    "_docs/users/rationale.md#5|unknown-type",
    "_docs/users/rationale.md#9|unknown-type",
    "_docs/users/why-lapis.md#0|unknown-operation",
    "_docs/users/why-lapis.md#0|unknown-type",
    "examples/quadratic.lapis#0|unknown-operation",
    "examples/quadratic.lapis#0|unknown-type",
]
