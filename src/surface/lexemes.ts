/**
 * Lexical productions for the surface language — `surface-grammar.md` §2.
 *
 * Kept separate from the grammar class so the character-level rules live in one
 * place: identifiers, PascalCase names, keywords and their guard, symbolic
 * operation names, and the literal spellings.
 */

import { char, empty, epsilon, literal, or, type Parser, pred } from "@lapis-lang/lang-forma"
import { isSymbolicOpChar as coreIsSymbolicOpChar } from "../core/ops.ts"

/**
 * The keywords of §2.5.
 *
 * A keyword may not be an identifier, and a keyword must be followed by a
 * non-`alnum` character (`dataFoo` is an identifier, `data` is a keyword).
 */
export const SURFACE_KEYWORDS: readonly string[] = [
    "data",
    "behavior",
    "protocol",
    "relation",
    "query",
    "io",
    "fold",
    "unfold",
    "map",
    "merge",
    "scan",
    "satisfies",
    "demands",
    "ensures",
    "invariant",
    "rescue",
    "Family",
    "Self",
] as const

/** `alnum ::= alpha | digit` (`surface-grammar.md` §2.1). */
export const isAlnum = (c: string): boolean => /[A-Za-z0-9_]/.test(c)

/**
 * `alphaLower ::= "a" … "z"` (`surface-grammar.md` §2.1).
 *
 * `_` is deliberately absent: it is the discard token (`surface-grammar.md`
 * §2.2), not a letter an identifier may start with. `alnum` keeps it, so a name
 * may still _continue_ with one (`in_`, `rest_raw`) — only the first character is
 * restricted.
 */
export const isLowerStart = (c: string): boolean => /[a-z]/.test(c)

/** `alphaUpper ::= "A" … "Z"` (`surface-grammar.md` §2.1). */
export const isUpperStart = (c: string): boolean => /[A-Z]/.test(c)

/**
 * The discard token (`surface-grammar.md` §2.2): a lone `_`, which is not an
 * identifier and not a keyword.
 *
 * One token, two meanings, decided by position. In a **head** it discards the slot at that position —
 * the author names nothing, so nothing can be read and no field's name can collide with it. Since a
 * real binder is written `:name` (`surface-grammar.md` §2.2.1), `_` is the one binder that
 * introduces nothing. In **term position** it is reserved and has no production at all: the meaning
 * it is held for is partial application, which no spelling has yet.
 */
export const underscore: Parser<string> = literal("_")

/**
 * The meta-binding marker (`surface-grammar.md` §2.2.1): `@name` is a value the
 * **machinery** supplies, so `@` is a namespace rather than a decoration.
 *
 * `@` is free: it is not a symbolic-operator character (§2.3), not an `ident` or
 * `pascalIdent` start (§2.2), and not the beginning of any other production, so
 * a leading `@` has exactly one possible reading.
 *
 * **It must never reach the emitter.** The core spells its raw-text type
 * `@Token`, so an `@` in emitted text would forge a core-owned type name; a
 * marked name is lowered by `coreSpelling` before any emission path sees it.
 */
export const metaMarker: Parser<string> = char("@")

/**
 * The characters a symbolic operation name may be built from
 * (`surface-grammar.md` §2.3).
 *
 * Delegates to the core's definition rather than restating it: the surface
 * operator lexeme and the core operation-name lexeme index the same language,
 * and two copies of an alphabet drift. The set is the non-delimiter
 * punctuation, which is what keeps the operator alphabet disjoint from the
 * core's syntax alphabet.
 */
export const isSymbolicOpChar = coreIsSymbolicOpChar

/**
 * Follow an identifier-continuation character, greedily, into a string.
 *
 * The engine's `pred` matches exactly one character, so a run is built by
 * `many()` and joined here — the one place that shape is written.
 */
export function charsWhere(p: (c: string) => boolean, label: string): Parser<string> {
    return pred(p, label).many().map((cs: string[]) => cs.join(""))
}

/**
 * A keyword (§2.5), guarded: the match must not be continued by an `alnum`
 * character, so `dataFoo` is an identifier rather than `data` + `Foo`.
 */
export function keyword(word: string): Parser<string> {
    return literal(word).bind(() =>
        pred(isAlnum, "<keyword-guard>").opt().bind((next) =>
            next === undefined ? epsilon(word) : empty<string>()
        )
    )
}

/**
 * A named identifier: a lower-case start, then a run of `alnum` characters,
 * rejecting keywords (§2.2).
 */
export const ident: Parser<string> = pred(isLowerStart, "<ident-start>")
    .bind((first) =>
        charsWhere(isAlnum, "<ident-rest>").bind((rest) => {
            const name = first + rest
            return SURFACE_KEYWORDS.includes(name) ? empty<string>() : epsilon(name)
        })
    )

/**
 * The keywords a **head** may write as a name.
 *
 * Only the ones a term can read: `reference` (`surface-grammar.md` §2.3) spells
 * `self`, `Family`, `Self`, `old`, `prev` and `aux`, and `in` is read from a
 * body as a keyword of its own. A head that binds one of these is rejected at the
 * name by `reserved-binding-name` rather than at the parse, which is the better
 * diagnostic — so they parse and the resolver reports them.
 *
 * Every other keyword names nothing a body could write, so a binder spelling one
 * is a parse failure rather than a name that binds an unreadable value.
 */
export const HEAD_KEYWORDS: readonly string[] = [
    "Family",
    "Self",
] as const

/**
 * A PascalCase identifier: an upper-case start, then `alnum` (§2.2).
 *
 * `Family` and `Self` are keywords (§2.5) and so are excluded here — they are
 * references (§3.5), not names.
 */
export const pascalIdent: Parser<string> = pred(isUpperStart, "<pascal-start>")
    .bind((first) =>
        charsWhere(isAlnum, "<pascal-rest>").bind((rest) => {
            const name = first + rest
            return SURFACE_KEYWORDS.includes(name) ? empty<string>() : epsilon(name)
        })
    )

/**
 * A symbolic operation name (`surface-grammar.md` §2.3): a contiguous run of
 * operator characters, recognised by longest match among *declared* operators.
 *
 * The longest-match refinement needs the declaration table and so belongs to
 * name resolution; this production accepts any run. Resolution does **not** yet
 * report an undeclared operator, so an unknown symbol is currently passed
 * through into the emitted core text, where the core's own parse fails. See
 * `surface-grammar.md` §5.
 */
export const symbolicOp: Parser<string> = charsWhere(isSymbolicOpChar, "<symbolic-op>")
    .bind((op) => op === "" ? empty<string>() : epsilon(op))

/**
 * A quoted string literal — `'"' ( char | escape )* '"'` (`surface-grammar.md` §2.4).
 *
 * The delimiter escapes are pinned; the fuller escape vocabulary is open (§9.1).
 */
export const stringLiteral: Parser<string> = char('"').bind(() =>
    quotedBody('"').map((body) => `"${body}"`)
)

/** A quoted character literal — `"'" ( char | escape ) "'"` (`surface-grammar.md` §2.4). */
export const charLiteral: Parser<string> = char("'").bind(() =>
    quotedBody("'").map((body) => `'${body}'`)
)

/** The body of a quoted literal up to its (unescaped) closing delimiter. */
function quotedBody(delimiter: string): Parser<string> {
    return or(
        // An escaped delimiter is content: the backslash consumes the next char.
        char("\\").bind(() =>
            pred((c: string) => c !== "\n", "<escape-char>").bind((c) =>
                quotedBody(delimiter).map((rest) => `\\${c}${rest}`)
            )
        ),
        // The closing delimiter ends the body.
        char(delimiter).map(() => ""),
        // Anything else is content.
        pred((c: string) => c !== delimiter && c !== "\\" && c !== "\n", "<string-char>")
            .bind((c) => quotedBody(delimiter).map((rest) => c + rest)),
    )
}

/**
 * `literal` from `surface-grammar.md` §2.4: whatever text a declared pattern matched.
 *
 * A pattern-driven lexer needs the declaration table, which the pipeline does
 * not yet thread into the lexer. The digits-only form below is the subset the
 * `examples/` fixtures need; the general form arrives with the lexer work.
 */
export const patternLiteral: Parser<string> = pred(
    (c: string) => /[0-9-]/.test(c),
    "<pattern-literal>",
).many().bind((cs: string[]) => {
    const text = cs.join("")
    // A lone `-` with no digits is not a literal — it is the subtraction
    // operator, which the expression grammar reads.
    return /^-?[0-9]+$/.test(text) ? epsilon(text) : empty<string>()
})
