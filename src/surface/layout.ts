/**
 * Surface layout primitives.
 *
 * L1: a block's contents sit at exactly the introducing line's column + 4.
 * L2: a newline separates body lines; blank lines and comments are eaten
 * between them.
 *
 * Spaces only, never tabs — the indent unit is four spaces, so a tab would make
 * a column a matter of the reader's tab width. Comments are the exception: their
 * content is free text. The engine's own `ws` family is unusable here because it
 * is newline-inclusive (a line would swallow its terminator) and admits tabs;
 * this module supplies the newline-excluding, spaces-only counterparts.
 *
 * The column is threaded through `@rule` method parameters, which the engine
 * memoizes per `(instance, method, arguments)` — no pre-pass, no token rewriting.
 */

import { empty, epsilon, literal, or, type Parser, pred } from "@lapis-lang/lang-forma"

/** The indent unit. */
export const INDENT_UNIT = 4

/** A top-level declaration's body column. */
export const DECL_BODY_COLUMN = INDENT_UNIT

/** Case arms and contracts inside a fold body. */
export const ARM_COLUMN = INDENT_UNIT * 2

/** A multi-line case arm body. */
export const ARM_BODY_COLUMN = INDENT_UNIT * 3

/**
 * The column a construction's field pairs continue at, when it spans lines.
 *
 * L1 says a block's contents sit one unit deeper than the line introducing it,
 * so a construction continuing inside a body uses that body's own column rather
 * than a column of its own — there is no extra tier. Every body form at
 * `ARM_BODY_COLUMN` supplies it, which is why an arm, a `map` transform, and a
 * clause body all get the continuation for free.
 *
 * A construction reached where no body column is in scope takes no continuation
 * column (`undefined`), so its pairs stay on one line: a spec entry's value, a
 * parenthesized expression, and a keyword part's value.
 */
export type ConstructionContinuation = number

/** Match exactly `n` spaces; `n === 0` is the empty match (a column-0 line). */
export function spaces(n: number): Parser<string> {
    return literal(" ".repeat(n))
}

/** `\r\n` or `\n` — longest-first so the two-character form is not shadowed. */
export const newline: Parser<string> = or(literal("\r\n"), literal("\n"))

/** One horizontal whitespace character: a space, never a tab. */
export const hwsChar: Parser<string> = pred(
    (c: string) => c === " ",
    "<space>",
)

/**
 * Zero or more spaces — the separator *within* a line. A line's end is
 * `newline`'s job, so a line-ending production must not expect this to reach it.
 */
export const hws: Parser<string> = hwsChar.many().map((cs: string[]) => cs.join(""))

/** One or more spaces — a required in-line gap, so `Push value` ≠ `Pushvalue`. */
export const hws1: Parser<string> = hwsChar.many().bind(
    (cs: string[]) => cs.length === 0 ? empty<string>() : epsilon(cs.join("")),
)

/**
 * A block comment: `comment ::= opener content* closer` with
 * `content ::= [^*] | star-not-before-slash` (`surface-grammar.md` §2.6) — any
 * non-star, or a star that begins no closing delimiter.
 *
 * **One level: the first closer ends it.** A comment cannot hold a further
 * comment, and there are no escapes, so prose may not contain the close
 * delimiter at all. That is the deliberate trade for a scanner with one
 * derivation per position: a nested form's content alternation overlaps the
 * whole opener, so a run of delimiters costs 2^n derivations rather than n.
 */
export const comment: Parser<string> = literal("/*").bind(() => commentBody(false))

/**
 * A comment's content, up to the first closing delimiter.
 *
 * **The closer is exclusive, so over-closing is an error.** Content may not step
 * over a close delimiter — the only way past one is the closer arm — which is what
 * makes a body containing a second close delimiter unterminated code rather than a
 * reading.
 *
 * **A star is content unless a slash follows it.** `surface-grammar.md` §2.6's
 * `content` production admits a star that begins no closer, so a comment whose last
 * content character is a star — the run before the delimiter — must parse; that is
 * the shape an author writes when prose ends in Markdown bold.
 *
 * Both hold with one derivation per position by threading `afterStar`: immediately
 * after a star the slash arm is *absent*, so the star-then-slash reading exists
 * once, as the closer.
 */
function commentBody(afterStar: boolean): Parser<string> {
    const closer = literal("*/").map(() => "")
    const star = literal("*").bind((c) => commentBody(true).map((rest) => c + rest))
    const slash = literal("/").bind((c) => commentBody(false).map((rest) => c + rest))
    const plain = pred((c: string) => c !== "*" && c !== "/", "<comment-char>").bind((
        c,
    ) => commentBody(false).map((rest) => c + rest))
    return afterStar ? or(closer, star, plain) : or(closer, star, slash, plain)
}

/**
 * A line's trailing spaces, an optional comment, then its newline — every block
 * line ends this way, so a trailing comment needs no per-site handling. The
 * whitespace and comment interleave, so both `expr /* note *\/` and
 * `expr/* note *\/` are trailing comments. Returns the newline, so a caller can
 * tell a line end from end-of-input.
 *
 * The two alternatives are disjoint on whether a comment is present, which is what
 * keeps a line's derivation unique: one run of trailing spaces must not be
 * splittable between the space productions on either side of an absent comment,
 * since that gives `n` spaces `n + 1` derivations and the counts compound per line.
 */
export const lineEnd: Parser<string> = or(
    hws.then(comment).then(hws).then(newline).map((pairs) => pairs[1] as string),
    hws.then(newline).map((pairs) => pairs[1] as string),
)

/** A blank line: optional horizontal space, then a newline. */
const blankLine: Parser<string> = hws.then(newline).map(() => "")

/** A comment-only line: optional space, a comment, optional space, a newline. */
const commentLine: Parser<string> = hws.then(comment).then(hws).then(newline).map(
    () => "",
)

/**
 * Zero or more blank and comment-only lines — what L2 consumes between items.
 * Indentation is not consumed: a blank line's spaces belong to no block, so the
 * next item's own `spaces(column)` still matches.
 */
export const trivia: Parser<string> = or(blankLine, commentLine).many().map(
    (xs: string[]) => xs.join(""),
)

/**
 * At least one line that is not a body item.
 *
 * A block introduces one subject, so the boundary between two kinds of item in
 * one body is a visible break rather than an invisible one — a contract block
 * and the arms it governs are separated by this, never merely by a newline
 * (`surface-grammar.md` §4.3). A blank line or a comment-only line both count,
 * and how many appear is free: this is a break, not a formatting quota.
 *
 * Every line of the break is claimed here, and the repetition is over the two
 * line forms rather than over `trivia`. That is what keeps the derivation
 * unique: a shape like `oneLine trivia` would split two blank lines between
 * `oneLine` and `trivia` at every boundary, giving n lines n+1 derivations —
 * the same doubling `surface-grammar.md` §2.7 records for the line-end rule.
 */
export const gap: Parser<string> = or(blankLine, commentLine).many().bind((lines) =>
    (lines as string[]).length === 0 ? empty<string>() : epsilon((lines as string[]).join(""))
)
