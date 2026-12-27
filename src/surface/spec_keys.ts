/**
 * The spec record's vocabulary — the closed set of keys a `< … >` record accepts,
 * and the value **shape** each one admits.
 *
 * One owner, because two passes need it and they must agree. Resolution decides
 * whether a key is one the language reads; the grammar decides which production
 * its value takes. Keeping those two answers apart is what let `aux` reach the
 * parser as a reference-taking key while nothing checked that it *had* a
 * reference (`overview.md` §12.35 records the general shape of that defect).
 *
 * `laws.ts` owns the law vocabulary (`LAW_KINDS`) and its argument partition
 * (`ARGUMENT_KINDS`, `OPERATION_ARGUMENT_KINDS`); this module reads them rather
 * than restating them, so a kind added there is a claim key here without an edit.
 */

import { ARGUMENT_KINDS, isLawKind, LAW_KINDS, OPERATION_ARGUMENT_KINDS } from "../core/laws.ts"

/**
 * Keys whose value is a **type**.
 *
 * A non-type value is a parse failure rather than a silently accepted
 * expression: the key names the operation's signature, so `in: 5` cannot denote
 * one.
 */
export const SHAPE_SPEC_KEYS = ["in", "out"] as const

/**
 * Keys whose value is a **`#name` reference** to an operation.
 *
 * `aux` names the companion fold, `inverse` the map's partner, and
 * `distributive` the law's operand operation. They differ in what they mean and
 * not in what they admit, which is why one arm serves all three.
 */
export const REF_SPEC_KEYS = ["aux", "inverse", "distributive"] as const

/**
 * Keys that opt into a **recursion scheme** and take no value of their own.
 *
 * `aux` appears in two groups on purpose: it is a scheme opt-in *and* it names
 * the companion the scheme reads, which is why its value is a reference rather
 * than a bare flag.
 */
export const SCHEME_SPEC_KEYS = ["para", "histo", "aux"] as const

/** Whether the key's value is a `#name` reference. */
export function isRefSpecKey(key: string): boolean {
    return (REF_SPEC_KEYS as readonly string[]).includes(key)
}

/**
 * Whether the key's value is a **term** — a law whose schema instantiates one.
 *
 * A term is an ordinary expression, so its names resolve with the body's rules;
 * this is the partition `laws.ts` publishes, not a second list.
 */
export function isTermSpecKey(key: string): boolean {
    return ARGUMENT_KINDS.some((kind) => kind === key)
}

/** Whether the key is a **claim** — a law, whatever its argument shape. */
export function isClaimSpecKey(key: string): key is string {
    return isLawKind(key)
}

/** Whether the law's argument is an **operation** rather than a value. */
export function isOperationClaimSpecKey(key: string): boolean {
    return OPERATION_ARGUMENT_KINDS.some((kind) => kind === key)
}

/**
 * Every key the record reads, in one list.
 *
 * Deduped, because the groups overlap by design: `aux` is a scheme key and a
 * reference key, and `distributive`/`inverse` are operation arguments *and* law
 * kinds. The count is what the unknown-key diagnostic quotes, so counting one
 * key twice would overstate the vocabulary.
 */
export const SPEC_KEYS: readonly string[] = [
    ...new Set<string>([
        ...SHAPE_SPEC_KEYS,
        ...SCHEME_SPEC_KEYS,
        ...REF_SPEC_KEYS,
        ...LAW_KINDS,
    ]),
]
