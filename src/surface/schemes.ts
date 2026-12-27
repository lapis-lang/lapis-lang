/**
 * The recursion schemes a `fold` spec record may declare.
 *
 * A scheme is declared in the spec record and read in an arm body, and the two
 * spellings differ, so both passes need the same mapping: resolution uses it to
 * decide whether a prefixed read names a declared scheme, and elaboration uses
 * it to decide what shape the fold's σ must have. Copying the table into the
 * second pass would let the two disagree about which scheme a fold declares,
 * and that disagreement would be silent — a fold would resolve as a
 * paramorphism and elaborate as an ordinary fold.
 */

import type { SpecRecord } from "./ast.ts"

/** The schemes a {@link FoldDecl}'s spec record may declare. */
export type SchemeRead = "old" | "prev" | "aux"

/**
 * The spec key that declares each scheme, paired with the name its read uses.
 *
 * The two differ for one scheme: a fold declares `<histo>` and reads `prev`, and
 * declares `<aux: #d>` while reading `aux d`.
 */
export const SCHEME_SPEC_KEYS: Readonly<Record<SchemeRead, string>> = {
    old: "para",
    prev: "histo",
    aux: "aux",
}

/**
 * The schemes a declaration's spec record declares.
 *
 * `para` and `histo` are bare flags; `aux` carries the auxiliary fold's name, and
 * the *declaration* is what makes `aux d` readable — the read site names the
 * companion rather than declaring it.
 */
export function declaredSchemes(spec: SpecRecord | undefined): ReadonlySet<SchemeRead> {
    const schemes = new Set<SchemeRead>()
    const entries = spec?.entries ?? []
    for (const [scheme, key] of Object.entries(SCHEME_SPEC_KEYS)) {
        if (entries.some((entry) => entry.key === key)) {
            schemes.add(scheme as SchemeRead)
        }
    }
    return schemes
}

/**
 * The auxiliary fold a zygomorphism names (`<aux: #d>` → `d`).
 *
 * A zygomorphism's `<aux:>` is the one scheme declaration that also carries a
 * *name*, so the emitter needs it as a value rather than as a flag. `undefined`
 * for every other scheme, and for an `<aux>` that carries no reference.
 */
export function declaredCompanion(spec: SpecRecord | undefined): string | undefined {
    const entry = spec?.entries.find((e) => e.key === SCHEME_SPEC_KEYS.aux)
    return entry?.kind === "ref" ? entry.name : undefined
}
