import { resolveProgram, SurfaceParse } from "../src/surface/index.ts"

function dump(label: string, source: string) {
    const src = source.endsWith("\n") ? source : source + "\n"
    const program = new SurfaceParse().parseProgram(src)
    if (program === undefined) {
        console.log(`${label}: NO PARSE`)
        return
    }
    const decl = program.declarations[0] as any
    const fold = decl.folds?.[0]
    const clauses = fold?.contractClauses ?? []
    for (const c of clauses) {
        console.log(`${label}: kind=${c.kind} head=${JSON.stringify(c.bindings)}`)
        console.log(`   body=${JSON.stringify(c.body)}`)
    }
    const res = resolveProgram(program)
    console.log(`   resolve=${res.ok ? "ok" : JSON.stringify(res.errors.map((e: any) => e.reason))}`)
}

// Clauses precede the arms as ONE block, separated from the arms by a blank line.
const HEAD = `data List
    Nil
    Cons head: Any rest: Family
    fold pop <out: List, in: List>
`

dump(
    "clause old/result slots",
    `${HEAD}        ensures self old result in -> result

        Nil -> Nil
        Cons head rest -> rest
`,
)

dump(
    "clause body old size",
    `${HEAD}        ensures self old result in -> old size

        Nil -> Nil
        Cons head rest -> rest
`,
)

dump(
    "clause body old head",
    `${HEAD}        ensures self old result in -> old head

        Nil -> Nil
        Cons head rest -> rest
`,
)
