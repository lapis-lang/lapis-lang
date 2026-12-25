import { elaborateProgram, resolveProgram, SurfaceParse } from "../src/surface/index.ts"

function go(label: string, clause: string) {
    const src = `data Stack
    Empty
    Push value: Any rest: Family
    fold pop <in: Any, out: Stack>
${clause}

        Empty -> Empty
        Push value rest -> Push value: value rest: rest
`
    const program = new SurfaceParse().parseProgram(src)
    if (program === undefined) {
        console.log(`${label}: NO PARSE`)
        return
    }
    const res = resolveProgram(program)
    if (!res.ok) {
        console.log(`${label}: resolve ${JSON.stringify(res.errors.map((e: any) => e.reason))}`)
        return
    }
    const elab = elaborateProgram(program)
    console.log(`${label}: resolve ok; elab=${elab.ok} ${JSON.stringify(elab.errors.map((e) => e.reason))}`)
}

go("A: keep retry, body -> err", "        rescue self err in retry -> err")
go("B: drop retry, body -> err", "        rescue self err in -> err")
go("C: the corpus spelling", "        rescue self err in retry -> retry value: 0")
