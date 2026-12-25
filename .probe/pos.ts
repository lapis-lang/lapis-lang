import { resolveProgram, SurfaceParse } from "../src/surface/index.ts"

function go(label: string, body: string) {
    const src = `data Nat
    Zero
    Succ pred: Family
    fold size <out: Nat>
        Zero -> Zero
        Succ pred -> Succ pred: pred
    fold f <out: Nat>
        Zero -> Zero
        Succ pred -> ${body}
`
    const program = new SurfaceParse().parseProgram(src)
    if (program === undefined) {
        console.log(`${label}: NO PARSE`)
        return
    }
    const res = resolveProgram(program)
    console.log(`${label}: ${res.ok ? "ok" : JSON.stringify(res.errors.map((e: any) => e.reason))}`)
}

// A BINDING in each send position (only `pred` is bound here).
go("binding as message:   pred size", "pred size")
go("binding as message2:  pred pred", "pred pred")
go("binding as operator:  pred pred pred", "pred pred pred")
go("binding as selector:  pred pred: Zero", "pred pred: Zero")
// Declared op in each send position.
go("op as message:        pred size", "pred size")
go("op as operator:       pred size pred", "pred size pred")
go("op as selector:       pred size: Zero", "pred size: Zero")
// Undeclared in each send position.
go("undeclared message:   pred bogus", "pred bogus")
go("undeclared operator:  pred bogus pred", "pred bogus pred")
go("undeclared selector:  pred bogus: Zero", "pred bogus: Zero")
