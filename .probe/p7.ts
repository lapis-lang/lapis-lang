import { resolveProgram, SurfaceParse } from "../src/surface/index.ts"

function dump(label: string, body: string) {
    const src = `data Nat
    Z
    S pred: Family
    fold size <out: Nat>
        Z -> Z
        S pred -> S pred: pred
    fold g <out: Nat>
        Z -> Z
        S pred -> ${body}
`
    const program = new SurfaceParse().parseProgram(src)
    if (program === undefined) {
        console.log(`${label}: NO PARSE`)
        return
    }
    const res = resolveProgram(program)
    console.log(`${label}: resolve=${res.ok ? "ok" : JSON.stringify(res.errors.map((e: any) => e.reason))}`)
    for (const e of res.errors) console.log(`   ${e.reason}: ${e.message}`)
}

dump("pred size  (declared op, unary)", "pred size")
dump("pred pred  (binding as selector, unary)", "pred pred")
dump("pred bogus (undeclared, unary)", "pred bogus")
dump("pred value: Z (keyword, undeclared selector)", "pred value: Z")
