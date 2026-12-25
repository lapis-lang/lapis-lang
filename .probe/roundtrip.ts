import {
    elaborateProgram,
    LCEval,
    LCTypeCheck,
    resolveProgram,
    SurfaceParse,
    TypeEnv,
    ValueEnv,
} from "../src/index.ts"

const SRC = `data Nat
    Zero
    Succ pred: Family
    fold plus <in: Nat, out: Nat>
        Zero -> in
        Succ pred -> Succ pred: pred
    fold f <in: Nat, out: Nat>
        Zero -> in
        Succ pred -> pred plus: in
`
const program = new SurfaceParse().parseProgram(SRC)!
if (!resolveProgram(program).ok) throw new Error("resolve failed")
const elab = elaborateProgram(program)
const f = elab.operations.find((o) => o.name === "f")!

const tys = [...new LCTypeCheck().setRegistry(elab.registry).setOpRegistry(elab.opRegistry)
    .parseWith(f.definition, new TypeEnv())]
console.log(`definition = ${f.definition}`)
console.log(`core types  = ${JSON.stringify(tys.map((t) => t.toString()))}`)
console.log(`declared    = ${JSON.stringify(f.paramTypes.map((t) => t.toString()))}`)

const vals = [...new LCEval().setRegistry(elab.registry).setOpRegistry(elab.opRegistry)
    .parseWith(f.definition, new ValueEnv())]
console.log(`core evals  = ${vals.length} value(s)`)
