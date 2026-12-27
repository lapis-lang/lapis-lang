import { DataType, Family, Field, TypeEnv, TypeRegistry, Variant } from "../src/index.ts"
import { LCTypeCheck } from "../src/core/typing_grammar.ts"

const registry = new TypeRegistry()
const Nat = DataType.define("Nat").addVariant(
    new Variant("Zero", []),
    new Variant("Succ", [new Field("pred", Family)]),
).build()
const Bool = DataType.define("Bool").addVariant(
    new Variant("True", []),
    new Variant("False", []),
).build()
const W = DataType.define("W").addVariant(new Variant("MkW", [new Field("v", Bool)])).build()
for (const t of [Nat, Bool, W]) registry.register(t)

// Instrument `_forward`: log the span it slices out of the ORIGINAL input.
class Spy extends LCTypeCheck {
    protected override _forward<T>(input: string, span: unknown, start: unknown): Set<T> {
        const s = span as { start: number; end: number }
        console.log(
            `  _forward len=${input.length} ${s.start}..${s.end} slice=${JSON.stringify(input.slice(s.start, s.end))}`,
        )
        return super._forward<T>(input, span as never, start as never)
    }
}

const INNER = "fold [Bool] True() { True() -> Zero(), False() -> Zero() }"
const src = `\\e:W. fold [W] e { MkW(v) -> ${INNER} }`
console.log("SOURCE:", JSON.stringify(src))
console.log([...new Spy().setRegistry(registry).parseWith(src, new TypeEnv())].map(String))
