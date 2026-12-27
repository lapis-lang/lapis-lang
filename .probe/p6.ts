import {
    DataType,
    Family,
    Field,
    LCEval,
    LCTypeCheck,
    OpRegistry,
    OpSig,
    TypeEnv,
    TypeRegistry,
    ValueEnv,
    Variant,
} from "../src/index.ts"

const registry = new TypeRegistry()
const opRegistry = new OpRegistry()

const Nat = DataType.define("Nat")
    .addVariant(new Variant("Zero", []))
    .addVariant(new Variant("Succ", [new Field("pred", Family)]))
    .build()
registry.register(Nat)

const Bool = DataType.define("Bool")
    .addVariant(new Variant("True", []))
    .addVariant(new Variant("False", []))
    .build()
registry.register(Bool)

const List = DataType.define("List")
    .addVariant(new Variant("Empty", []))
    .addVariant(new Variant("Push", [new Field("value", Nat), new Field("rest", Family)]))
    .build()
registry.register(List)

const ParaPair = DataType.define("para$pop")
    .addVariant(new Variant("MkPara", [new Field("res", Bool), new Field("raw", List)]))
    .build()
registry.register(ParaPair)

const permissive = { checkDefinition: () => undefined }

opRegistry.declare(
    new OpSig(
        "isEmpty",
        [List],
        Bool,
        "\\xs:List. fold [Bool] xs { Empty() -> True(), Push(value rest) -> False() }",
    ),
    permissive,
)

const popDef = `\\e:List. fold [Bool] (fold [para$pop] e {
    Empty() -> #para$pop MkPara(True(), #List Empty()),
    Push(value rest) -> #para$pop MkPara(
        #isEmpty(fold [para$pop] rest { MkPara(r raw) -> raw }),
        #List Push(value, fold [para$pop] rest { MkPara(r raw) -> raw })
    )
}) { MkPara(r raw) -> r }`

for (
    const [label, src] of [
        ["pop(Empty)", `(${popDef}) (#List Empty())`],
        ["pop(1:Empty)", `(${popDef}) (#List Push(Succ(Zero()), #List Empty()))`],
    ] as const
) {
    const typed = [
        ...new LCTypeCheck().setRegistry(registry).setOpRegistry(opRegistry)
            .parseWith(src, new TypeEnv()),
    ]
    const valued = [
        ...new LCEval().setRegistry(registry).setOpRegistry(opRegistry)
            .parseWith(src, new ValueEnv()),
    ]
    console.log(`\n${label}: types=${typed.length} evals=${valued.length}`)
    if (typed.length > 0) console.log(`  :: ${typed[0]!.toString()}`)
    if (valued.length > 0) console.log(`  = ${valued[0]!.renderSource()}`)
}
