/**
 * Elaboration: surface declarations → core μ-types + `Ω` operations.
 *
 * The core represents terms as concrete LC syntax — `OpSig.definition` is source
 * text, parsed and applied on demand by `LCEval.evalOp`. So elaboration emits
 * source text rather than constructing a core AST, and the result is checked by
 * exactly the machinery that checks hand-written core terms:
 *
 *   data Stack / Empty / Push value: Any rest: Family / fold size
 *     →  \e:Stack. fold [Stack] e { Empty() -> 0, Push(_, rest) -> (1 + rest) }
 */

import {
    Any,
    AnyType,
    DataType,
    Family,
    FamilyType,
    Field,
    Nothing,
    NothingType,
    TypeEnv,
    type TypeSlot,
    Variant,
} from "../core/types.ts"

import {
    isLawKind,
    isSubtype,
    LawDeclarationError,
    type LawKind,
    LawRegistry,
    LCTypeCheck,
    OP_NAME_SIGIL,
    OpDeclarationError,
    OpRegistry,
    OpSig,
    renderOperationName,
    type Type,
} from "../core/index.ts"

import { LC_RESERVED_WORDS, TypeRegistry } from "../core/grammar.ts"

import type {
    AtomType,
    CaseArm,
    ContractClause,
    DataDecl,
    Expr,
    FieldTransform,
    FoldDecl,
    MapDecl,
    MergeDecl,
    Name,
    Primary,
    ProtocolDecl,
    ProtocolMember,
    ScanDecl,
    SpecEntry,
    SpecRecord,
    SurfaceProgram,
    UnfoldDecl,
} from "./ast.ts"

import { declaredCompanion, declaredSchemes, type SchemeRead } from "./schemes.ts"

/**
 * The recursion scheme a fold declares, elaborated to the encoding its emission
 * needs.
 *
 * A `<para>` fold's σ is not its declared `out:` — it is a **pair** of that
 * result and the raw subterm, because a paramorphism's handler sees both the
 * already-folded child and the child itself (`elaboration.md` §4.1; `lc.md` §5.2's
 * bottom-up rule is why the two differ). The core has no product type
 * (`lc.md` §2.1), so the pair is a **declared** single-variant data type, minted
 * here rather than written in the source because it is an encoding, not
 * something an author declares.
 */
interface Paramorphism {
    /** The minted `MkPara(res: R, raw: T)` type. */
    readonly type: DataType
    /** The projection of the pair's `res` component — the fold's own result. */
    readonly res: string
    /** The projection of the pair's `raw` component — what `@old f` denotes. */
    readonly raw: string
    /**
     * The companion operation a zygomorphism reads (`elaboration.md` §4.3).
     *
     * `undefined` for a plain paramorphism. When present, `@aux d` renders as
     * this operation applied to the raw component, which is why a zygomorphism
     * needs no third component: the companion's result IS `d` applied to the
     * subterm, computed by the companion's own fold when the term runs.
     */
    readonly companion?: string
}

/**
 * The paramorphism encoding `fold` needs, `undefined` for an ordinary fold, or a
 * diagnostic when the declared scheme has no encoding.
 *
 * **A scheme is refused only where its read is used.** A `<para>` fold that never
 * writes `@old`, a `<histo>` fold that never writes `@prev`, and an `<aux: #d>`
 * fold that never writes `@aux d` are all ordinary folds: the key buys an option,
 * and acting on an unused option would change σ for nothing. Where the read *is*
 * used there must be an encoding, and `<histo>` has none — `elaboration.md` §4.2
 * does not state a history stream's base case.
 *
 * **A zygomorphism reuses the paramorphism's pair.** `@aux d` denotes `d` applied
 * to the raw subterm (`elaboration.md` §4.3), and the raw subterm is exactly
 * what the pair's `raw` component already holds — so the companion needs no
 * third slot and the fold needs no second encoding. The primary fold walks the
 * carrier once; the companion's result comes from applying it to the raw
 * component, so the companion traverses on its own — the position
 * `elaboration.md` §4.5's un-fused `merge` rules are in, not a fused single pass.
 *
 * **A `<para>` fold must declare `out:`.** The pair's `res` slot is typed at the
 * fold's result, and an omitted `out:` is *inferred from the emitted term* — so
 * the pair would have to exist before the inference that types its own slot ran.
 * Requiring the declaration breaks the cycle at the point an author can resolve
 * it, and the corpus's own examples all declare it.
 *
 * `taken` is the set of type names the program already publishes. The pair is
 * minted into that namespace, so a program declaring the name must be told
 * rather than have its declaration replaced (registration is final, and it
 * throws).
 */
function paramorphismShape(
    fold: FoldDecl,
    carrier: DataType,
    declared: Type | undefined,
    taken: ReadonlySet<string>,
): Paramorphism | string | undefined {
    const schemes = declaredSchemes(fold.spec)
    if (schemes.size === 0) return undefined
    const used = (read: SchemeRead) => usesScheme(fold, read)
    if (schemes.has("prev") && used("prev")) {
        return `\`fold ${fold.name}\` declares \`<histo>\` and reads \`@prev\`, which has no ` +
            `encoding: \`@prev f\` needs a history stream and \`elaboration.md\` §4.2 does not ` +
            `state the stream's base case — declare \`<para>\` or drop the read`
    }
    const companion = declaredCompanion(fold.spec)
    if (companion === undefined && used("aux")) {
        return `\`fold ${fold.name}\` reads \`@aux\`, which names a companion operation — ` +
            `declare it as \`<aux: #name>\` so the read has something to denote`
    }
    if (!used("old") && !used("aux")) {
        // The read this key buys is never written, so there is nothing to encode
        // and the fold is an ordinary one. Resolution already accepts the key.
        return undefined
    }
    if (declared === undefined) {
        const read = used("aux") ? "@aux" : "@old"
        const key = used("aux") ? "<aux: …>" : "<para>"
        return `\`fold ${fold.name}\` declares \`${key}\` and reads \`${read}\`, so its ` +
            `result component is the pair's \`res\` slot — and that slot cannot be typed until ` +
            `the result is known. Declare \`out:\``
    }
    // One pair per fold, named after the fold so two paramorphisms in one
    // program cannot share it: a pair's `res` slot is typed at THIS fold's
    // result, so a shared pair would be right for one and wrong for the other.
    // The author's namespace is what that name lands in, so it is checked before
    // the type is built.
    const pair = `Para_${fold.name}_${carrier.name}`
    if (taken.has(pair)) {
        return `\`fold ${fold.name}\` needs the type \`${pair}\` to encode its scheme, ` +
            `and the program already declares that name — rename the declaration or the fold`
    }
    const type = DataType.define(pair).addVariant(
        new Variant("MkPara", [
            new Field("res", declared),
            new Field("raw", carrier),
        ]),
    ).build()
    const project = (field: string) => `(\\q:${pair}. fold [${pair}] q { MkPara(r s) -> ${field} })`
    // `@aux d` folds "the arm's recursive subterm", and an arm with two has no
    // single one to offer: the operand names the companion, so nothing in the
    // read can say which field it is taken of (`elaboration.md` §4.3). Rejecting
    // it here is what lets the read stay operand-less; picking a slot instead
    // would give a wrong answer that no diagnostic could see.
    const ambiguous = fold.arms.find((arm) => {
        if (!containsRead(arm.body, "aux")) return false
        const recursive = carrier.findVariant(arm.head.variant ?? "")
            ?.fields.filter((field) => field.type instanceof FamilyType) ?? []
        return recursive.length > 1
    })
    if (ambiguous !== undefined) {
        return `\`fold ${fold.name}\` reads \`@aux\` in its \`${ambiguous.head.variant}\` arm, ` +
            `which has more than one recursive field — \`@aux d\` names the companion, not a ` +
            `field, so there is no one subterm for it to fold`
    }
    return { type, res: project("r"), raw: project("s"), companion }
}

/**
 * The render context's paramorphism view: the `raw` projection, and which arm
 * binders hold a pair.
 *
 * A recursive binder holds the pair, so `@old f` projects its `raw` component;
 * any other binder already holds its field's value, so `@old f` is that binder.
 * One helper because the emission and the per-arm checks must agree — a body
 * rendered one way and typed another is the disagreement that lets a wrong arm
 * reach the whole-definition verdict.
 */
function pairReading(
    pair: Paramorphism,
    arms: readonly CaseArm[],
    ctx: RenderCtx,
): NonNullable<RenderCtx["paramorphism"]> {
    const held = new Map<string, boolean>()
    for (const arm of arms) {
        const variant = declaringVariant(arm, ctx)
        const binders = armBinderNames(arm, variant)
        for (let i = 0; i < binders.length; i++) {
            held.set(binders[i]!, variant.fields[i]?.type instanceof FamilyType)
        }
    }
    return { raw: pair.raw, held, companion: pair.companion }
}

/** The pair fold an arm set becomes, with `@old f` read as the raw component. */
function pairFold(
    pair: Paramorphism,
    arms: readonly CaseArm[],
    ctx: RenderCtx,
    carrier: DataType,
): string {
    const read = { ...ctx, paramorphism: pairReading(pair, arms, ctx) }
    const handlers = arms.map((arm) => {
        const variant = declaringVariant(arm, ctx)
        const binders = armBinderNames(arm, variant)
        // A zygomorphism's `@aux d` folds the arm's recursive subterm, and the
        // arm is the only thing that knows which binder that is. The read's
        // operand names the companion, so this list is the whole answer.
        const recursiveBinders = variant.fields
            .map((field, i) => field.type instanceof FamilyType ? binders[i]! : undefined)
            .filter((name) => name !== undefined)
        const body = renderExpr(arm.body, {
            ...read,
            paramorphism: { ...read.paramorphism!, recursiveBinders },
        })
        // Each arm returns the pair: the author's body is the `res` component,
        // and the `raw` component is the subterm this arm's variant rebuilt from
        // its children's raw components (`elaboration.md` §4.1's pair, kept in
        // step with `lc.md` §5.2's bottom-up rule — a recursive binder holds the
        // pair, so its raw half is projected out rather than the binder itself).
        const raw = variant.fields.map((field, i) =>
            field.type instanceof FamilyType ? `(${pair.raw} ${binders[i]})` : binders[i]!
        )
        const rawNode = `${OP_NAME_SIGIL}${carrier.name} ${arm.head.variant}(${raw.join(", ")})`
        return `${arm.head.variant}(${binders.join(" ")}) -> ` +
            `${OP_NAME_SIGIL}${pair.type.name} MkPara(${body}, ${rawNode})`
    })
    return `fold [${carrier.name}] e { ${handlers.join(", ")} }`
}

/**
 * Whether a scheme read (`old f`, `prev f`, `aux d`) occurs in a body.
 *
 * The pair is minted only when the read is used: a `<para>` fold that never
 * writes `@old` is an ordinary fold whose author asked for the option, and
 * changing its σ would change the meaning of its arms for nothing.
 */
function usesScheme(fold: FoldDecl, read: SchemeRead): boolean {
    return fold.arms.some((arm) => containsRead(arm.body, read))
}

/** Whether `expr` mentions the read `old f` / `prev f` / `aux d`. */
function containsRead(expr: Expr, read: SchemeRead): boolean {
    switch (expr.kind) {
        case "ref":
            return expr.name.space === "machine" && expr.name.text.startsWith(`${read} `)
        case "binop":
            return containsRead(expr.lhs, read) || containsRead(expr.rhs, read)
        case "call":
            return containsRead(expr.receiver, read) ||
                expr.parts.some((p) => containsRead(p.value, read))
        case "construction":
            return expr.fields.some((f) => containsRead(f.value, read))
        case "paren":
            return containsRead(expr.inner, read)
        default:
            return false
    }
}

// ── Result ───────────────────────────────────────────────────────────────────

/** A `fold` declaration elaborated to an operation definition. */
export interface ElaboratedOperation {
    readonly name: string
    /** The operation's parameter types, in order (the fold's `in:` value). */
    readonly paramTypes: readonly Type[]
    /** The operation's result type (the spec's `out:`). */
    readonly resultType: Type
    /** The defining LC term, as concrete syntax. */
    readonly definition: string
    /** The surface declaration this operation came from. */
    readonly source: FoldDecl | MapDecl | MergeDecl | ScanDecl | UnfoldDecl
    /**
     * Why this operation cannot be installed, when the failure is decided during
     * elaboration rather than by `Ω`'s own check.
     *
     * Two ways an arm or a result can be wrong are only visible with the arm
     * bodies in hand: an inferred `out:` whose join is `Any` because the arms
     * disagree, and a declared `out:` that some arm does not produce. Both are
     * reported here so the diagnostic names the case; the signature/definition
     * check sees only the fixpoint's `Any` and can say no more than "returns
     * Any", which names neither the arm nor the type that disagreed.
     */
    readonly error?: string
}

/**
 * Why one declaration failed to elaborate.
 *
 * The *reasons* are the stable part; the message text is provisional, the same
 * convention `ResolutionError` follows — the vocabulary is pinned by the
 * diagnostics work, not by this pass.
 */
export interface ElaborationError {
    /**
     * Why this declaration did not produce an installable operation.
     *
     * `not-well-formed` — the emitted definition does not type as the declared
     * signature, `paramTypes → resultType`. Every way the two can disagree is
     * this one reason, because they are one condition: the signature comes from
     * the spec (`in:` value, `out:` result) and the definition from the arms, and
     * `Ω` requires them to agree component-wise (`lc.md` §2.5, well-formedness).
     *
     * `unevaluated-contract` — the declaration carries a contract clause, and no
     * clause elaborates yet: `demands:`/`ensures:`/`invariant:`/`rescue:` are
     * specified in `elaboration.md` §5 and implemented nowhere, so a clause is a
     * claim the emitted term does not make. It is reported rather than dropped
     * because a `demands:` clause reads as a check, and accepting one that
     * nothing runs makes the language's own precondition syntax a comment.
     *
     * Fold inheritance's two failures — an inherited fold whose signature
     * disagrees with its parent's, and a combined arm set that misses a variant —
     * are `not-well-formed` too. They are decided before any term is emitted, so
     * nothing is installed, but the *reason* stays this one because the message
     * already carries the distinction and widening the vocabulary is
     * `overview.md`'s diagnostics work, not this pass's.
     *
     * `invalid-law` — the operation's spec record claims a law the law machinery
     * rejects: an argument of the wrong shape, or a claim whose arity contradicts
     * the operation it is stated over (`elaboration.md` §6.1 step 1). Unlike the
     * two above, the operation still installs — a rejected *claim* says nothing
     * about the definition, and withholding the operation would make every later
     * body calling it fail as undeclared.
     *
     * A construction the emitter could not name a carrier for is `not-well-formed`
     * in a fold or map body and in a law's term argument alike. The reason is one
     * because the defect is one — the emitted text names no carrier, so a term
     * that means it does not type — and the message names the declarers and the
     * qualifier that settles it (`surface-grammar.md` §2.8). A law's term argument
     * is the one such case where the operation still installs: the ambiguity is in
     * the claim, not in the definition, so the operation keeps its own verdict and
     * no claim enters `E`.
     */
    readonly reason:
        | "not-well-formed"
        | "unevaluated-contract"
        | "invalid-law"
        | "missing-operation"
        | "kind-mismatch"
        | "arity-mismatch"
        | "signature-mismatch"
    /** The operation whose elaboration failed. */
    readonly operation: string
    readonly message: string
}

/** The outcome of elaborating a program. */
export interface ElaborationResult {
    /** The declared types, in source order. */
    readonly types: readonly DataType[]
    /** The declared operations, in source order. */
    readonly operations: readonly ElaboratedOperation[]
    /** A registry populated with `types` — ready for `LCTypeCheck`/`LCEval`. */
    readonly registry: TypeRegistry
    /**
     * `Ω`, populated with the operations that passed — in declaration order.
     *
     * A failed operation is absent rather than fatal: the failure is
     * per-operation, so the rest of the program stays usable, mirroring
     * `ResolutionResult`'s `ok` + `errors` shape. `errors` says which ones and
     * why.
     */
    readonly opRegistry: OpRegistry
    /**
     * `E`, populated with the law claims that were accepted — in declaration
     * order.
     *
     * A claim the law machinery rejects is absent rather than fatal, the same
     * per-operation shape `opRegistry` follows: `errors` says which and why, and
     * the operation the claim was attached to stays in `Ω`. Every entry is
     * `asserted` — validated structurally, but not yet screened against samples,
     * which is the law-checking pass's work (`elaboration.md` §6.1 steps 2–3).
     */
    readonly laws: LawRegistry
    /**
     * The declared protocols, in source order.
     *
     * A protocol is a constraint, not a value or a type, so it is reported
     * alongside `types` rather than inside them. Whether each conforming type
     * actually satisfies one is `errors`, not this list.
     */
    readonly protocols: readonly ProtocolDecl[]
    /** The per-declaration failures, in source order. */
    readonly errors: readonly ElaborationError[]
    /** Whether every declaration elaborated to a well-formed operation. */
    readonly ok: boolean
}

/**
 * Check that a conforming type provides every operation a protocol requires.
 *
 * The order of the four cases is the rule, not an implementation detail: a
 * declared operation wins, then an inherited one (comb inheritance makes the
 * parent's operation the child's), and only then does a default install. That is
 * what makes a default a fallback: an author who declares the operation is never
 * overridden by the protocol, and an ancestor's implementation is never replaced
 * by one.
 *
 * Conformance is transitive (`elaboration.md` §3.3), so the parent protocol's
 * requirements are checked first. A requirement is satisfied by the operation
 * being installed *on this carrier*, which `lookupBy` answers by walking the
 * carrier chain — so an inherited operation counts and a same-named operation on
 * an unrelated carrier does not.
 *
 * **A default is not installed here.** Elaborating a default body means emitting a
 * fold over the conforming type, and `demands`/`ensures` around it are the
 * contracts stage (`elaboration.md` §5, which nothing implements). So a default
 * that would be installed is reported as `missing-operation` with that reason
 * stated, rather than being silently counted as satisfying the protocol: a
 * conformance claim that nothing discharges is worse than a reported gap, because
 * a body may then send to an operation that does not exist.
 */
function checkConformance(
    protocolName: string,
    decl: DataDecl,
    types: readonly DataType[],
    registry: TypeRegistry,
    opRegistry: OpRegistry,
    laws: LawRegistry,
    protocols: readonly ProtocolDecl[],
    asserted: ReadonlyMap<string, readonly LawClaim[]>,
    published: ReadonlyMap<string, Type>,
    errors: ElaborationError[],
): void {
    const protocol = protocols.find((p) => p.name === protocolName)
    if (protocol === undefined) return // resolution reported unknown-protocol

    const carrier = types.find((t) => t.name === decl.name)
    if (carrier === undefined) return

    for (const member of requiredMembers(protocol, protocols)) {
        // A default's contract clauses are parsed and nothing runs them, so a
        // member carrying one is reported exactly as a fold is: a `demands:` reads
        // as a check, and accepting one that nothing evaluates makes the
        // precondition syntax a comment (`elaboration.md` §5). Reported whether or
        // not the requirement is otherwise satisfied, because the claim is the
        // member's own.
        if (member.contractClauses.length > 0) {
            errors.push({
                reason: "unevaluated-contract",
                operation: member.name,
                message:
                    `"${protocolName}"'s member "${member.name}" carries a contract clause, and no ` +
                    `clause elaborates yet — contract elaboration is a later stage`,
            })
        }

        const installed = opRegistry.lookupBy(carrier, member.name)
        // An inherited operation satisfies the requirement without being the
        // child's own entry: `lookupBy` walks the carrier chain, so a parent's
        // operation is found for the child and an unrelated carrier's is not.
        if (installed !== undefined) {
            // A signature fixes the operation's kind as well as its shape: a
            // protocol that requires a `fold` is not satisfied by a `map` of the
            // same name, because the two are different obligations — a map
            // rebuilds the carrier and a fold collapses it. `Ω`'s entry carries no
            // kind, so the answer comes from the surface declaration that
            // produced it.
            const declaredKind = operationKind(decl, member.name)
            if (declaredKind !== undefined && declaredKind !== member.operation) {
                errors.push({
                    reason: "kind-mismatch",
                    operation: member.name,
                    message:
                        `"${decl.name}" satisfies "${protocolName}" but declares "${member.name}" as a ` +
                        `${declaredKind}, and the protocol requires a ${member.operation}`,
                })
                continue
            }
            // A signature fixes the **arity** as well as the kind:
            // `elaboration.md` §3.3 says a member requires "a fold `equals : Self → Bool`",
            // so a getter (`<out: …>` with no `in:`) is a different operation from a
            // binary fold and does not discharge it. The member's own record says
            // which it is, and the conformer's says which it provides.
            const ownArities = declaresInOf(decl, member.name)
            if (ownArities !== undefined && ownArities !== declaresIn(member)) {
                errors.push({
                    reason: "arity-mismatch",
                    operation: member.name,
                    message:
                        `"${decl.name}" satisfies "${protocolName}" but its "${member.name}" is ` +
                        `${ownArities ? "binary" : "a getter"}, and the protocol requires ` +
                        `${declaresIn(member) ? "a binary fold" : "a getter"}`,
                })
                continue
            }
            // The **declared types** are the rest of the signature. A member saying
            // `out: Int` requires a conformer whose `out:` is a subtype of it; a
            // conformer answering `out: Bool` has not provided the operation the
            // protocol names, whatever its name and arity. An operation this
            // declaration does not itself declare is its ancestor's, and so is any
            // disagreement in its signature.
            //
            // An inherited operation still satisfies the member, so the member's law
            // keys are installed for it below: `elaboration.md` §3.3 unions a
            // member's axioms with the operation's own record, and the operation's
            // record is the ancestor's — "an inherited one always wins too". Skipping
            // the law step here would drop the axiom of every conformer that inherits
            // the operation, which is the ordinary comb-inheritance case.
            if (ownArities !== undefined) {
                for (const key of ["in", "out"] as const) {
                    const required = memberType(member, key, carrier, registry)
                    const provided = providedType(decl, member.name, key, carrier, registry)
                    if (
                        required === undefined || provided === undefined ||
                        isSubtype(provided, required)
                    ) continue
                    errors.push({
                        reason: "signature-mismatch",
                        operation: member.name,
                        message:
                            `"${decl.name}" satisfies "${protocolName}" but its "${member.name}" declares ` +
                            `\`${key}: ${provided}\`, and the protocol requires \`${key}: ${required}\``,
                    })
                    break
                }
            }
            installMemberLaws(
                protocol,
                member.name,
                protocols,
                carrier,
                laws,
                opRegistry,
                registry,
                asserted.get(member.name) ?? [],
                published,
                errors,
            )
            continue
        }

        errors.push({
            reason: "missing-operation",
            operation: member.name,
            message:
                `"${decl.name}" satisfies "${protocolName}" but provides no "${member.name}" — ` +
                (member.body === undefined
                    ? `the protocol requires a ${member.operation} of that name and declares no default`
                    : `the protocol declares a default, and no default installs yet (contract ` +
                        `elaboration is a later stage), so declare the ${member.operation} on ` +
                        `"${decl.name}"`),
        })
    }
}

/**
 * The type a protocol member's `in:`/`out:` entry names, resolved against the
 * conforming type (`Self`) and the registry.
 *
 * A member's `Self` is the conforming type by definition (`elaboration.md` §3.3), so
 * it is the carrier — the same interpretation `T-Variant` gives it, one layer up.
 */
function memberType(
    member: ProtocolMember,
    key: "in" | "out",
    carrier: DataType,
    registry: TypeRegistry,
): Type | undefined {
    return resolveMemberType(member.spec, key, carrier, registry)
}

/** Whether the operation this declaration provides under `name` declares `key`. */
function providedType(
    decl: DataDecl,
    name: string,
    key: "in" | "out",
    carrier: DataType,
    registry: TypeRegistry,
): Type | undefined {
    for (const item of decl.items) {
        if ((item.kind === "foldDecl" || item.kind === "mapDecl") && item.name === name) {
            return item.spec === undefined
                ? undefined
                : resolveMemberType(item.spec, key, carrier, registry)
        }
    }
    return undefined
}

/**
 * Resolve one spec record's `in:`/`out:` entry to a core type.
 *
 * `Self` is the carrier, `Family` is the carrier's recursive position (the carrier
 * itself, a `data` type being its own μ-binder), `Any`/`Nothing` are the lattice
 * bounds, and any other name is a declared type looked up in the registry. An
 * unresolvable name is `undefined` rather than an error: resolution already
 * reported `unknown-type`, and one mistake should not produce two diagnostics.
 */
function resolveMemberType(
    spec: SpecRecord,
    key: "in" | "out",
    carrier: DataType,
    registry: TypeRegistry,
): Type | undefined {
    const entry = spec.entries.find((e) => e.key === key)
    if (entry === undefined || entry.kind !== "type") return undefined
    const name = entry.type.name
    if (name === "Self" || name === "Family") return carrier
    if (name === "Any") return Any
    if (name === "Nothing") return Nothing
    return registry.lookup(name)
}

/**
 * Whether a protocol member declares an `in:` parameter.
 *
 * A member's record is the signature: `<in: …>` makes it binary, and its absence
 * makes it a getter. `elaboration.md` §3.3's "a fold `equals : Self → Bool`" is the
 * binary reading, so the two are different obligations.
 */
function declaresIn(member: ProtocolMember): boolean {
    return member.spec.entries.some((entry) => entry.key === "in")
}

/**
 * Whether the operation this declaration provides under `name` is binary, or
 * `undefined` when this declaration does not provide one of its own.
 *
 * The `undefined` is load-bearing: an inherited operation's arity is its
 * ancestor's signature, so a disagreement there is the ancestor's conformance
 * problem. Returning `false` for "not mine" would report every inherited getter as
 * an arity mismatch.
 */
function declaresInOf(decl: DataDecl, name: string): boolean | undefined {
    for (const item of decl.items) {
        if ((item.kind === "foldDecl" || item.kind === "mapDecl") && item.name === name) {
            return item.spec?.entries.some((entry) => entry.key === "in") ?? false
        }
    }
    return undefined
}

/**
 * The kind of operation a `data` body declares under `name`, or `undefined` when
 * the declaration is not this type's own.
 *
 * Only this body's own items are consulted: an inherited operation's kind is its
 * ancestor's declaration, and a kind disagreement there is the ancestor's
 * conformance problem rather than this declaration's.
 */
function operationKind(decl: DataDecl, name: string): ProtocolMember["operation"] | undefined {
    for (const item of decl.items) {
        if (item.kind === "foldDecl" && item.name === name) return "fold"
        if (item.kind === "mapDecl" && item.name === name) return "map"
    }
    return undefined
}

/**
 * Every member a protocol requires, its own first and then its ancestors'.
 *
 * A child re-declaring a member replaces the parent's — one name, one obligation
 * — which mirrors the variant rule and keeps a diamond from demanding the same
 * operation twice.
 */
function requiredMembers(
    protocol: ProtocolDecl,
    protocols: readonly ProtocolDecl[],
): readonly ProtocolMember[] {
    const ordered: ProtocolMember[] = []
    const seen = new Set<string>()
    const visited = new Set<string>()
    const visit = (decl: ProtocolDecl | undefined): void => {
        if (decl === undefined || visited.has(decl.name)) return
        visited.add(decl.name)
        for (const member of decl.members) {
            if (seen.has(member.name)) continue
            seen.add(member.name)
            ordered.push(member)
        }
        // A parent set is walked in declaration order, and a diamond reaches one
        // ancestor twice — `visited` keeps the second arrival from contributing a
        // second time. Order matters only for which declaration's record is kept,
        // which is why the child is always visited first.
        for (const parent of decl.parents) {
            visit(protocols.find((p) => p.name === parent))
        }
    }
    visit(protocol)
    return ordered
}

/**
 * Every law claim a protocol imposes on one of its members, its own first and
 * then its ancestors'.
 *
 * A **restated claim is one obligation**, not two: `elaboration.md` §3.3 says "a
 * member re-declared in the child keeps the parent's laws and unions the child's",
 * and `elaboration.md` §6.2 says the same for a re-declared operation. The union is by `lawIdentity`, so an ancestor repeating `associative` adds nothing
 * while an ancestor adding `commutative` contributes it — which is what makes a
 * child able to *add* a law but never remove one. That direction is the Liskov
 * constraint the two sections state, one layer up from a conforming type's own
 * record.
 *
 * Terms are rendered against the **conforming** type's carrier, because a
 * member's `Self` is the conformer by definition (`elaboration.md` §3.3), and its
 * scope is the conformer's, not the protocol's.
 */
function inheritedLawClaims(
    protocol: ProtocolDecl,
    memberName: string,
    protocols: readonly ProtocolDecl[],
    carrier: DataType,
    published: ReadonlyMap<string, Type>,
): readonly LawClaimOutcome[] {
    const contributed = new Set<string>()
    const claims: LawClaimOutcome[] = []
    const visited = new Set<string>()
    // Breadth-first over the parent set: every parent contributes before any
    // grandparent, so a diamond's two paths meet at one ancestor whose claims are
    // already counted.
    const queue: ProtocolDecl[] = [protocol]
    while (queue.length > 0) {
        const current = queue.shift() as ProtocolDecl
        if (visited.has(current.name)) continue
        visited.add(current.name)
        const member = current.members.find((m) => m.name === memberName)
        if (member !== undefined) {
            for (const outcome of lawClaimsOf(member.spec, memberName, carrier, published)) {
                // A claim the ancestor could not state is reported once, on the
                // ancestor that wrote it, and neither blocks nor duplicates a
                // claim a descendant states successfully.
                if ("failure" in outcome) {
                    if (!claims.some((c) => "failure" in c && c.failure === outcome.failure)) {
                        claims.push(outcome)
                    }
                    continue
                }
                const identity = lawIdentity(outcome.claim)
                if (contributed.has(identity)) continue
                contributed.add(identity)
                claims.push(outcome)
            }
        }
        for (const parent of current.parents) {
            const decl = protocols.find((p) => p.name === parent)
            if (decl !== undefined) queue.push(decl)
        }
    }
    return claims
}

/**
 * Elaborate a resolved program.
 *
 * Every `data` declaration in the program is built in **one group**
 * (`DataType.buildAll`), so a field may name any other declared type regardless
 * of declaration order — the group resolves the references simultaneously. That
 * is the same knot the `DataTypeBuilder` API exposes for hand-built fixtures, and
 * it is what makes a program's declarations order-independent, matching the
 * resolver's whole-program view.
 *
 * Elaboration **has a verdict**: each emitted operation is checked against its
 * declared signature before it is installed in `Ω`, and a declaration that does
 * not hold up is reported in `errors` instead of being emitted as text the core
 * would reject downstream. The check is the core's own
 * (`LCTypeCheck.opWellFormedness`), not a second implementation of it — the
 * point is that `Ω`'s entry and the pipeline's verdict are the same judgement.
 */
export function elaborateProgram(program: SurfaceProgram): ElaborationResult {
    const dataDecls = program.declarations.filter((d): d is DataDecl => d.kind === "data")

    // Two-phase, because a declaration's fields may name any other declaration:
    // every builder handle exists first (each with its own lineage), then the
    // variants reference those handles, then the group publishes and resolves
    // every reference simultaneously. This is the same knot `DataType.buildAll`
    // exposes to hand-built fixtures — the reason a program's declarations are
    // order-independent here, matching the resolver's whole-program view.
    const handles = new Map<string, ReturnType<typeof DataType.define>>()
    for (const decl of dataDecls) handles.set(decl.name, DataType.define(decl.name))

    const builders = dataDecls.map((decl) => buildDeclaration(decl, handles))
    const types = builders.length === 0 ? [] : DataType.buildAll(...builders)

    const registry = new TypeRegistry()
    for (const type of types) registry.register(type)

    const opRegistry = new OpRegistry()
    const laws = new LawRegistry()
    const operations: ElaboratedOperation[] = []
    const errors: ElaborationError[] = []
    // The published instances, for anything rendered outside a declaration's own
    // arms — a law's term argument names the carrier its construction belongs to,
    // and that answer comes from this map rather than from a name-keyed guess.
    const published = publishedHandles(types)

    // Operations are declared in source order, so `Ω`'s stratification order is
    // the program's. A fold whose definition references an earlier fold checks
    // against it; a self-reference or forward reference is still rejected by
    // `declare`'s acyclicity check, and surfaces here as `not-well-formed`.
    const declsByName = new Map(dataDecls.map((d) => [d.name, d] as const))
    // Every law claim an operation's own record stated, keyed by operation name,
    // recorded whether or not it installed. Conformance runs later and needs them:
    // a protocol member's claims state axioms about the *same* operation, and the
    // two records union (`elaboration.md` §3.3). Holding the *attempted* set rather
    // than the installed one is what keeps one mistake to one message — a claim
    // `validateLaw` already rejected is not retried, and re-reported, by a member
    // restating it.
    //
    // The key is the operation's name and not its carrier because that is the whole
    // of what the law machinery can address: `validateLaw` resolves a target with
    // `OpRegistry.unique`, which is name-keyed, so an operation two carriers declare
    // is not a law target at all (`overview.md` §12.125). Keying this map the same way
    // keeps the bookkeeping answerable to the machinery that acts on it.
    const claimedLaws = new Map<string, readonly LawClaim[]>()
    for (const decl of dataDecls) {
        for (
            const operation of elaborateFolds(
                decl,
                types,
                registry,
                declsByName,
            )
        ) {
            installElaborated(
                operation,
                registry,
                opRegistry,
                laws,
                published,
                operations,
                claimedLaws,
                errors,
            )
        }
    }

    // A merge composes other operations and a scan applies one, so both read
    // definitions out of `Ω` — including a stage declared below the composition.
    // They run as a second pass, after every operation a composition can name is
    // installed, and a composition added here may in turn be a stage of a later
    // one because `Ω` is asked rather than the source.
    for (const decl of dataDecls) {
        for (
            const operation of elaborateCompositions(
                decl,
                types,
                registry,
                opRegistry,
            )
        ) {
            installElaborated(
                operation,
                registry,
                opRegistry,
                laws,
                published,
                operations,
                claimedLaws,
                errors,
            )
        }
    }

    const protocols = program.declarations.filter((d): d is ProtocolDecl => d.kind === "protocol")

    // Conformance is checked after every operation is installed, because a
    // conforming type may satisfy a requirement with an operation it inherits or
    // declares anywhere in its own body, and a protocol default only installs
    // where the type provides nothing. The order is declared → inherited →
    // default → missing, which is what makes a default a *fallback* rather than
    // an override (`elaboration.md` §3.7).
    for (const decl of dataDecls) {
        for (const protocol of decl.items) {
            if (protocol.kind !== "satisfies") continue
            checkConformance(
                protocol.protocol,
                decl,
                types,
                registry,
                opRegistry,
                laws,
                protocols,
                claimedLaws,
                published,
                errors,
            )
        }
    }

    return {
        types,
        operations,
        registry,
        opRegistry,
        laws,
        protocols,
        errors,
        ok: errors.length === 0,
    }
}

/**
 * Install the law claims a protocol's member states about the conforming type's
 * operation, unioned with what the declaration itself already claimed.
 *
 * This is `elaboration.md` §3.3/§6.2's union rule. Without it a member's law keys
 * are parsed and validated and then dropped, so a protocol can declare an axiom
 * and install none (`overview.md` §12.122). It runs after the signature checks
 * because a claim's arity is judged against the operation's signature, and before
 * anything reads `E`.
 *
 * **The union is in both directions.** A protocol can add an axiom a conformer did
 * not state, and a conformer can carry its own — `E` holds both, and neither
 * overrides. That is the Liskov constraint: re-declaring an operation may add a
 * property, never remove one. A restated claim is identified by `lawIdentity`, so
 * an ancestor repeating what the declaration already said installs nothing twice.
 *
 * `ownClaims` is every claim the declaration's record **stated**, installed or
 * reported. Judging a claim twice is what would report one mistake twice, so a
 * member's claim matching one of them is taken as already settled — including the
 * case where the machinery rejected it.
 *
 * A member's `Self` is the conforming type, so its terms render against `carrier`
 * and its `in:`/`out:` were already checked by the signature loop above.
 */
function installMemberLaws(
    protocol: ProtocolDecl,
    memberName: string,
    protocols: readonly ProtocolDecl[],
    carrier: DataType,
    laws: LawRegistry,
    opRegistry: OpRegistry,
    registry: TypeRegistry,
    ownClaims: readonly LawClaim[],
    published: ReadonlyMap<string, Type>,
    errors: ElaborationError[],
): void {
    const seen = new Set(ownClaims.map(lawIdentity))
    for (const outcome of inheritedLawClaims(protocol, memberName, protocols, carrier, published)) {
        if ("failure" in outcome) {
            errors.push({
                reason: "not-well-formed",
                operation: memberName,
                message: outcome.failure,
            })
            continue
        }
        const identity = lawIdentity(outcome.claim)
        if (seen.has(identity)) continue
        seen.add(identity)
        const reason = installLaw(outcome.claim, opRegistry, laws, registry)
        if (reason !== undefined) {
            errors.push({ reason: "invalid-law", operation: memberName, message: reason })
        }
    }
}

/**
 * The contract clauses a declaration carries, in source order.
 *
 * A fold and a map are both operations, so both take the same contract set and
 * both report it here (`elaboration.md` §5). Reading the clauses off `source`
 * keeps the reason an operation failed in one place, so neither form adds a
 * second copy of the verdict.
 */
function contractClausesOf(
    source: FoldDecl | MapDecl | MergeDecl | ScanDecl | UnfoldDecl,
): readonly ContractClause[] {
    // A merge and a scan declare no body and no clauses: their semantics come
    // from other operations, so neither declares a site a clause could guard.
    return "contractClauses" in source ? source.contractClauses : []
}

/**
 * Why a clause-bearing declaration does not install, naming each clause.
 *
 * The message names the deferred work rather than the syntax, because the
 * declaration is well-formed — the language simply has no term for the claim it
 * makes. A silent drop would leave `demands:` reading as a check that guards
 * nothing (`elaboration.md` §5 specifies the firing order and none of it runs).
 */
function unevaluatedContractMessage(
    operation: string,
    clauses: readonly ContractClause[],
): string {
    const kinds = clauses.map((clause) => `\`${clause.kind}:\``).join(", ")
    return `\`${operation}\` declares ${kinds}, and no contract clause elaborates yet — ` +
        `a clause's body is resolved but never emitted into the definition, so the ` +
        `claim it states guards nothing; contract elaboration is a later stage`
}

/**
 * Install one elaborated operation and record everything that follows from it:
 * its `Ω` entry, its clause verdict, and its law claims.
 *
 * Every operation — a fold, a map, a merge, a scan — goes through here, because
 * the consequences of installing one do not depend on which form declared it.
 * That is also what keeps the ordering rules in one place: claims go to `E` only
 * after the operation is in `Ω`, because `validateLaw` reads the signature it
 * just registered.
 */
function installElaborated(
    operation: ElaboratedOperation,
    registry: TypeRegistry,
    opRegistry: OpRegistry,
    laws: LawRegistry,
    published: ReadonlyMap<string, Type>,
    operations: ElaboratedOperation[],
    claimedLaws: Map<string, readonly LawClaim[]>,
    errors: ElaborationError[],
): void {
    const verdict = operation.error ?? installOperation(operation, registry, opRegistry)
    if (verdict !== undefined) {
        errors.push({
            reason: "not-well-formed",
            operation: operation.name,
            message: verdict,
        })
        return
    }
    // The operation is sound, so it stays in `operations` — its signature and
    // definition are what an author needs to see. A contract clause is the one
    // thing the emitted term does not carry: no clause elaborates yet
    // (`elaboration.md` §5), so it is reported rather than dropped. Reporting it
    // here and still installing it keeps one diagnostic per clause-bearing
    // declaration; withholding it from `Ω` would make every later body that calls
    // it fail as undeclared, blaming the wrong declaration for the absence.
    operations.push(operation)
    const clauses = contractClausesOf(operation.source)
    if (clauses.length > 0) {
        errors.push({
            reason: "unevaluated-contract",
            operation: operation.name,
            message: unevaluatedContractMessage(operation.name, clauses),
        })
    }
    for (
        const outcome of lawClaimsOf(
            "spec" in operation.source ? operation.source.spec : undefined,
            operation.name,
            carrierOf(operation),
            published,
        )
    ) {
        // The attempt is recorded before it is judged, so the conformance pass
        // knows the claim was already stated here — installed or reported.
        // Without this a member restating a claim the machinery rejected would
        // submit it a second time and report it again.
        if ("claim" in outcome) {
            claimedLaws.set(operation.name, [
                ...(claimedLaws.get(operation.name) ?? []),
                outcome.claim,
            ])
        }
        // A term the emitter could not name a carrier for is a claim stated
        // about a value whose identity is undeclared — reported, not installed,
        // and with the operation's own verdict unchanged. The reason is the one
        // the fold and map paths use for the same defect: the emitted text names
        // no carrier, so a term that means it does not type.
        if ("failure" in outcome) {
            errors.push({
                reason: "not-well-formed",
                operation: operation.name,
                message: outcome.failure,
            })
            continue
        }
        const reason = installLaw(outcome.claim, opRegistry, laws, registry)
        if (reason !== undefined) {
            errors.push({
                reason: "invalid-law",
                operation: operation.name,
                message: reason,
            })
        }
    }
}

/**
 * Check one operation against its declared signature and install it in `Ω`.
 *
 * Returns `undefined` on success, or the reason it failed. Installation happens
 * here rather than in a later pass so that every `operations` entry is
 * simultaneously an `Ω` entry — the invariant the result type promises.
 *
 * `declare` also enforces acyclicity (a definition may only reference earlier
 * operations) and name shape. Both are reported as failures of this operation
 * rather than thrown: `Ω` is a stratified environment, so an operation whose
 * definition names itself (every recursive fold) or a later operation cannot be
 * installed. That is a declaration the environment refuses, not a crash.
 */
function installOperation(
    operation: ElaboratedOperation,
    registry: TypeRegistry,
    opRegistry: OpRegistry,
): string | undefined {
    const sig = new OpSig(
        operation.name,
        [...operation.paramTypes],
        operation.resultType,
        operation.definition,
    )
    // The checker is built per call so it sees the `Ω` accumulated so far —
    // a definition may reference an earlier operation, and `Ω` is the context
    // that check needs.
    const checker = new LCTypeCheck().setRegistry(registry).setOpRegistry(opRegistry)
    try {
        opRegistry.declare(sig, checker.opWellFormedness)
        return undefined
    } catch (error) {
        // `OpDeclarationError` separates the operation name from the failed
        // check's reason; the name is already the error's `operation` field, so
        // the message carries only the reason — otherwise every diagnostic reads
        // "operation "x": …" after the caller has already been told which one.
        if (error instanceof OpDeclarationError) return error.reason
        return error instanceof Error ? error.message : String(error)
    }
}

/**
 * The law claims a declaration's spec record makes, in source order.
 *
 * A law is a **claim key** rather than a list inside one
 * (`design-decisions.md` §"A law is a spec key, not a nested list"), so the
 * claims are read straight off the record and their argument shape follows from
 * the kind: a flag law carries nothing, a term-taking law carries an expression,
 * and an operation-taking law carries a reference. That is the same partition
 * `laws.ts` publishes (`ARGUMENT_KINDS`, `OPERATION_ARGUMENT_KINDS`), so this
 * pass does not invent a second one.
 */
function lawClaimsOf(
    record: SpecRecord | undefined,
    target: string,
    carrier: DataType,
    published: ReadonlyMap<string, Type>,
): readonly LawClaimOutcome[] {
    const claims: LawClaimOutcome[] = []
    const kinds = new Set<string>()
    for (const entry of record?.entries ?? []) {
        if (!isLawKind(entry.key)) continue
        // A repeated kind is resolution's `duplicate-law`, so this pass takes the
        // first and moves on: one mistake keeps one message, and installing the
        // second claim would state an axiom the author was already told about.
        if (kinds.has(entry.key)) continue
        kinds.add(entry.key)
        claims.push(claimOfEntry(entry, target, carrier, published))
    }
    return claims
}

/**
 * One law key of a spec record as a claim the law machinery can validate.
 *
 * The record is read by name (`design-decisions.md` §"A law is a spec key, not a
 * nested list"), so a key's value shape follows from the kind rather than from a
 * delimiter the author chose: a flag carries nothing, a term carries an
 * expression, and an operation-carrying kind carries a reference.
 */
function claimOfEntry(
    entry: SpecEntry,
    target: string,
    carrier: DataType,
    published: ReadonlyMap<string, Type>,
): LawClaimOutcome {
    // `lawClaimsOf` filters to law keys before calling, so the key is a `LawKind`;
    // the `SpecEntry` union types it as `string` because a spec record also
    // carries the shape keys and the two scheme flags.
    const kind = entry.key as LawKind
    if (entry.kind === "ref") {
        return { claim: { kind, target, argument: entry.name } }
    }
    if (entry.kind !== "expr") {
        return { claim: { kind, target } }
    }
    const unresolvedConstructions = new Set<string>()
    const ctx: RenderCtx = {
        declName: carrier.name,
        published,
        carrier,
        inBinding: "",
        unresolvedConstructions,
    }
    const argument = renderExpr(entry.value, ctx)
    // A term's construction names the type it belongs to like every other
    // emitted construction (`surface-grammar.md` §2.8). A term the emitter cannot
    // name a carrier for is a law stating an axiom about a value whose identity
    // follows declaration order — so it is reported rather than installed, the
    // same call the fold and map paths make for their own bodies. An install
    // would store text that means something the author did not write.
    const failure = firstUnresolved(ctx)
    if (failure !== undefined) return { failure }
    return { claim: { kind, target, argument } }
}

/** The type whose body declared this operation — `Ω`'s owner, by another name. */
function carrierOf(operation: ElaboratedOperation): DataType {
    const first = operation.paramTypes[0]
    if (first instanceof DataType) return first
    throw new Error(
        `elaborate: "${operation.name}" has no data carrier — an operation's first ` +
            `parameter is the type that declares it (lc.md §2.5)`,
    )
}

/** A law claim as the law machinery receives it, before provenance. */
type LawClaim = {
    readonly kind: LawKind
    readonly target: string
    readonly argument?: string
}

/**
 * A law claim, or why the claim could not be stated.
 *
 * A term argument whose construction the emitter could not name a carrier for is
 * a `failure` rather than a claim, so the caller reports it and nothing enters
 * `E`. Storing the term anyway would install an axiom about a value whose
 * identity the core resolves by declaration order — the defect
 * `overview.md` §12.78 names.
 */
type LawClaimOutcome =
    | { readonly claim: LawClaim }
    | { readonly failure: string }

/**
 * Identify a claim by what states it, so the ancestry union can count one axiom
 * once.
 *
 * Two records can restate the same claim — a member and its ancestor, or two
 * parents of one protocol — and `elaboration.md` §3.3 says such a restatement
 * *unions*, not duplicates. The argument is part of the identity because
 * `identity: Zero` and `identity: One` are two different axioms, while
 * `distributive: #add` and `distributive: #multiply` relate the target to two
 * different operations. `LawRegistry.validateLaw` has no duplicate rule of its
 * own, so this string is the only thing keeping a union from installing the same
 * axiom twice.
 */
function lawIdentity(claim: LawClaim): string {
    return `${claim.kind}\u0000${claim.argument ?? ""}`
}

/**
 * Validate one claim against `Ω` and install it in `E` as `asserted`.
 *
 * `asserted` is the honest tier: the claim has been **validated structurally**
 * (closed vocabulary, argument shape, arity against the operation's signature,
 * and — for a term argument — that the term types into the operand carrier) but
 * not yet screened against samples, which is the law-checking pass's work
 * (`elaboration.md` §6.1 steps 2–3). Installing it now is what makes a claim
 * *reachable*; a claim that was never installed could not be screened later
 * without re-reading the source.
 *
 * The type checker is the core's own, the same judgement `Ω` uses — a term
 * argument naming no declared variant is caught here as `does not type-check`
 * rather than installed as text nothing can evaluate.
 *
 * Returns `undefined` on success, or the reason `validateLaw` gave.
 */
function installLaw(
    claim: LawClaim,
    opRegistry: OpRegistry,
    laws: LawRegistry,
    registry: TypeRegistry,
): string | undefined {
    try {
        // The checker is the core's own, so a term argument is judged by the same
        // implementation that types the operation it belongs to. It is built per
        // call to see the `Ω` accumulated so far, which is the context a term
        // naming an operation needs.
        laws.declareLaw(claim, opRegistry, "asserted", {
            checkSource: (source) =>
                [
                    ...new LCTypeCheck().setRegistry(registry).setOpRegistry(opRegistry)
                        .parseWith(source, new TypeEnv()),
                ][0],
        })
        return undefined
    } catch (error) {
        if (error instanceof LawDeclarationError) return error.reason
        return error instanceof Error ? error.message : String(error)
    }
}

// ── Declarations ─────────────────────────────────────────────────────────────

/**
 * One `data` declaration → a builder, with its lineage taken from `handles`.
 *
 * The builder is derived from the declaration's existing handle rather than
 * created fresh, so it shares that handle's lineage and the build group can
 * knot a *reference* to this type (a field of another declaration) into this
 * declaration's published instance.
 */
function buildDeclaration(
    decl: DataDecl,
    handles: ReadonlyMap<string, ReturnType<typeof DataType.define>>,
): ReturnType<typeof DataType.define> {
    let builder = handles.get(decl.name) ?? DataType.define(decl.name)
    // A declared parent is another declaration's lineage, not a published
    // instance: the surface has no declaration-ordering rule, so the parent may
    // be written after this child. `buildAll` orders construction so the parent
    // is published first — the parent's pattern cache must be primed before this
    // instance's constructor reads it. A name with no handle is a resolution
    // error (`unknown-type`) and never reaches elaboration.
    if (decl.parent !== undefined) {
        const parent = handles.get(decl.parent)
        if (parent !== undefined) builder = builder.withParent(parent)
    }
    for (const item of decl.items) {
        if (item.kind !== "variantDecl") continue
        const fields = item.fields.map((f) =>
            new Field(f.name, elaborateType(f.type, decl.name, handles))
        )
        builder = builder.addVariant(new Variant(item.name, fields))
    }
    return builder
}

/**
 * A surface type name → a core `Type` slot. `Family` and `Self` must not collapse:
 *
 * - `Family` is the μ-bound α, written in field position. It stays the symbolic
 *   `FamilyType`, resolved per carrier at point of use, so a recursive field is
 *   open by construction.
 * - `Self` is the *declaring* type, which is what makes `Num add <in: Self, out:
 *   Self>` return its operand's type. It resolves to the owner's handle — the
 *   builder during construction, the published instance after.
 *
 * A declared name yields its handle, not a copy: the slot type admits a builder so
 * the build group can knot forward and mutual references, and a name-only
 * placeholder would make every cross-type field a distinct object. The map's value
 * type is a parameter, so a builder map yields `TypeSlot` and a published map
 * yields `Type` — no cast between them.
 */
function elaborateType<T extends TypeSlot>(
    type: AtomType,
    owner: string,
    handles: ReadonlyMap<string, T>,
): T | FamilyType | AnyType | NothingType {
    switch (type.name) {
        case "Family":
            return Family
        case "Self":
            return handleFor(owner, handles)
        case "Any":
            return Any
        case "Nothing":
            return Nothing
        default:
            // Every other name in type position is a *declaration*.
            return handleFor(type.name, handles)
    }
}

/**
 * A declared type's handle.
 *
 * Resolution has already rejected an undeclared name, so every name reaching
 * here is declared. A name with no handle means the caller built the handle map
 * from the wrong declaration set — a caller bug, rejected loudly rather than
 * silently substituting another type.
 */
function handleFor<T>(name: string, handles: ReadonlyMap<string, T>): T {
    const handle = handles.get(name)
    if (handle === undefined) {
        throw new TypeError(
            `elaborate: no handle for the declared type "${name}" — a name reaching ` +
                `elaboration must be in the build group`,
        )
    }
    return handle
}

// ── Folds ────────────────────────────────────────────────────────────────────

/**
 * Every `fold` and `map` in a declaration, elaborated to an operation definition.
 *
 * Each is elaborated and then handed to the install step, which decides whether
 * it holds up. Whether the definition agrees with the signature is the install
 * step's question, so nothing is filtered here.
 */
function elaborateFolds(
    decl: DataDecl,
    types: readonly DataType[],
    registry: TypeRegistry,
    decls: ReadonlyMap<string, DataDecl>,
): ElaboratedOperation[] {
    const self = types.find((t) => t.name === decl.name)
    if (self === undefined) return []
    const published = publishedHandles(types)
    return decl.items.flatMap((item) => {
        if (item.kind === "foldDecl") {
            return [elaborateFold(item, decl, self, published, registry, decls)]
        }
        if (item.kind === "mapDecl") {
            const operation = elaborateMap(item, decl, self, published)
            // A map this pass cannot spell is reported rather than dropped: the
            // declaration parses and resolves, so silence is the one outcome
            // that leaves an author with a `map` that does nothing and no
            // diagnostic saying so.
            return operation === undefined ? [] : [operation]
        }
        if (item.kind === "unfoldDecl") {
            return [elaborateUnfold(item, decl, self, published)]
        }
        return []
    })
}

/**
 * A data unfold **builds** a value from a seed, and its emitted form is the core's
 * `unfold [T] s {Cᵢ → gᵢ}` under `lc.md` §5.4's `T-Unfold, data`.
 *
 * That rule exists in the calculus and **not yet in `src/core/`**: `unfoldProd`
 * gates on `CodataType` at four places, so a μ-carrier annotation is rejected
 * before any generator is read. Emitting the term anyway would produce text the
 * core refuses as one whole-definition `not-well-formed`, which names neither the
 * construct nor the missing rule. So the operation is reported and withheld — the
 * same shape `scan` uses, and the honest verdict while the rule is unwritten
 * (`overview.md` §12.132).
 */
function elaborateUnfold(
    unfold: UnfoldDecl,
    decl: DataDecl,
    self: DataType,
    published: ReadonlyMap<string, Type>,
): ElaboratedOperation {
    const seed = unfold.spec?.entries.find((e) => e.key === "in")
    // **A seedless unfold takes no parameter and binds no seed.** `elaboration.md`
    // §3.1 is explicit: "an unfold whose generator takes no argument —
    // `Identity = unfold_T { Nil → Nil }`". The shape is a constant constructor,
    // so its one arm carries no bindings and nothing keys a second one.
    const seedless = seed === undefined
    const seedTypeName = seed?.kind === "type" ? seed.type.name : "Any"
    const seedType = published.get(seedTypeName) ?? Any
    // One parameter: the seed. The declaring type is the RESULT, not an argument
    // — that is the whole difference from a fold, which is sent to a value that
    // already exists.
    const paramTypes: Type[] = seedless ? [] : [seedType]
    const ctx: RenderCtx = {
        declName: decl.name,
        published,
        carrier: self,
        inBinding: "",
        unresolvedConstructions: new Set(),
    }
    // The seed is the term's first expression; the arm heads key on the SEED's
    // variants, so their bindings are named against the seed variant, not the
    // carrier's.
    const seedName = freeBinderName(new Set(), ["seed"])
    const seedVariants = seedType instanceof DataType && !seedless ? seedType.allVariants() : []
    const arms: string[] = []
    for (const arm of unfold.arms) {
        const named = arm.head.variant
        // **With no seed there is nothing to key an arm on**, so the single arm's
        // head names no variant and binds nothing — its body is the whole
        // generator. Resolution already fixed the set at one arm
        // (`invalid-composition` beyond that).
        if (seedless) {
            const body = renderExpr(arm.payload, {
                ...ctx,
            })
            arms.push(body)
            continue
        }
        const seedVariant = seedVariants.find((v) => v.name === named)
        if (seedVariant === undefined) continue
        // One binder per seed field, in declaration order — the core's handler
        // argument list is positional, so the head's order is the declaration's.
        const binders = seedVariant.fields.map((field, position) => {
            const written = arm.head.bindings[position]
            const text = written?.name.text
            return text === undefined || text === "_"
                ? freeBinderName(new Set(), [field.name])
                : text
        })
        const body = renderExpr(arm.payload, {
            ...ctx,
            // `@in` is the WHOLE seed, and the seed is the emitted lambda's
            // parameter — so it reads as that parameter. Not `in_`: that is the
            // name a fold's `in:` argument is renamed to, and this rule has no
            // such argument.
            inBinding: seedName,
        })
        // The core's arm separator is an **arrow**, the same one a fold's handler
        // uses (`lc.md` §2.2's `unfoldProd`: `cᵢ(x⃗) → bᵢ`). A colon here is the
        // surface's spelling for a binding marker, not the core's for a body, and
        // emitting it produced text the core grammar rejects.
        arms.push(`${named}(${binders.join(" ")})→ ${body}`)
    }
    return {
        name: unfold.name,
        paramTypes,
        resultType: self,
        definition: seedless
            ? `unfold [${self.name}] { ${arms.join(", ")} }`
            : `\\${seedName}:${seedTypeName}. ` +
                `unfold [${self.name}] ${seedName} { ${arms.join(", ")} }`,
        source: unfold,
    }
}

/**
 * Elaborate the operations that are *about* other operations — a `merge`
 * composes them and a `scan` applies one at every subterm.
 *
 * Both read other operations' **definitions** out of `Ω`, so they cannot be
 * elaborated alongside the operations they name: a merge's stages may be
 * declared below it, and the surface has no declaration-ordering rule. Elaboration
 * runs after every definition-taking operation is installed, which is also why
 * a stage may itself be a merge — `Ω` is asked, not the source.
 */
function elaborateCompositions(
    decl: DataDecl,
    types: readonly DataType[],
    registry: TypeRegistry,
    opRegistry: OpRegistry,
): ElaboratedOperation[] {
    const self = types.find((t) => t.name === decl.name)
    if (self === undefined) return []
    return decl.items.flatMap((item) => {
        if (item.kind === "mergeDecl") {
            const operation = elaborateMerge(
                item,
                decl,
                self,
                registry,
                opRegistry,
            )
            return operation === undefined ? [] : [operation]
        }
        if (item.kind === "scanDecl") {
            const operation = elaborateScan(
                item,
                decl,
                self,
                registry,
                opRegistry,
            )
            return operation === undefined ? [] : [operation]
        }
        return []
    })
}

/**
 * A merge is the **composition** of its stages, in order: the first consumes the
 * receiver and each later stage consumes its predecessor's result.
 *
 * That is why the definition is a chain of applications of the stages' own
 * definitions rather than a fused term. Composition is what the declaration
 * says, and `lc.md`'s own rules already check it: each application has to type at
 * the previous stage's result, so a pipeline whose stages disagree is rejected by
 * `T-Op` rather than by a rule invented here.
 *
 * What composition does **not** do is eliminate the intermediate structures —
 * every stage traverses. Deforestation is the optimisation `elaboration.md` §4.5
 * describes, and it stays there as the target (`overview.md` §12.134). A reader
 * who plans around "one pass" is planning around something this emitter does not
 * do.
 *
 * The stages are read from `Ω`, so they must be declared **before** the merge —
 * which is the ordering the surface already requires of any operation that
 * references another (`lc.md` §2.5).
 */
function elaborateMerge(
    merge: MergeDecl,
    _decl: DataDecl,
    self: DataType,
    _registry: TypeRegistry,
    opRegistry: OpRegistry,
): ElaboratedOperation | undefined {
    const stages = merge.stages.map((stage) => opRegistry.unique(stage))
    const first = stages[0]
    const receiver = first?.paramTypes[0]
    // A stage that is missing, or that does not take the receiver this merge is
    // declared in, is not a merge this pass can spell. Resolution reports a
    // missing stage; a stage over a foreign carrier has no composition at all,
    // because the first application could not consume the receiver.
    if (first === undefined || receiver === undefined) return undefined
    if (!first.paramTypes[0]?.equals(self)) return undefined

    const parameter = "e"
    let body = parameter
    for (const stage of stages) {
        if (stage === undefined) return undefined
        body = renderApplication(stage.definition, body)
    }

    // The composition's result is the last stage's, and its arity is the first
    // stage's seed plus the receiver — a stage-0 unfold's seed is the merge's
    // `in:`, which is why such a merge is constructed rather than sent.
    const last = stages[stages.length - 1]!
    const seed = first.paramTypes[1]
    const paramTypes: Type[] = [self]
    if (seed !== undefined) paramTypes.push(seed)
    const lambda = seed === undefined
        ? `\\${parameter}:${self.name}.`
        : `\\${parameter}:${self.name}. \\in_:${String(seed)}.`

    return {
        name: merge.name,
        paramTypes,
        resultType: last.resultType,
        definition: `${lambda} ${body}`,
        source: merge,
    }
}

/**
 * Apply an operation definition to an argument, as core text.
 *
 * `Ω` holds a definition as a term, so composing two operations is one
 * application — no substitution and no special form. The core spells application
 * as **juxtaposition** (`lc.md` §2.2: `t u`).
 *
 * One application therefore needs exactly one argument: the parser groups a
 * whitespace-separated chain **left** (`appProd` folds with a `reduce`), so
 * `(f) (g) e` is `((f g) e)` — the second stage applied to the first
 * *definition*. Parenthesising each argument is what keeps every application
 * two-sided, and that is the whole reason this helper exists rather than an
 * interpolated concatenation at the call site.
 */
function renderApplication(definition: string, argument: string): string {
    return `(${definition}) (${argument})`
}

/**
 * A scan is **not** a new traversal — it is the fold's answer at every subterm,
 * root-first, which is the Scan Lemma's content (`elaboration.md` §4.6).
 *
 * The traversal is one pass and bottom-up: each node's result and its children's
 * sequences are combined once, so the cost is linear in the structure rather
 * than re-folding every subtree.
 *
 * **What is undecided is the result's carrier.** The prototype returns a host
 * array (`lapis-js`'s `createScanOperation` → `installGetter`), and Lapis has no
 * array: `elaboration.md` §2.6 records that there is no array or list literal and
 * the array *type* was retired (`overview.md` §12.71). A `List` carrier minted at
 * elaboration is the candidate, and it is not yet demonstrable — the minted
 * container does not type inside a fold arm, so the emitter cannot spell the
 * traversal's result. Reporting that is the honest verdict: the declaration
 * parses and resolves, and the one thing missing is a type the calculus has.
 */
function elaborateScan(
    scan: ScanDecl,
    _decl: DataDecl,
    self: DataType,
    _registry: TypeRegistry,
    opRegistry: OpRegistry,
): ElaboratedOperation | undefined {
    const target = opRegistry.unique(scan.target)
    if (target === undefined || target.paramTypes.length !== 1) return undefined
    if (!target.paramTypes[0]?.equals(self)) return undefined

    // The traversal is decided; only the carrier is not. The definition is
    // withheld rather than emitted, so nothing silently does the wrong thing.
    return {
        name: scan.name,
        paramTypes: [self],
        resultType: self,
        definition: `\\e:${self.name}. e`,
        source: scan,
        error: `\`scan ${scan.name}\` resolves, and its result has no carrier the ` +
            `calculus can state: a scan yields the fold's answer at every subterm, ` +
            `which is a sequence, and there is no array type (and no array ` +
            `literal) — \`elaboration.md\` §2.6. Naming the carrier (a declared \`List\`, ` +
            `say) is the decision that unblocks it`,
    }
}

/**
 * The published types, indexed by name as `elaborateType`'s handle map.
 *
 * A *published* instance stands in for its own handle: the map's value type is
 * `Type`, so `elaborateType` yields a real `Type` — the registry's instance
 * rather than a fresh, structurally-equal stand-in, and no cast is needed to
 * state a signature.
 */
function publishedHandles(types: readonly DataType[]): ReadonlyMap<string, Type> {
    const handles = new Map<string, Type>()
    for (const type of types) handles.set(type.name, type)
    return handles
}

/**
 * The diagnostic for a fold whose combined arms miss a variant.
 *
 * The case this exists for is an ancestor that *adds a variant* without
 * declaring the fold: the fold's nearest declaration above it is a grandparent,
 * whose arms cannot mention a variant it never had, so nothing supplies that
 * handler. Saying which variant and which declaration is what turns the core's
 * whole-definition `not-well-formed` into an actionable message.
 */
function uncoveredVariantsMessage(
    fold: FoldDecl,
    carrier: string,
    uncovered: readonly string[],
): string {
    const list = uncovered.map((name) => `"${name}"`).join(", ")
    return `\`fold ${fold.name}\` on "${carrier}" has no arm for ${list} — a fold is a ` +
        `dispatch table over every variant its type has (lc.md §5.2), and an arm can ` +
        `arrive only by being written here or inherited from an ancestor that declares ` +
        `this fold; a variant introduced by an ancestor in between has neither`
}

/**
 * The arms a fold inherits from its ancestors' same-named folds.
 *
 * `surface-syntax.md` §4.1: "An operation declared on the parent works on the
 * child: the inherited variants dispatch to the parent's handlers. The child
 * re-declares the operation with arms only for its new variants … The child may
 * also override an inherited arm outright." This computes which of the parent's
 * arms survive the child's declarations.
 *
 * **The nearest declaration wins per variant.** Walking from the immediate
 * ancestor outward, the first fold with this name that declares a variant's arm
 * supplies it; a nearer declaration shadows a farther one, and the child's own
 * arms shadow both. That is override semantics with no `super`: one variant, one
 * handler.
 *
 * **The parent fold must agree on the signature.** Its arms were typed against
 * the parent's `in:`/`out:`; splicing them under a child that changed either
 * would emit handlers the child's signature rejects, and the whole-definition
 * `not-well-formed` the core returns names neither the arm nor the mismatch. The
 * declared `out:` is compared by emitted name, and the `in:` presence is
 * compared as a boolean — both are what the arm bodies' typing actually depends
 * on. An omitted `out:` on either side is not compared: it is inferred per fold,
 * and the child's inference reads its own combined arm set.
 */
function resolveInheritedArms(
    fold: FoldDecl,
    decl: DataDecl,
    decls: ReadonlyMap<string, DataDecl>,
): { readonly kind: "ok"; readonly arms: readonly CaseArm[] } | {
    readonly kind: "mismatch"
    readonly message: string
} {
    const own = new Set(fold.arms.map((arm) => arm.head.variant))
    const inherited: CaseArm[] = []
    const seen = new Set<string>([decl.name])
    let ancestor = decl.parent
    while (ancestor !== undefined && !seen.has(ancestor)) {
        seen.add(ancestor)
        const ancestorDecl = decls.get(ancestor)
        if (ancestorDecl === undefined) break
        const parentFold = ancestorDecl.items.find(
            (item): item is FoldDecl => item.kind === "foldDecl" && item.name === fold.name,
        )
        if (parentFold !== undefined) {
            const mismatch = inheritedSignatureMismatch(fold, parentFold, decl.name, ancestor)
            if (mismatch !== undefined) return { kind: "mismatch", message: mismatch }
            for (const arm of parentFold.arms) {
                const variant = arm.head.variant
                // A `_` arm is the wildcard, which resolution already rejects;
                // an arm for a variant this fold or a nearer ancestor already
                // covers is shadowed rather than appended (one handler per
                // variant — `E-Fold` selects exactly one, `lc.md` §3.1).
                if (variant === undefined || own.has(variant)) continue
                own.add(variant)
                inherited.push(arm)
            }
        }
        ancestor = ancestorDecl.parent
    }
    return { kind: "ok", arms: inherited }
}

/**
 * Why a child fold cannot inherit a parent fold's arms, or `undefined` when it
 * can. Both declarations' names and the ancestor are used only to point the
 * diagnostic at the two folds.
 */
function inheritedSignatureMismatch(
    fold: FoldDecl,
    parentFold: FoldDecl,
    childName: string,
    ancestorName: string,
): string | undefined {
    const childIn = foldDeclaresIn(fold)
    const parentIn = foldDeclaresIn(parentFold)
    if (childIn !== parentIn) {
        return `\`fold ${fold.name}\` on "${childName}" inherits the arms of the same-named fold on ` +
            `"${ancestorName}", but the two disagree about \`in:\` — an inherited arm is typed ` +
            `against its parent's signature, so both must declare the parameter or neither may`
    }
    const childOut = declaredSpecTypeName(fold)
    const parentOut = declaredSpecTypeName(parentFold)
    if (childOut !== undefined && parentOut !== undefined && childOut !== parentOut) {
        return `\`fold ${fold.name}\` on "${childName}" inherits the arms of the same-named fold on ` +
            `"${ancestorName}", but declares \`out: ${childOut}\` where the parent declares ` +
            `\`out: ${parentOut}\` — an inherited arm produces the parent's result type, so a ` +
            `child that changes \`out:\` must declare every arm itself`
    }
    return undefined
}

/** Whether a fold declares an `in:` parameter — the same test `elaborateFold` uses. */
function foldDeclaresIn(fold: FoldDecl): boolean {
    return fold.spec?.entries.some((e) => e.key === "in" && e.kind === "type") ?? false
}

/** The `out:` type name a fold declares, or `undefined` when it is inferred. */
function declaredSpecTypeName(fold: FoldDecl): string | undefined {
    const entry = fold.spec?.entries.find((e) => e.key === "out" && e.kind === "type")
    return entry?.kind === "type" ? entry.type.name : undefined
}

/**
 * `fold size <in: S, out: T>` → an operation over the declaring type.
 *
 * The definition is a curried lambda chain whose body is the core fold. The
 * **carrier** is always the first parameter — the arms destructure the declaring
 * type's variants, so the fold's receiver is fixed by where it is declared. An
 * `in:` adds exactly one more (`surface-syntax.md` §2.3: an operation takes the
 * receiver and at most one `in:` value), which is what makes `add` an operation
 * of two arguments while `size` has one.
 *
 * Arms become the core's comma-separated handler list, keyed by variant name
 * with positional bindings. The parameter's name comes from the arms: a head
 * binds the variant's fields, and the binding beyond that is the author's name
 * for the extra lambda (`surface-grammar.md` §4.1). That is why `Zero other ->
 * other` works with no core change — `other` is a lambda the emitter introduces,
 * never a handler binding, so `E-Fold`'s walk over `variant.fields` (`lc.md`
 * §3.1) never has to reach it.
 */
function elaborateFold(
    fold: FoldDecl,
    decl: DataDecl,
    self: DataType,
    published: ReadonlyMap<string, Type>,
    registry: TypeRegistry,
    decls: ReadonlyMap<string, DataDecl>,
): ElaboratedOperation {
    const hasParameter = fold.spec?.entries.some((e) => e.key === "in" && e.kind === "type") ??
        false
    // The carrier is the first parameter and always present; `in:` is a second
    // argument, never a replacement for it (`elaboration.md` §3.1).
    const paramTypes: Type[] = [self]
    if (hasParameter) paramTypes.push(specType(fold, "in", self, decl.name, published))
    // A `Family` parameter is a scoping error, not a typing one: a signature has
    // no μ binder above it, so the name denotes a variable nothing binds. The
    // check lives in `lambdaChain`, which both a fold and a map build their
    // definition through, so neither can walk the lossy path below.
    const inType = paramTypes[1]
    if (inType instanceof FamilyType) {
        // `resultType` keeps the declared `out:` so the verdict describes the
        // declaration the author wrote, not a substituted `Any`.
        return {
            name: fold.name,
            paramTypes,
            definition: "",
            resultType: declaredSpecType(fold, "out", decl.name, published) ?? Any,
            source: fold,
            error: familyParameterMessage("fold", fold.name),
        }
    }

    const ctx: RenderCtx = {
        declName: decl.name,
        published,
        carrier: self,
        inBinding: emittedInBinding(fold, self),
        unresolvedConstructions: new Set(),
    }
    // Fold inheritance (elaboration.md §7.1, §9.1 option (b)): a child that
    // re-declares an ancestor's fold supplies arms for the variants it declares
    // and inherits handlers for the rest. The inherited handlers are emitted
    // HERE, against this declaration, because the core's dispatch is static and
    // keyed by variant name (lc.md §3.1) — the handler list must therefore be
    // total over the combined variant set, exactly as if the author had written
    // every arm. Rendering them with this arm's `ctx` is what rebinds `Family`
    // and `Self` from the ancestor's carrier to this one.
    const dispatch = resolveInheritedArms(fold, decl, decls)
    if (dispatch.kind === "mismatch") {
        return {
            name: fold.name,
            paramTypes,
            definition: "",
            resultType: declaredSpecType(fold, "out", decl.name, published) ?? Any,
            source: fold,
            error: dispatch.message,
        }
    }
    // A wildcard arm covers every variant the named arms do not
    // (`surface-syntax.md` §4.1). It is expanded HERE rather than rejected,
    // because the expansion needs the fold's variant set and the core has no
    // open-wildcard handler: one body becomes one handler per uncovered variant.
    // Inherited arms count as *named* for this purpose — a wildcard is a
    // fallback, so a handler the parent already supplies is not shadowed.
    const wildcard = fold.arms.find((arm) => arm.head.variant === undefined)
    const named = [...fold.arms.filter((a) => a.head.variant !== undefined), ...dispatch.arms]
    const namedVariants = named.map((arm) => arm.head.variant)
    const expanded: CaseArm[] = wildcard === undefined ? [] : self.allVariants()
        .map((variant) => variant.name)
        .filter((name) => !namedVariants.includes(name))
        .map((name) => ({ head: { variant: name, bindings: [] }, body: wildcard.body }))
    const arms = [...named, ...expanded]
    const handlers = arms.map((arm) => renderArm(arm, ctx))
    // Read the covered set off the ARM HEADS, not the rendered text: a variant
    // name is not a prefix of a handler string in any reliable sense.
    const covered = arms.map((arm) => arm.head.variant)
    // Exhaustiveness over the combined variant set, reported here rather than
    // left to the core. `T-Fold` requires a handler per variant (`lc.md` §5.2),
    // and an inherited arm can only come from an ancestor that declared this
    // fold — so a variant introduced by an ancestor between two folds has no
    // handler anywhere, and the core's verdict names neither the variant nor the
    // declaration that omitted it. A wildcard arm can only leave this empty.
    const uncovered = self.allVariants()
        .map((variant) => variant.name)
        .filter((name) => !covered.includes(name))
    if (uncovered.length > 0) {
        return {
            name: fold.name,
            paramTypes,
            definition: "",
            resultType: declaredSpecType(fold, "out", decl.name, published) ?? Any,
            source: fold,
            error: uncoveredVariantsMessage(fold, decl.name, uncovered),
        }
    }
    const parameters = hasParameter ? [ctx.inBinding] : []
    const declared = declaredSpecType(fold, "out", decl.name, published)
    const plainDefinition = lambdaChain(decl.name, parameters, paramTypes.slice(1)) +
        `fold [${decl.name}] e { ${handlers.join(", ")} }`
    // A paramorphism's σ is a PAIR of this fold's result and the raw subterm
    // (`elaboration.md` §4.1), so its definition is the pair fold projected to
    // the first component. Every other fold emits unchanged.
    const scheme = paramorphismShape(
        fold,
        self,
        declared,
        new Set(published.keys()),
    )
    if (typeof scheme === "string") {
        return {
            name: fold.name,
            paramTypes,
            definition: "",
            resultType: declared ?? Any,
            source: fold,
            error: scheme,
        }
    }
    // The pair must be registered before anything type-checks the definition or
    // an arm: both resolve the pair type through the registry, and the
    // projections name it. `elaborateProgram` copies the program's own types
    // first, so this adds to the registry without joining the published list.
    if (scheme !== undefined) registry.register(scheme.type)
    const definition = scheme === undefined
        ? plainDefinition
        : lambdaChain(decl.name, parameters, paramTypes.slice(1)) +
            `${scheme.res} ((${pairFold(scheme, arms, ctx, self)}))`
    const shape = { name: fold.name, paramTypes, definition, source: fold }
    // A construction the emitter could not name a carrier for is reported before
    // anything else: the emitted term already means whatever the core's index
    // answers, so no other check's verdict about it would be about this program.
    const unresolved = firstUnresolved(ctx)
    if (unresolved !== undefined) return { ...shape, resultType: Any, error: unresolved }
    // What typing one arm needs: its variant's fields at their declared types
    // (a recursive field bound to σ), the fold's extra parameters, and the
    // registry the body's own names resolve against. σ seeds at the carrier for
    // the omitted-`out:` inference, which reads agreement rather than a
    // declaration.
    //
    // A paramorphism's σ is the PAIR, so the render context the per-arm checks
    // use must be the one that rewrites `@old` — otherwise `@old f` has no core
    // spelling, the arm cannot be typed, and the check silently declines
    // (`armBodyType` returning `undefined`) instead of naming the arm that
    // disagreed.
    const readCtx = scheme === undefined
        ? ctx
        : { ...ctx, paramorphism: pairReading(scheme, arms, ctx) }
    const context: FoldContext = {
        registry,
        carrier: self,
        substitution: self,
        parameterTypes: paramTypes.slice(1),
        render: readCtx,
        pair: scheme?.type,
    }

    // An undeclared `out:` is the LUB of the arm bodies' types — which is what
    // `T-Fold`'s σ fixpoint already computes, so it is read off the emitted term
    // rather than re-derived here. `Any` is never a fallback: an inference that
    // lands on `Any` from disagreement is reported instead, because an entry
    // typed `Any` describes none of its arms — `Any` is the top, so it is
    // substitutable into no narrower position.
    if (declared === undefined) {
        const inferred = inferResultType(fold, paramTypes, definition, context)
        return inferred.kind === "ambiguous"
            ? { ...shape, resultType: Any, error: ambiguousOutMessage(fold) }
            : { ...shape, resultType: inferred.type }
    }

    // A declared `out:` means every arm must produce it. The verdict also
    // compares the definition against the signature, but it sees the fixpoint's
    // `Any` — the join of two unrelated arm types — and can only say "returns
    // Any", naming no arm and no type. This check runs first so the diagnostic
    // points at the case that disagreed.
    const armError = firstArmNotProducing(fold, declared, context)
    if (armError !== undefined) return { ...shape, resultType: declared, error: armError }
    // `Family` is the μ-bound reference *inside a field*, so it names no type a
    // caller can produce or consume. Every arm returning the raw recursive field
    // satisfies the premise above — σ substitutes for that field, and σ is
    // `Family` — so the shape installs with a signature (`Box → Family`) whose
    // result slot no value inhabits and no call site can satisfy.
    return {
        ...shape,
        resultType: declared,
        error: declared instanceof FamilyType ? familyResultMessage(fold.name) : undefined,
    }
}

// ── Maps ────────────────────────────────────────────────────────────────────

/**
 * The field a transform is applied to, with its **declared** type.
 *
 * A field may be declared by several variants at different types (`Line x: Nat`
 * beside `Label x: Text`), so a transform has no single type unless they agree.
 * The first declaring variant answers, and a disagreement is reported rather
 * than resolved by position: a `map` has no variant in hand to say which one the
 * author meant.
 */
function fieldTypeOf(
    carrier: DataType,
    fieldName: string,
): { readonly type: Type } | { readonly conflict: readonly string[] } {
    const declared: Type[] = []
    for (const variant of carrier.variants) {
        for (const field of variant.fields) {
            if (field.name !== fieldName) continue
            if (!declared.some((t) => t.equals(field.type))) declared.push(field.type)
        }
    }
    if (declared.length === 0) return { conflict: [] }
    if (declared.length > 1) return { conflict: declared.map((t) => t.toString()) }
    return { type: declared[0]! }
}

/** A `map`'s result carrier: its `out:`, or the declaring type when omitted. */
function mapResultType(
    map: MapDecl,
    carrier: DataType,
    ownerName: string,
    published: ReadonlyMap<string, Type>,
): Type {
    return declaredSpecType(map, "out", ownerName, published) ?? carrier
}

/**
 * A `map` transform's body variable — the core spelling of the field's current
 * value.
 *
 * The transform binds the author's chosen name (`contents x -> …`), but the core
 * handler names its bindings by the variant's **fields** (`lc.md` §3.1's
 * `E-Fold` walk), so `x` is not in scope there. Rewriting the body's references
 * to the field's own name is what lets one transform serve every variant
 * declaring that field: each variant's handler binds it under the same name.
 */
function renderTransformBody(
    body: Expr,
    parameter: string,
    fieldName: string,
    fieldType: Type | undefined,
    ctx: RenderCtx,
): string {
    // A transform produces a value of the field's **declared** type, so a
    // construction in its body belongs to that type — not to the declaring type
    // (whose body it is written in) and not to the result type (which the rebuild
    // produces). `head h -> Succ pred: h` over `Cons head: Nat` builds a `Nat`.
    //
    // A field whose declared type is not a data type (`Any`) gives no answer, so
    // the body falls back to the type it is written in rather than to the map's
    // result: attributing it to the result would claim a value the transform does
    // not produce.
    const owner = fieldType instanceof DataType ? fieldType : ctx.carrier
    return renderExpr(body, {
        ...ctx,
        alias: { name: parameter, as: fieldName },
        constructionCarrier: owner,
    })
}

/**
 * A `map` → an operation whose definition is a fold that rebuilds each variant
 * with its transformed fields.
 *
 * `map inc <out: List>` over `List = μ α. Nil | Cons(head: Nat, rest: α)` emits
 *
 * ```
 * \e:List. fold [List] e { Nil() -> #List Nil(), Cons(head rest) -> #List Cons(#Nat Succ(head), rest) }
 * ```
 *
 * Every field the map does not name is passed through unchanged, and a `Family`
 * field is passed as its binding — it already holds the folded subterm, so the
 * descent is the fold's induction rather than anything this emitter writes.
 *
 * The result carrier is the `out:`, which may differ from the declaring type:
 * that is a **self-map** when it is the carrier itself and a map to another type
 * (`toString`) otherwise. A map copies structure, so the result must be a **data
 * type** and each of the declaring type's variants must be one of its variants
 * with the same fields — flattening a `Tree` into a `List` changes the shapes,
 * and the arm that states that collapse belongs to a `fold`.
 *
 * **The result type is the authority for both halves of a rebuild**, exactly as
 * it is for a construction the author wrote: the emitted term names the result
 * carrier, and the arguments are placed in the *result variant's* declaration
 * order. Reading the order from the declaring variant while naming the result
 * carrier would put each argument in the other type's slot whenever the two
 * declare their fields in different orders.
 */
function elaborateMap(
    map: MapDecl,
    decl: DataDecl,
    carrier: DataType,
    published: ReadonlyMap<string, Type>,
): ElaboratedOperation {
    const resultType = mapResultType(map, carrier, decl.name, published)
    const transforms = new Map<string, FieldTransform>(
        map.transforms.map((t) => [t.field, t]),
    )
    // A map may take one extra argument (`scale` needs its factor). It is a
    // lambda around the whole fold, exactly as a fold's `in:` is
    // (`elaboration.md` §3.1), so the transform bodies read it as `in`.
    const parameterName = map.spec?.entries.some((e) => e.key === "in") ? "in" : undefined
    const parameterType = parameterName === undefined
        ? undefined
        : declaredSpecType(map, "in", decl.name, published)
    // The handler binds the variant's fields, so the `in:` lambda needs a name
    // none of them uses — a field called `in_` would otherwise shadow it and a
    // transform writing `in` would read the field instead (`emittedInBinding`'s
    // hygiene rule, applied to a map's field set).
    const inBinding = freeBinderName(
        new Set(carrier.variants.flatMap((v) => v.fields.map((f) => f.name))),
        ["in_"],
    )
    const signature = {
        name: map.name,
        // The carrier is the first parameter — an operation's receiver — and
        // `in:` adds one, exactly as for a fold (`elaboration.md` §3.1).
        paramTypes:
            (parameterType === undefined ? [carrier] : [carrier, parameterType]) as readonly Type[],
        resultType,
        source: map,
    }
    // The parameter slot holds the same scoping error a fold's does: `Family`
    // names the recursive position inside a field, and a signature has no μ
    // binder above it, so the argument can never be supplied. Reported before the
    // `out:` verdict because it is about the declaration's own parameter, and the
    // remedy is in a different slot.
    if (parameterType instanceof FamilyType) {
        return {
            ...signature,
            definition: "",
            error: familyParameterMessage("map", map.name),
        }
    }
    // A map rebuilds each variant of the type it produces, so `out:` has to name
    // a type that has variants. Anything else — `Any`, `Nothing`, the recursive
    // position — cannot be rebuilt, and substituting the declaring type for it
    // would emit a term of a type the declaration never named.
    if (!(resultType instanceof DataType)) {
        return {
            ...signature,
            definition: "",
            error:
                `\`map ${map.name}\` declares \`out: ${resultType}\`, which is not a data type — ` +
                `a map rebuilds each variant of the type it produces, so \`out:\` must name one ` +
                `(omit it to rebuild "${decl.name}")`,
        }
    }
    const ctx: RenderCtx = {
        declName: decl.name,
        published,
        carrier,
        constructionCarrier: resultType,
        inBinding,
        unresolvedConstructions: new Set(),
    }

    // A field whose declaration disagrees with itself cannot be typed. Decided
    // here, with the declarations in hand.
    const fieldProblems: string[] = []
    for (const transform of map.transforms) {
        const resolved = fieldTypeOf(carrier, transform.field)
        if ("conflict" in resolved) {
            fieldProblems.push(
                resolved.conflict.length === 0
                    ? `transforms "${transform.field}", which no variant of "${decl.name}" ` +
                        `declares`
                    : `transforms "${transform.field}", which "${decl.name}" declares at more ` +
                        `than one type (${resolved.conflict.join(", ")}) — a transform has one ` +
                        `type, so the variants must agree`,
            )
        }
    }

    const handlers: string[] = []
    for (const variant of carrier.variants) {
        // The variant this one rebuilds. A map copies structure, so the shapes
        // must agree; a missing variant or a differing field set is a shape
        // change, and the arm that states a collapse belongs to a `fold`.
        const rebuilt = resultType.findVariant(variant.name)
        if (rebuilt === undefined) {
            fieldProblems.push(
                `rebuilds "${variant.name}", which "${resultType.name}" does not declare — ` +
                    `a map's \`out:\` must have the same variants as the type it maps`,
            )
            continue
        }
        const sourceFields = new Set(variant.fields.map((f) => f.name))
        const rebuiltFields = new Set(rebuilt.fields.map((f) => f.name))
        const differs = variant.fields.length !== rebuilt.fields.length ||
            [...sourceFields].some((name) => !rebuiltFields.has(name))
        if (differs) {
            fieldProblems.push(
                `rebuilds "${variant.name}" as "${resultType.name} ${variant.name}", whose ` +
                    `fields (${[...rebuiltFields].join(", ") || "none"}) differ from ` +
                    `"${decl.name} ${variant.name}"'s (${[...sourceFields].join(", ")}) — ` +
                    `a map copies structure, so the two must declare the same fields`,
            )
            continue
        }
        const args = rebuilt.fields.map((field) => {
            const transform = transforms.get(field.name)
            return transform === undefined ? field.name : renderTransformBody(
                transform.body,
                transform.param,
                field.name,
                field.type,
                ctx,
            )
        })
        const binders = variant.fields.map((f) => f.name).join(" ")
        const rebuiltVariant = renderConstruction(resultType, variant.name, args)
        handlers.push(`${variant.name}(${binders}) -> ${rebuiltVariant}`)
    }

    const shape = {
        ...signature,
        definition: `${
            lambdaChain(
                decl.name,
                parameterName === undefined ? [] : [inBinding],
                parameterType === undefined ? [] : [parameterType],
            )
        }fold [${decl.name}] e { ${handlers.join(", ")} }`,
    }
    // A construction in a transform body the emitter could not name a carrier
    // for is reported rather than installed with whatever carrier the core's
    // index chose.
    const failure = firstUnresolved(ctx) ??
        (fieldProblems.length === 0 ? undefined : fieldProblems.join("; "))
    return failure === undefined ? shape : { ...shape, error: failure }
}

/**
 * The first construction-rendering problem an emission recorded, if any.
 *
 * One at a time: an operation is installed or reported once, and the first
 * finding already names the ambiguity.
 */
function firstUnresolved(ctx: RenderCtx): string | undefined {
    return ctx.unresolvedConstructions.values().next().value
}

/** The result of reading a fold's result type off its definition. */
type InferredResult =
    | { readonly kind: "typed"; readonly type: Type }
    | { readonly kind: "ambiguous" }

/**
 * The LUB of a fold's arm bodies, read from the emitted term.
 *
 * `T-Fold`'s σ fixpoint already computes this: the term's residue after peeling
 * the declared parameters *is* the join of the arms, seeded at `⊥` (`lc.md`
 * §5.2). Re-deriving it from the arm bodies would be a second implementation of
 * the same rule, so it is read through the core's own peel.
 *
 * `Any` is the LUB only when an arm is itself `Any`-typed; otherwise it means no
 * common supertype exists below `Any` — `join` collapses both cases into one
 * value, so the arms are consulted to tell them apart. An arm that cannot be
 * typed alone is left to the verdict, which reports it.
 */
function inferResultType(
    fold: FoldDecl,
    paramTypes: readonly Type[],
    definition: string,
    context: FoldContext,
): InferredResult {
    const peeled = new LCTypeCheck().setRegistry(context.registry)
        .peelDeclaredParameters(new OpSig(fold.name, [...paramTypes], Any, definition))
    if (typeof peeled === "string") return { kind: "ambiguous" }
    if (!(peeled.residue instanceof AnyType)) return { kind: "typed", type: peeled.residue }
    return fold.arms.some((arm) => isAnyTypedArm(arm, context))
        ? { kind: "typed", type: Any }
        : { kind: "ambiguous" }
}

/**
 * The first arm whose body does not produce the declared `out:`, as a
 * diagnostic, or `undefined` when every arm does.
 *
 * This is `T-Fold`'s premise `Γ ⊢ tᵢ : σ` read case by case. It exists because
 * the signature/definition verdict sees the σ fixpoint's *result*, and when two
 * arms disagree that result is `Any` — the lattice TOP, which satisfies any
 * declared `out:` at the result position, so the verdict accepts the fold saying
 * only "returns Any", naming neither the case nor the type that disagreed.
 * Checking each case first makes the diagnostic point at the mistake.
 *
 * An arm typed `Any` is skipped: `Any` is `<:` nothing but itself, so the verdict
 * reports it against a narrower declaration either way, and that report is the
 * accurate one — the arm genuinely produces a value that is not the declared
 * type. This check's job is to name *which* arm disagreed.
 */
function firstArmNotProducing(
    fold: FoldDecl,
    declared: Type,
    context: FoldContext,
): string | undefined {
    // `T-Fold` types an arm over the fold's result: `Fᵢ(σ)[α := σ] → σ` (`lc.md`
    // §5.2), so a recursive field stands for σ, not for the carrier. Naming the
    // carrier here rejects every arm that returns a folded subterm under an
    // `out:` unlike the carrier — a shape-changing fold, which is what a map to
    // another type elaborates to.
    const atResult = { ...context, substitution: declared }
    for (const arm of fold.arms) {
        const produced = armBodyType(arm, atResult)
        if (produced === undefined || produced instanceof AnyType) continue
        if (isSubtype(produced, declared)) continue
        return notProducingMessage(arm, produced, declared)
    }
    return undefined
}

/**
 * Why one arm does not produce the declared `out:`.
 *
 * A declared `Family` is a class of its own, and it needs its own sentence: the
 * name denotes the μ-bound reference *inside a field*, so no arm can produce a
 * value of it and the remedy is never in the body. Saying only that the arm
 * returned a concrete type would send the author to inspect a body that is
 * correct.
 */
function notProducingMessage(arm: CaseArm, produced: Type, declared: Type): string {
    const armName = arm.head.variant ?? "_"
    if (declared instanceof FamilyType) return familyResultMessage(armName, produced)
    return `the arm for "${armName}" returns ${produced}, ` +
        `which is not <: the declared \`out: ${declared}\``
}

/**
 * The diagnostic for a fold whose declared `out:` is `Family`.
 *
 * Two shapes reach it, and both are the same mistake: an arm returns a concrete
 * type that is not `<: Family`, or *every* arm returns the raw recursive field —
 * the case the per-arm premise accepts because σ substitutes for that field. The
 * first is reported with the arm that disagreed; the second has no offending arm,
 * so it names the declaration instead.
 */
function familyResultMessage(armOrFold: string, produced?: Type): string {
    const declared = produced === undefined
        ? `\`fold ${armOrFold}\` declares \`out: Family\``
        : `the arm for "${armOrFold}" returns ${produced}`
    return `${declared}, and \`Family\` names no carrier — it is the recursive position inside a ` +
        `field, so no value is \`<: Family\` and no caller could hold the result; spell ` +
        `\`Self\` or the declaring type's name in \`out:\``
}

/**
 * The diagnostic for a signature whose parameter is `Family`.
 *
 * The definition would fail the core's own check anyway, but only after the type
 * variable had been round-tripped through `toString()` and re-minted as a fresh
 * `TypeVar`, which reports `parameter type Family does not match the declared
 * Family` — naming neither the rule nor the remedy. Rejecting it here says what
 * is wrong with the declaration.
 */
function familyParameterMessage(kind: "fold" | "map", name: string): string {
    return `\`${kind} ${name}\` declares \`in: Family\`, and \`Family\` names no carrier — ` +
        `it is the recursive position inside a field, so no value is \`<: Family\` and no caller ` +
        `could supply the argument; spell \`Self\` or the declaring type's name in \`in:\``
}

/** Whether the arm's body is `Any`-typed — the case an inferred `Any` is honest. */
function isAnyTypedArm(arm: CaseArm, context: FoldContext): boolean {
    return armBodyType(arm, context) instanceof AnyType
}

/**
 * One fold arm body's type, with the arm's bindings in scope.
 *
 * The bindings are the variant's fields at their **declared** types, plus the
 * fold's `in:` parameter. A recursive (`Family`) field is bound to the type the
 * arm's own result contributes — `T-Fold`'s σ, which `context.substitution`
 * names (`lc.md` §5.2). Typing it at the carrier instead is only sound while σ
 * *is* the carrier, which is why that substitution went unnoticed.
 *
 * Two callers want two different σ. Deciding whether the arms **agree with each
 * other** seeds the fixpoint at the carrier: a seed cannot move a fixpoint's
 * limit, and every arm must type before any agreement is meaningful. Deciding
 * whether one arm satisfies a **declared** `out:` passes that type, because it
 * is the σ the premise substitutes and no fixpoint intervenes.
 *
 * `undefined` means the body does not type-check on its own, which the
 * signature/definition verdict reports.
 */
function armBodyType(arm: CaseArm, context: FoldContext): Type | undefined {
    const variant = context.carrier.findVariant(arm.head.variant ?? "")
    if (variant === undefined) return undefined
    // A recursive field arrives already folded, so it is σ here. The same list is
    // the lambda chain's annotations and the declared parameters, so
    // `peelDeclaredParameters` sees them agree and the residue is the body's type.
    //
    // Under a paramorphism a recursive binder holds the **pair**, not σ: the body
    // may read `@old` from it, and the rewrite in `renderReference` projects it.
    // Annotating it with the result type instead would give the projection a
    // non-pair argument, so the arm could not be typed and the per-arm check
    // would decline instead of naming the arm that disagreed.
    const recursive = context.pair ?? context.substitution
    const fieldTypes = variant.fields.map((field) =>
        field.type instanceof FamilyType ? recursive : field.type
    )
    const binders = armBinderNames(arm, variant).map((name, i) => `\\${name}:${fieldTypes[i]}. `)
    const parameters = context.parameterTypes.map((type) =>
        `\\${context.render.inBinding}:${type}. `
    )
    // The body renders to the arm's `res` component either way: the pair is
    // wrapped around it at emission, and the declared `out:` is that component.
    //
    // A zygomorphism's `@aux d` needs the arm's recursive binders to know which
    // subterm the companion folds, and this check renders the arm under the same
    // context the emission does — otherwise the read would render as a bare name,
    // the body would fail to type, and the check would decline instead of naming
    // the arm that disagreed.
    const paramorphism = context.render.paramorphism
    const body = renderExpr(arm.body, {
        ...context.render,
        paramorphism: paramorphism === undefined ? undefined : {
            ...paramorphism,
            recursiveBinders: variant.fields
                .map((field, i) => {
                    const name = armBinderNames(arm, variant)[i]
                    return field.type instanceof FamilyType ? name : undefined
                })
                .filter((name) => name !== undefined),
        },
    })
    const peeled = new LCTypeCheck().setRegistry(context.registry)
        .peelDeclaredParameters(
            new OpSig(
                `arm_${arm.head.variant ?? "wild"}`,
                [...fieldTypes, ...context.parameterTypes],
                Any,
                `${binders.join("")}${parameters.join("")}${body}`,
            ),
        )
    return typeof peeled === "string" ? undefined : peeled.residue
}

/** What an arm-body typing needs beyond the renderer. */
interface FoldContext {
    readonly registry: TypeRegistry
    /** The carrier — the fold's first parameter, and the σ seed for agreement. */
    readonly carrier: DataType
    /**
     * What a recursive field stands for while one arm is typed — `T-Fold`'s σ.
     * The carrier when the question is whether the arms agree; the declared
     * `out:` when the question is whether one arm produces it.
     */
    readonly substitution: Type
    readonly parameterTypes: readonly Type[]
    readonly render: RenderCtx
    /**
     * The pair a paramorphism's recursive binders hold, when the fold's σ is one.
     *
     * Absent for an ordinary fold; present for a `<para>` fold whose arms read
     * `@old`, where it replaces `substitution` as a recursive binder's type.
     */
    readonly pair?: DataType
}

/** The diagnostic for an omitted `out:` whose arms have no common type. */
function ambiguousOutMessage(fold: FoldDecl): string {
    return `\`fold ${fold.name}\` declares no \`out:\`, and its arms have no common type — ` +
        `an \`Any\` result describes none of them, so declare \`out: Any\` if that is intended`
}

/**
 * The name the fold's extra argument is bound to in the emitted core term.
 *
 * The surface spells it `in` — a keyword, read from an arm body like `self`.
 * The core reserves that word for its `let … in` delimiter (`LC_RESERVED_WORDS`)
 * and admits only `[A-Za-z0-9_]` in an identifier, so the emitted binder needs a
 * core-legal spelling; the reference sites render through the same value, so the
 * two cannot drift.
 *
 * The name is made **hygienic** against the arm's own bindings: a field may be
 * named `in_` (it is an ordinary identifier), so the first candidate that the
 * variant's fields do not already use wins. The last candidate needs no check —
 * only one field name is tried against it.
 */
function emittedInBinding(fold: FoldDecl, carrier: DataType): string {
    const taken = new Set<string>()
    for (const arm of fold.arms) {
        const variant = carrier.findVariant(arm.head.variant ?? "")
        // A name no arm binds is still taken: the lambda encloses every handler,
        // so a collision in any arm would shadow it there. An arm whose variant
        // is unresolvable contributes its written names, which is the
        // conservative reading for a name that must not collide.
        const names = variant === undefined
            ? arm.head.bindings.map((b) => b.name.text)
            : armBinderNames(arm, variant)
        for (const name of names) taken.add(name)
    }
    return freeBinderName(taken, ["in_"])
}

/**
 * The first spelling `bound` does not already use, preferring `seed`.
 *
 * One rule for every name the emitter mints, because the failure it prevents is
 * one failure: a binder the author never wrote must not shadow a name that is
 * already bound in the same handler or the lambda enclosing it. Both callers
 * have the same shape — a preferred spelling plus suffixed fallbacks — and both
 * consult a set gathered from the emitted term rather than from the source,
 * because the source's names are not the term's.
 */
function freeBinderName(bound: ReadonlySet<string>, seed: readonly string[]): string {
    for (const candidate of seed) {
        if (!bound.has(candidate)) return candidate
    }
    const base = seed[seed.length - 1] ?? "_unused"
    for (const suffix of ["_", "__", "___", "____"]) {
        const candidate = `${base.replace(/_+$/, "")}${suffix}`
        if (!bound.has(candidate)) return candidate
    }
    // More than five collisions on one name is not a case worth carrying more
    // candidates for; a collision here is a name the author chose.
    return `${base.replace(/_+$/, "")}_____`
}

/**
 * The emitted lambda chain: the carrier as `e`, then one lambda per `in:`
 * parameter.
 *
 * The core's `E-Op` applies a definition by currying (`lc.md` §3.1, where
 * `def(op) = λx₁:σ₁. … λxₙ:σₙ. t`), so the definition's shape must be a lambda
 * per declared parameter — one short is a definition that does not type as its
 * signature, which is what made a two-parameter fold elaborate to a
 * one-parameter term.
 *
 * Every binder is annotated. The core's `T-Abs` reads the type from the binder,
 * so an unannotated `\other.` has no type and the definition fails to parse —
 * the annotation is syntax, not decoration.
 *
 * The emitted text is a `toString()` of each declared type, which is only sound
 * because `elaborateType` has already resolved every name a signature may hold
 * to a concrete type: `Self` becomes the declaring type's handle and a literal
 * name becomes the same handle, so neither reaches here as a bare name. The one
 * value it does *not* resolve is `FamilyType`, whose `toString()` is `"Family"` —
 * a name with no `atomType` entry, so the core mints a fresh `TypeVar` and
 * reports `parameter type Family does not match the declared Family`, naming
 * neither side usefully. Both callers refuse a `Family` parameter for that
 * reason before emitting anything (`familyParameterMessage`), which is what keeps
 * this function's round-trip total.
 */
function lambdaChain(
    carrier: string,
    parameters: readonly string[],
    parameterTypes: readonly Type[],
): string {
    let chain = `\\e:${carrier}. `
    for (let i = 0; i < parameters.length; i++) {
        chain += `\\${parameters[i]}:${parameterTypes[i]!.toString()}. `
    }
    return chain
}

/**
 * A spec entry's type, or a default.
 *
 * `in:` defaults to the declaring type — a fold over a `Stack` takes a `Stack`,
 * which is also what the arm-beyond-field bindings refer to. `out:` has no
 * default here: an omitted `out:` is **inferred** from the arms
 * (`inferResultType`), so `declaredSpecType` is what tells the two cases apart.
 */
function specType(
    fold: FoldDecl,
    key: "in",
    self: DataType,
    ownerName: string,
    published: ReadonlyMap<string, Type>,
): Type {
    return declaredSpecType(fold, key, ownerName, published) ?? self
}

/**
 * The type a spec entry declares, or `undefined` when the fold omits it.
 *
 * The distinction is what makes `out:` inference possible: a fold that does not
 * state its result has one *computed*, so a caller must be able to tell "declared
 * `Any`" from "declared nothing". Collapsing the two would substitute the lattice
 * top for every fold that did not answer the question, and an inferred result is
 * never reached.
 */
function declaredSpecType(
    fold: FoldDecl | MapDecl,
    key: "in" | "out",
    ownerName: string,
    published: ReadonlyMap<string, Type>,
): Type | undefined {
    const entry = fold.spec?.entries.find((e) => e.key === key && e.kind === "type")
    if (entry === undefined || entry.kind !== "type") return undefined
    // A published handle map yields `Type`, so the signature needs no cast.
    return elaborateType(entry.type, ownerName, published)
}
/** What the renderer needs besides the expression: the program's declared types. */
interface RenderCtx {
    /**
     * The declaring type's name, for `Family`/`Self` in expression position.
     *
     * A name rather than the declaration is all this context needs, and the
     * narrower shape is what lets a spec-record term render with the same
     * rules: a law's argument belongs to the declaring type but not to any one
     * operation's arms.
     */
    readonly declName: string
    /** The program's published types, for a construction's declared field order. */
    readonly published: ReadonlyMap<string, Type>
    /**
     * The type whose body is being emitted — a fold's carrier, or a map's
     * declaring type.
     *
     * Two lookups are scoped to it, and both are about *reading the source*: an
     * arm's variant is looked up here (`declaringVariant`), and a construction
     * whose variant this type declares belongs to it. A scan of every published
     * type answers with a different type's declaration of the same name, which
     * is how a handler came to bind the wrong carrier's fields.
     */
    readonly carrier: DataType
    /**
     * The type a *rebuilt* construction belongs to, when it is not `carrier`.
     *
     * A `map` rebuilds its `out:` type rather than the type it is declared in, so
     * its handler bodies emit the result carrier's variants while the handler
     * keys still name the declaring type's. Keeping the two apart is what stops
     * one field from answering both questions: a construction in a transform
     * body belongs to the field it produces (the declaring type), while the
     * variant the handler rebuilds belongs to the result type.
     *
     * Absent for a fold, whose constructions belong to its own carrier.
     */
    readonly constructionCarrier?: DataType
    /** The core spelling of the fold's extra argument — see `emittedInBinding`. */
    readonly inBinding: string
    /**
     * Constructions this emission could not name a carrier for.
     *
     * A construction whose variant no reachable type declares has no answer the
     * emitter can derive: several types declare the name and none is the
     * emitting declaration's carrier. Emitting it bare hands the choice to the
     * core's name-keyed index, which is precisely the declaration-order
     * dependence this pass exists to remove (`overview.md` §12.78), so the
     * construction is recorded here and the operation is reported rather than
     * installed with a carrier nobody chose. Deduplicated because one body is
     * rendered more than once (once to emit, once to type the arm).
     */
    readonly unresolvedConstructions: Set<string>
    /**
     * A name the enclosing emission renames — a `map` transform's own binding
     * for the field it rewrites.
     *
     * The core handler binds the variant's fields (`lc.md` §3.1), so a transform
     * may not choose its own name: one transform serves every variant that
     * declares the field, and each of those handlers binds it under the field's
     * name. The transform's body therefore renders with its parameter rewritten
     * to the field, which is what lets `contents x -> x * 2` work regardless of
     * what the author called the value.
     */
    readonly alias?: { readonly name: string; readonly as: string }
    /**
     * The paramorphism encoding this fold's arms render under, when it declares
     * `<para>` and a body reads `@old`.
     *
     * A scheme read has no core spelling (`lc.md` §2.2 has no `snd`), so the
     * emitter rewrites `@old f` into the pair's `raw` component. **Not every
     * binder holds a pair**: `@old f` names the value bound at `f` before
     * folding, which for a recursive field is the pair's second component and
     * for any other field is the field's value itself — so `held` records which
     * binders are recursive, and the others render as themselves.
     */
    readonly paramorphism?: {
        readonly raw: string
        /** Per arm binder name, whether that binder holds the pair. */
        readonly held: ReadonlyMap<string, boolean>
        /**
         * The companion operation a zygomorphism reads, when it declares
         * `<aux: #d>` and a body reads `@aux d` (`elaboration.md` §4.3).
         *
         * `@aux d` denotes `d` applied to the **raw** subterm, so the read
         * renders as an application of this name to the same projection `@old`
         * uses. A fold that declares `<aux: …>` but never reads it renders none
         * of this, and one that reads it without declaring a companion is
         * rejected before emission.
         */
        readonly companion?: string
        /**
         * The binder names this arm's recursive fields are bound to, when the
         * body being rendered is one arm of a zygomorphism.
         *
         * `@aux d`'s operand names the **companion operation**, not a binder, so
         * the subterm it folds can only come from the arm itself — and an arm
         * with two recursive fields has no single one to offer. The arm is
         * therefore resolved before the read renders, and the ambiguity is
         * rejected there rather than silently picking a slot.
         */
        readonly recursiveBinders?: readonly string[]
    }
}

/**
 * One case arm → one core handler. The core separates bindings with **spaces**
 * and handlers with **commas** — `{ Empty() -> 0, Push(v rest) -> rest }`. Getting
 * this wrong is silent: the parse just fails, with no hint that a separator is the
 * cause.
 *
 * Only the variant's fields appear in the handler's binding list. An arm head's
 * bindings beyond that count *name* the fold's `in:` parameter, which is a
 * curried lambda around the whole fold (`surface-grammar.md` §4.1) — emitting
 * the name here would rebind it inside the handler, and `E-Fold`'s walk over
 * `variant.fields` (`lc.md` §3.1) would never supply a value for it.
 *
 * `renderArm` is only ever handed a **named** arm. A wildcard `_` is expanded
 * before this point (`elaborateFold`), into one named arm per variant the fold
 * does not otherwise cover — because the core's `fold` has no open-wildcard
 * handler, and the expansion is only sound with the fold's variant set in hand.
 * Expanding it here, per arm, would give every enclosing fold the same meaning
 * regardless of which variants it actually has.
 */
function renderArm(arm: CaseArm, ctx: RenderCtx): string {
    const body = renderExpr(arm.body, ctx)
    const variant = declaringVariant(arm, ctx)
    const binders = armBinderNames(arm, variant)
    return `${arm.head.variant}(${binders.join(" ")}) -> ${body}`
}

/**
 * The core binders for one arm's handler, in field order.
 *
 * Every name in the list must be distinct, because the core reads a handler's
 * binding list positionally and a repeat binds the same variable twice — the
 * second occurrence wins, so the first slot becomes unreadable and a body that
 * names it silently reads the other field.
 *
 * Two sources of a name make that a live hazard rather than a theoretical one.
 * A `:`-marked binder is the author's, but it is not the only name in the list:
 * a discarded slot is spelled with the field's declared name, which the author
 * never wrote and so could not have collided on purpose. `X :b _` over
 * `X a: … b: …` wants `b` for the first slot and the fallback for the second
 * would also be `b`. The fallback therefore has to be chosen against the names
 * it lands beside, exactly as the `in:` binder is (`freeBinderName`), and not
 * merely read off the declaration.
 */
function armBinderNames(arm: CaseArm, variant: Variant): string[] {
    const written = arm.head.bindings
    // The author-chosen names first: they are what the body reads, so they are
    // the ones a fallback must avoid, never the other way round.
    const taken = new Set(
        written.filter((b) => b.name.text !== "_").map((b) => b.name.text),
    )
    // **Label-keyed**: a binding names the field it fills, so the head's order
    // carries no meaning. `Cons :rest :value` and `Cons :value :rest` denote the
    // same handler, and the emitted argument list is always the declaration's
    // order — which is what makes reordering a head mean what it reads like.
    return variant.fields.map((field, position) => {
        // A binding with a label names its field; a bare `_` has none, so it
        // discards the field **in the position it was written** — the one place
        // position still means something, because a discard carries no name to
        // be keyed by (`label: _` is the unambiguous spelling, §4.1).
        const binder = written.find((b) =>
            b.label === field.name ||
            (b.label === undefined && b.name.text === "_" &&
                written.indexOf(b) === position)
        )
        if (binder !== undefined && binder.name.text !== "_") return coreLegalName(binder.name.text)
        const name = coreLegalName(freeBinderName(taken, [field.name]))
        taken.add(name)
        return name
    })
}

/**
 * The variant an arm's head names, on the fold's own carrier.
 *
 * The lookup is scoped to `ctx.carrier`, which is what `armBodyType` reads too,
 * so the slots the handler binds and the slots the body's typing saw cannot be
 * answered by two different declarations. Resolution has already reported an
 * unknown variant against this same carrier, so a miss here is a caller bug on
 * an unresolved program; it throws rather than falling back to the written
 * bindings, because a fallback would silently emit a handler with the wrong
 * arity.
 */
function declaringVariant(arm: CaseArm, ctx: RenderCtx): Variant {
    const variant = ctx.carrier.findVariant(arm.head.variant ?? "")
    if (variant !== undefined) return variant
    throw new Error(
        `arm for "${arm.head.variant}" names a variant "${ctx.carrier.name}" does not declare`,
    )
}

// ── Expressions ──────────────────────────────────────────────────────────────

/**
 * Render an expression as core concrete syntax.
 *
 * The core's surface is small and positional: construction is `Variant(args)`
 * with commas, a symbolic operation is applied between its operands, and a
 * declared operation is applied by juxtaposition. Named-argument construction
 * therefore becomes positional here (`elaboration.md` §2.7) — the whole point of
 * elaboration.
 */
function renderExpr(expr: Expr, ctx: RenderCtx): string {
    switch (expr.kind) {
        case "binop":
            // An infix operator IS an operation application: `a + b` is
            // `#+(ℰ(a), ℰ(b))` (`elaboration.md` §2.4). The core has no infix
            // level, and the operator's name is its own (`+`, not an alias of
            // a named twin), so the symbol is applied like any named operation
            // — with the sigil that marks an application.
            return `${renderOperationName(expr.op)}(` +
                `${renderExpr(expr.lhs, ctx)}, ${renderExpr(expr.rhs, ctx)})`
        case "call":
            return renderCall(expr.receiver, expr.parts, expr.messages, ctx)
        default:
            return renderPrimary(expr, ctx)
    }
}
/**
 * A selector's parts are the operation's keyword sequence, which the core spells by
 * applying: `receiver size` is `size(receiver)`. A keyword send eliminates its
 * receiver, so the receiver is the operation's argument, not its owner — hence the
 * positional pass.
 *
 * The reverse holds for an unlabelled send: `Succ p` is a send of `p` **to** `Succ`,
 * which the core spells `p(Succ)`. That is why the order below is
 * `message(receiver)`.
 */
function renderCall(
    receiver: Primary,
    parts: readonly { key: string; value: Expr }[],
    messages: readonly string[],
    ctx: RenderCtx,
): string {
    let rendered = renderPrimary(receiver, ctx)
    for (const message of messages) {
        // An unlabelled send is an operation application (`elaboration.md`
        // §2.5: `recv negate` is `negate(ℰ(recv))`), so it carries the sigil
        // like any other application.
        rendered = `${renderOperationName(message)}(${rendered})`
    }
    if (parts.length > 0) {
        const args = parts.map((p) => renderExpr(p.value, ctx))
        // The selector is the operation's keyword sequence — the operation's
        // name in this position — so it too is applied, not emitted bare.
        const selector = renderOperationName(parts.map((p) => p.key).join(":"))
        rendered = `${selector}(${[rendered, ...args].join(", ")})`
    }
    return rendered
}

/**
 * A `ref` — an ordinary name, or a recursion-scheme read when the fold's arms
 * render under a paramorphism.
 *
 * `@old f` is the one machine read with an encoding: it denotes the value `f`
 * held before folding. For a recursive field that value is the pair's `raw`
 * component; for any other field the binder already holds it, because a fold
 * substitutes σ only for the recursive positions (`lc.md` §5.2). There is no core
 * form for the read itself, so emitting it verbatim produces text the core
 * rejects as one `not-well-formed` naming neither the read nor the arm.
 *
 * The operand is an arm **binder**, so the emitted form is built from the
 * binder's core spelling — which is the same name the handler binds, since the
 * render context's arm already chose it (`armBinderNames`).
 */
function renderReference(name: Name, ctx: RenderCtx): string {
    if (ctx.paramorphism !== undefined && name.space === "machine") {
        const read = name.text.match(/^old (.+)$/)
        if (read !== null) {
            const binder = coreLegalName(read[1]!)
            // A caller that supplied no `held` map cannot tell the two apart; it
            // is a resolved program's arm, so every binder is one or the other
            // and the read's own binder is the only name that can answer.
            return ctx.paramorphism.held.get(binder) === true
                ? `(${ctx.paramorphism.raw} ${binder})`
                : binder
        }
        const aux = name.text.match(/^aux (.+)$/)
        const companion = ctx.paramorphism.companion
        if (aux !== null && companion !== undefined) {
            // The operand names the companion, so the operand is NOT a binder
            // and only the arm can say which subterm is folded. An arm with no
            // recursive field has nothing to apply it to, and one with two was
            // rejected before emission.
            const recursive = ctx.paramorphism.recursiveBinders ?? []
            const binder = recursive[0]
            if (binder === undefined) return coreSpelling(name, ctx)
            return `${OP_NAME_SIGIL}${companion}((${ctx.paramorphism.raw} ${binder}))`
        }
    }
    return coreSpelling(name, ctx)
}

/**
 * **The only place a surface name becomes emitted text.**
 *
 * Every name in a resolved surface program carries its namespace (`Name`), and
 * every emitted name comes through here. That is deliberate: before this funnel
 * the `ref` arm knew the `in -> in_` rename and the `opRef` arm did not, so when
 * `in` stopped being a keyword the rename was silently skipped and the emitted
 * body referenced a name the lambda did not bind. One funnel makes "forget a
 * rename" unrepresentable rather than merely unlikely.
 *
 * The renames, and why each exists:
 *
 * - `Family`/`Self` are the recursive position; the core spells it as the
 *   enclosing type's name (`lc.md` §5.2).
 * - `in` is the fold's extra argument, renamed because the **core** reserves
 *   `in` (`LC_RESERVED_WORDS`, its `let … in` delimiter).
 * - A `map` transform's parameter stands for the field the handler binds, so it
 *   renders as that field rather than as the name the author chose.
 */
function coreSpelling(name: Name, ctx: RenderCtx, qualifier?: string): string {
    if (qualifier !== undefined) return `${qualifier} ${name.text}`
    if (name.space === "machine") {
        // The fold's extra argument, renamed because the **core** reserves `in`
        // (`LC_RESERVED_WORDS`, its `let … in` delimiter).
        if (name.text === "in") return ctx.inBinding
        return name.text
    }
    if (name.text === "Family" || name.text === "Self") return ctx.declName
    if (ctx.alias !== undefined && name.text === ctx.alias.name) return ctx.alias.as
    return coreLegalName(name.text)
}

/**
 * A user name made legal in the core, by appending `_` while the core reserves
 * the spelling.
 *
 * `in` became an ordinary surface identifier when `@` took over the machine's
 * namespace, so a field, an operation or an arm binder may be called `in` — and
 * emitting it verbatim produces text the core cannot parse (`LC_RESERVED_WORDS`
 * holds `in`, its `let … in` delimiter), which surfaced as one whole-definition
 * `not-well-formed` with no span. Every site that emits a user-chosen name calls
 * this, so the escape cannot exist at one site and not another; that is the same
 * reason `coreSpelling` exists at all.
 */
function coreLegalName(text: string): string {
    let legal = text
    while (LC_RESERVED_WORDS.includes(legal)) legal = `${legal}_`
    return legal
}

/** Render a primary as core concrete syntax. */
function renderPrimary(primary: Primary, ctx: RenderCtx): string {
    switch (primary.kind) {
        case "lit":
            return primary.text
        case "ref":
            return renderReference(primary.name, ctx)
        case "variantRef": {
            // A zero-field variant is a *construction* in the core, not a bare
            // name: `Empty` in the core's syntax is a variable reference, and
            // `Empty()` is the nullary constructor (`lc.md` §2.2's
            // `variantProd`). The surface spells the constructor by name alone
            // (`grammar.ts`'s `construction`), so elaboration supplies the
            // parens.
            const owner = constructionOwner(primary, ctx)
            return renderConstruction(owner, primary.name.text, [])
        }
        case "construction": {
            // The core's construction is positional, so the named arguments are
            // emitted in the variant's **declaration** order. The caller wrote
            // each field by name and the order they wrote it in carries no
            // meaning; resolution has already ensured the names are exactly the
            // declared set, so every field finds its slot.
            //
            // Both the order and the carrier come from the SAME type: the
            // author's qualifier when written, otherwise the carrier of the
            // declaration being emitted. Reading either from a scan of every
            // published type makes the value's identity and its slots follow
            // declaration order (`surface-grammar.md` §2.8).
            const owner = constructionOwner(primary, ctx)
            const declared = declaredFieldOrder(primary.variant, owner, primary)
            const values = new Map(primary.fields.map((f) => [f.key, f.value]))
            const args = declared.map((name) => {
                const value = values.get(name)
                return value === undefined ? "" : renderExpr(value, ctx)
            })
            return renderConstruction(owner, primary.variant, args)
        }
        case "paren":
            return `(${renderExpr(primary.inner, ctx)})`
        case "opRef":
            // A bare operation reference has no core spelling: the core names
            // an operation only inside an application (`#name(args)`), and a
            // lone `#name` is not a term. The surface has no reference
            // position either (`surface-syntax.md` §3.1 — a function value
            // cannot be passed), so this arm is unreachable on a resolved,
            // elaborated program; it stays a name rather than inventing a
            // spelling that would not parse.
            //
            // A `map` transform's parameter arrives here: a bare lowercase name
            // is an `opRef`, and the handler binds it under the field's name.
            // Same funnel as a `ref`, so the rename cannot exist in one arm and
            // not the other.
            return coreSpelling(primary.name, ctx, primary.qualifier)
    }
}

/**
 * A construction's core spelling, naming its carrier.
 *
 * The core's **bare** form leaves the carrier to a by-name lookup that answers
 * with whichever type registered last, so a term that does not name its type
 * means the declaration order of the program it came from. (Inside a `fold` the
 * carrier is pinned by the annotation, so the lookup only decides which variant
 * is meant; a term outside one has nothing but the name.) A construction the
 * surface emits never carries that meaning: every one names the type it belongs
 * to — `#T Cₖ(t₁, …, tₙ)`, the form `T-Variant` is applied at (`lc.md` §2.2,
 * §5.1).
 *
 * A term with **no** owner is emitted bare rather than rejected here: naming one
 * would be inventing a carrier, and the caller has already reported the reason
 * (`constructionOwner` below). Keeping the text intact also lets the failure
 * read as a type error rather than a parse error.
 */
function renderConstruction(
    owner: DataType | undefined,
    variant: string,
    args: readonly string[],
): string {
    const spelled = `${variant}(${args.join(", ")})`
    return owner === undefined ? spelled : `${OP_NAME_SIGIL}${owner.name} ${spelled}`
}

/**
 * The type a construction names — and therefore both its carrier and the
 * authority for its field order.
 *
 * A construction inside a declaration body always has an answer available, so
 * the emitter decides rather than deferring to the core's name-keyed index:
 *
 * 1. **The written qualifier**, when the author supplied one. It names the type
 *    directly; resolution has already rejected an unknown one (`bad-qualifier`).
 * 2. **The emitting declaration's own type** — a fold's carrier, a map's
 *    declaring type — when it declares the variant. The construction is written
 *    inside that type's body, so it belongs to that type; and once comb
 *    inheritance supplies inherited variants (`<:` is parsed and discarded
 *    today), "declares" includes the parent chain.
 * 3. **The single declarer**, when exactly one type declares the variant. No
 *    type's body has a claim, so the name alone is unambiguous and the core
 *    would resolve it identically.
 *
 * Anything else is **ambiguous at elaboration** and `undefined`: several types
 * declare the name, and none is the emitting declaration's carrier. Choosing the
 * first (or the last) would make the value's identity — and, for an omitted
 * `out:`, its inferred type — follow declaration order, which is the defect
 * named by `overview.md` §12.78. The author can say which they meant with the
 * qualified form (`List Nil`), whose core spelling the term grammar already has
 * (`lc.md` §2.2), so the caller can name that remedy instead of guessing.
 *
 * `constructionCarrier` overrides step 2 for the constructions an emission
 * *builds* rather than reads: a `map` rebuilds its result type, so its handler
 * bodies belong to that type even though the arms it destructures are the
 * declaring type's.
 */
function constructionOwner(
    construction: {
        readonly qualifier?: string
        readonly variant?: string
        readonly name?: string | Name
    },
    ctx: RenderCtx,
    constructionCarrier: DataType | undefined = ctx.constructionCarrier,
): DataType | undefined {
    const written = construction.variant ?? construction.name ?? ""
    const named = typeof written === "string" ? written : written.text
    if (construction.qualifier !== undefined) {
        const type = ctx.published.get(construction.qualifier)
        return type instanceof DataType ? type : undefined
    }
    // The emitting declaration's own type: a fold's carrier, a map's declaring one.
    const emitting = constructionCarrier ?? ctx.carrier
    if (emitting.findVariant(named) !== undefined) return emitting
    const declarers = [...ctx.published.values()].filter(
        (type): type is DataType =>
            type instanceof DataType && type.findVariant(named) !== undefined,
    )
    if (declarers.length === 1) return declarers[0]
    if (declarers.length > 1) {
        ctx.unresolvedConstructions.add(
            ambiguityMessage(named, declarers, emitting, constructionCarrier !== undefined),
        )
    }
    return undefined
}

/**
 * Why a construction has no derivable carrier, and what settles it.
 *
 * A **fold arm** names a variant of the type it folds, so the author can qualify
 * the construction (`List Nil`) and the ambiguity is theirs to resolve. A **map
 * transform** body constructs a value of a field's declared type, and no
 * qualifier can name it: the transform's own parameter stands for that field, so
 * the value it produces is the declaring type's, and the type that declares the
 * variant is not the one being rebuilt. Repeating the fold arm's remedy there
 * would send a map author after a spelling that does not exist in that position.
 */
function ambiguityMessage(
    named: string,
    declarers: readonly DataType[],
    emitting: DataType,
    rebuilt: boolean,
): string {
    const declared = `"${named}" is declared by ${declarers.map((t) => t.name).join(" and ")}, ` +
        `and none of them is "${emitting.name}"`
    return rebuilt
        ? `${declared} — a \`map\` transform produces a field's value, which belongs to ` +
            `"${emitting.name}", so the variant it constructs must be one that type declares`
        : `${declared} — a construction in this body must name the type it constructs, ` +
            `as in "${declarers[0]!.name} ${named}"`
}

/**
 * A construction's declared field order, as the core will emit it.
 *
 * The order is the **constructing type's** declaration order, so the owner
 * decided in `constructionOwner` is the only authority — one type answers both
 * which carrier the value belongs to and which slot each argument fills. A
 * second search for "any declarer" would reintroduce the transposition that
 * reading the two from different types allowed
 * (`overview.md` §12.81, `surface-grammar.md` §2.8).
 *
 * Resolution has already rejected an undeclared variant and a field set that is
 * not the declared one, so a miss here is a caller bug: elaboration invoked on
 * an unresolved program. The written order is the fallback rather than dropping
 * arguments.
 */
function declaredFieldOrder(
    variant: string,
    owner: DataType | undefined,
    construction: { readonly fields: readonly { readonly key: string }[] },
): readonly string[] {
    const declared = owner?.findVariant(variant)
    if (declared !== undefined) return declared.fields.map((f) => f.name)
    return construction.fields.map((f) => f.key)
}
