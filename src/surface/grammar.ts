/**
 * The Lapis surface grammar — an executable grammar producing the surface AST.
 *
 * **Admitted:** `data` (named variants, an in-body `fold`/`map`, and a
 * `satisfies:` conformance claim) and `protocol` (operation signatures with
 * optional `fold`/`map` defaults). Variant inheritance parses and resolves.
 *
 * **Declined, with no production:** `behavior`, `relation`, `query`, `io`. These
 * are not pending — each is short a *semantic* in the core, not a shape, so
 * admitting the production would only move the failure later
 * (`design-decisions.md` §"A declaration form exists only where a specification
 * and a semantic both do"). `relation`/`query` are carried partly by
 * auto-generated operations that are not decided to be `Ω` entries; `io`'s
 * transition function returns a record, which the calculus has no type for.
 *
 * **Also unimplemented:** pattern members.
 *
 * The `unfold`/`merge`/`scan` body items are implemented as productions and
 * resolve, and each of `merge` and `scan` elaborates; a data `unfold` does not,
 * because the core has no rule to emit into (`lc.md` §5.4's `T-Unfold-Data` is
 * written but `src/core/` has no implementation of it). It reports that gap rather
 * than emitting a definition the core cannot check.
 *
 * ## Concrete syntax
 *
 * ```
 * program        ::= declaration*
 * declaration    ::= dataDecl | protocolDecl
 *
 * dataDecl       ::= "data" pascalIdent ( "<:" ␣ pascalIdent )? ⏎ dataBody
 * dataBody       ::= ␣(4) dataBodyItem+
 * dataBodyItem   ::= variantDecl | foldDecl | mapDecl | satisfiesClause
 *
 * satisfiesClause ::= "satisfies" ":" ␣ pascalIdent
 *
 * protocolDecl   ::= "protocol" pascalIdent ( "<:" ␣ pascalIdent )? ⏎ protocolBody
 * protocolBody   ::= ␣(4) protocolMember+
 * protocolMember ::= protocolKind ␣ operationName specRecord defaultBody?
 * protocolKind   ::= "fold" | "map"
 * defaultBody    ::= defaultClauses? ⏎ ␣(8) expr
 *
 *   (* `unfold`/`merge`/`scan` members are absent: no `data` body can declare
 *      one, so a member of that kind would be an obligation nothing discharges. *)
 *
 * variantDecl    ::= pascalIdent ( ␣ ident ":" ␣ typeExpr )*   (* fields, in declaration order *)
 * fieldDecl      ::= ident ":" ␣ typeExpr
 *
 * foldDecl       ::= "fold" ␣ operationName specRecord? ⏎ foldBody
 * foldBody       ::= contractBlock? caseArmBlock
 * caseArmBlock   ::= ␣(8) caseArm ( trivia caseArm )*
 * caseArm        ::= armHead "->" armBody
 * armHead        ::= pascalIdent binder* | "_" binder*
 * binder         ::= ␣ ":" name | ␣ "_"                    (* `_` is a token, not a name *)
 * name           ::= ident | keyword                     (* a head may spell a keyword *)
 * armBody        ::= expr | ⏎ ␣(12) expr
 *                  (* a construction's pairs may each begin a line at ␣(12) *)
 *
 * mapDecl        ::= "map" ident specRecord? ⏎ mapBody
 * mapBody        ::= contractBlock? transformBlock
 * transformBlock ::= ␣(8) fieldTransform ( trivia fieldTransform )*
 * fieldTransform ::= ident ␣ ":" name "->" ␣ expr
 *
 * contractBlock  ::= ␣(8) contractClause ( trivia contractClause )* gap
 * contractClause ::= clauseKind ␣ clauseSlot* ␣ "->" ␣ armBody
 * clauseSlot     ::= ":" name | "_"
 * clauseKind     ::= "demands" | "ensures" | "invariant" | "rescue"
 * gap            ::= ( blank line | comment-only line )+
 *
 * specRecord     ::= "<" ( specEntry ( "," ␣ specEntry )* )? ">"
 * specEntry      ::= "in"  ":" ␣ typeExpr
 *                  | "out" ":" ␣ typeExpr
 *                  | "para" | "histo" | "aux"            (* bare flags *)
 *                  | "aux" ":" ␣ "#" ident
 *                  | ident ":" ␣ expr                    (* e.g. properties; unvalidated *)
 *
 * typeExpr       ::= atomType
 * atomType       ::= "(" typeExpr ")"
 *                  | pascalIdent                          (* a declared type *)
 *                  | "Family" | "Self" | "Any" | "Nothing"
 *
 * expr           ::= keywordExpr
 * keywordExpr    ::= binaryExpr ( ␣ keywordPart )+
 *                  | binaryExpr
 * keywordPart    ::= ident ":" ␣ expr
 * binaryExpr     ::= binaryExpr ␣ binaryOp ␣ unaryExpr
 *                  | unaryExpr
 * binaryOp       ::= symbolicOp | ident
 * unaryExpr      ::= unaryExpr ␣ ident                   (* unary send *)
 *                  | primary
 * primary        ::= literal
 *                  | "(" expr ")"
 *                  | reference
 *                  | "nil" | "true" | "false"
 *                  | construction | variantRef
 *                  | ident                              (* operation reference *)
 *
 * construction   ::= pascalIdent ( ␣ ident ":" ␣ expr )+
 * variantRef     ::= pascalIdent
 * reference      ::= "self" | "Family" | "Self"
 *                  | "old" ident | "prev" ident | "aux" ident
 *
 * literal        ::= patternLiteral | stringLiteral | charLiteral
 * stringLiteral  ::= '"' .* '"'                          (* no escapes beyond \" *)
 * charLiteral    ::= "'" . "'"
 *
 * ident          ::= alphaLower alnum*                  (* excludes keywords *)
 * pascalIdent    ::= alphaUpper alnum*                  (* excludes Family, Self *)
 * symbolicOp     ::= ( "+" | "-" | "*" | "/" | "<" | ">" | "=" | "!" | "?" | "&"
 *                    | "|" | "," | "." )+
 * comment        ::= opener content* closer      (* one level; metasyntax *)
 * content        ::= [^*] | star-not-before-slash (* first closer ends it *)
 * hws            ::= " "*        hws1 ::= " "+       (* spaces only — never tabs *)
 * ```
 *
 * ## Layout (§7)
 *
 * L1: a block's contents sit at exactly the introducing line's column + 4.
 * L2: a newline separates body lines; blank lines and comments are eaten
 * between them.
 *
 *            0  declaration          8  fold item / arm
 *            4  declaration body    12  multi-line arm body
 *                                   12  a construction's pairs
 *
 * The column is a `@rule` *parameter* (`item(column)`), not a pre-pass: the
 * engine memoizes one slot per column, which is its documented answer for
 * context-sensitive grammars. `layout.ts` supplies the newline-excluding
 * `hws`/`hws1`, since the engine's `ws` family matches newlines too.
 *
 * ## Three structural decisions
 *
 * 1. **No application production.** There is no `expr expr` and no `value:`
 *    suffix. Application is a *core* rule: a send to a function-typed receiver
 *    applies it. The surface can never produce such a receiver — `atomType`
 *    has no function-type form — so the rule is reached by elaboration only.
 * 2. **Rejection is the production path's job.** A failed `@requires` yields
 *    `undefined` in the forest, which is not a rejection. Premises are checked
 *    inline; a failed branch yields `empty()`.
 * 3. **Greedy keyword collection.** When `key: arg` pairs follow an expression
 *    they all belong to one send — never nested. So a construction absorbs the
 *    pairs after it, and a nested construction must be parenthesized.
 */

import {
    char,
    empty,
    epsilon,
    Grammar,
    literal,
    or,
    type Parser,
    rule,
    seq,
} from "@lapis-lang/lang-forma"

import type {
    ArmHead,
    AtomType,
    Binding,
    CaseArm,
    ContractClause,
    DataBodyItem,
    DataDecl,
    Declaration,
    Expr,
    FieldDecl,
    FieldTransform,
    FoldDecl,
    KeyArg,
    MapDecl,
    MergeDecl,
    Primary,
    ProtocolDecl,
    ProtocolMember,
    SatisfiesClause,
    ScanDecl,
    SpecEntry,
    SpecRecord,
    SurfaceProgram,
    UnfoldArm,
    UnfoldDecl,
    VariantDecl,
} from "./ast.ts"
import { authorName, machineName } from "./ast.ts"
import {
    charLiteral,
    HEAD_KEYWORDS,
    ident,
    keyword,
    metaMarker,
    pascalIdent,
    patternLiteral,
    stringLiteral,
    SURFACE_KEYWORDS,
    symbolicOp,
    underscore,
} from "./lexemes.ts"

import {
    ARM_BODY_COLUMN,
    ARM_COLUMN,
    type ConstructionContinuation,
    DECL_BODY_COLUMN,
    gap,
    hws,
    hws1,
    lineEnd,
    spaces,
    trivia,
} from "./layout.ts"

import { BUILTIN_TYPE_NAMES } from "./resolve.ts"
import { isRefSpecKey, isTermSpecKey, SHAPE_SPEC_KEYS } from "./spec_keys.ts"

/** The shape: every production's parse-tree type. */
export interface SurfaceShape {
    [k: string]: unknown
    program: SurfaceProgram
    declaration: Declaration
    expr: Expr
    primary: Primary
    atomType: AtomType
    specRecord: SpecRecord
}

/**
 * The abstract surface grammar: productions plus abstract semantic actions.
 *
 * A concrete subclass chooses the representation and the actions. Only one is
 * needed today — `SurfaceParse`, which builds the AST — but keeping the actions
 * abstract means a trace or diagnostic interpretation needs no new productions.
 */
export abstract class AbstractSurface<S extends SurfaceShape> extends Grammar<S> {
    // ── Abstract semantic actions ────────────────────────────────────────────

    /** Assemble a program from its declarations (§4). */
    protected abstract program(declarations: Declaration[]): S["program"]

    /** Assemble a `data` declaration (§4.1). */
    protected abstract dataDecl(
        name: string,
        parent: string | undefined,
        items: DataBodyItem[],
    ): S["declaration"]

    /** Assemble a variant declaration (§4.1). */
    protected abstract variantDecl(name: string, fields: FieldDecl[]): VariantDecl

    /** Assemble a `fold` declaration (§5.1). */
    protected abstract foldDecl(
        name: string,
        spec: SpecRecord | undefined,
        contractClauses: ContractClause[],
        arms: CaseArm[],
    ): FoldDecl

    /** Assemble a `map` declaration (§5.3). */
    protected abstract mapDecl(
        name: string,
        spec: SpecRecord | undefined,
        contractClauses: ContractClause[],
        transforms: FieldTransform[],
    ): MapDecl

    protected abstract unfoldDecl(
        name: string,
        spec: SpecRecord | undefined,
        contractClauses: ContractClause[],
        arms: UnfoldArm[],
    ): UnfoldDecl

    protected abstract mergeDecl(name: string, stages: readonly string[]): MergeDecl

    protected abstract scanDecl(name: string, target: string): ScanDecl

    /** Assemble a `protocol` declaration (`surface-grammar.md` §4.6). */
    protected abstract protocolDecl(
        name: string,
        parents: readonly string[],
        members: ProtocolMember[],
    ): ProtocolDecl

    /** Assemble one protocol member: a kind keyword, its spec, and its default. */
    protected abstract protocolMember(
        operation: ProtocolMember["operation"],
        name: string,
        spec: SpecRecord,
        contractClauses: ContractClause[],
        body: Expr | undefined,
    ): ProtocolMember

    /** Assemble a `satisfies:` body item (`surface-grammar.md` §4.1). */
    protected abstract satisfiesClause(protocol: string): SatisfiesClause

    /** Assemble a message chain from a receiver and its messages (§3.3). */
    protected abstract call(
        receiver: Primary,
        parts: KeyArg[],
        messages: string[],
    ): Expr

    /** Assemble a binary call (§3.1). */
    protected abstract binOp(op: string, lhs: Expr, rhs: Expr): Expr

    // ── Shared productions ───────────────────────────────────────────────────

    /**
     * A name where the grammar also admits a keyword.
     *
     * `ident` excludes keywords, but some positions legitimately spell one as a
     * name: a spec's keys include `in`/`aux`.
     */
    @rule
    protected nameOrKeyword(): Parser<string> {
        return or(
            ident,
            or(...SURFACE_KEYWORDS.map((word) => keyword(word))),
        )
    }

    /**
     * A name a **head** may write: `ident`, or a keyword a body could read.
     *
     * Narrower than `nameOrKeyword`, and deliberately so. A head binds a value a
     * body is meant to use, so the only keywords worth admitting are the ones a
     * term can spell at all — `self`, `in`, `old`, `prev`, `aux`, `Family`,
     * `Self` (the `reference` production, §2.3). Each of those is then rejected
     * at the name by `reserved-binding-name`, which is a better diagnostic than
     * a parse failure, so they must parse.
     *
     * Every other keyword is a parse error here, because nothing could read what
     * it bound: `X :data` would name a value inexpressible in the body, and
     * admitting it would be silent permissiveness — the binder would bind
     * nothing usable and no pass would say so.
     */
    @rule
    protected binderName(): Parser<string> {
        return or(
            ident,
            or(...HEAD_KEYWORDS.map((word) => keyword(word))),
        )
    }

    // ── Program and declarations (§4) ────────────────────────────────────────

    /** `program ::= declaration*` — declarations only, no expression statements. */
    @rule
    protected programProd(): Parser<S["program"]> {
        return seq(
            trivia,
            this.declarationProd(),
            seq(trivia, this.declarationProd()).map(([, d]) => d as Declaration).many(),
            trivia,
        ).map(([, first, rest]) =>
            this.program([first, ...(rest as Declaration[])] as Declaration[])
        )
    }

    /** `declaration ::= dataDecl | protocolDecl` (`surface-grammar.md` §4). */
    @rule
    protected declarationProd(): Parser<S["declaration"]> {
        return or<S["declaration"]>(
            this.protocolDeclProd(),
            this.dataDeclProd(),
        )
    }

    /**
     * A declaration's name position.
     *
     * Admits `Family`/`Self`, which `pascalIdent` excludes: a declaration that
     * *takes* a reserved name must parse, so resolution can report it with a
     * remedy. A parse failure would give the author no reason.
     */
    @rule
    protected declarationName(): Parser<string> {
        return or(pascalIdent, keyword("Family"), keyword("Self"))
    }

    /** `dataDecl ::= "data" pascalIdent ( "<:" ␣ pascalIdent )? ⏎ dataBody`, body at 4. */
    @rule
    protected dataDeclProd(): Parser<S["declaration"]> {
        return seq(
            keyword("data"),
            hws1,
            this.declarationName(),
            this.parentClause(),
            lineEnd,
            this.body(DECL_BODY_COLUMN, (c) => this.dataBodyItem(c)),
        ).map(([, , name, parent, , items]) =>
            this.dataDecl(name as string, parent as string | undefined, items as DataBodyItem[])
        )
    }

    /**
     * The optional `<: Parent` clause (`surface-grammar.md` §4.1). One parent only —
     * a data type's variant set is a chain's union, so a second parent would have
     * to say which chain a constructor belongs to
     * (`design-decisions.md` §"A protocol's parents are a set; a data type's is a
     * link").
     */
    private parentClause(): Parser<string | undefined> {
        return seq(hws, literal("<:"), hws1, pascalIdent)
            .map(([, , , parent]) => parent as string)
            .opt()
            .map((p) => p ?? undefined)
    }

    /**
     * The optional `<: A, B, …` clause a **protocol** head admits
     * (`surface-grammar.md` §4.6).
     *
     * A protocol's obligation set is a union of obligations, so two parents ask for
     * one thing rather than conflicting over which chain a constructor belongs to
     * (`design-decisions.md` §"A protocol's parents are a set; a data type's is a
     * link"). The comma's `hws` is *inside* the repeated group and absent from the
     * first item, so `A, B` and `A ,B` each have exactly one derivation.
     */
    private protocolParentClause(): Parser<readonly string[] | undefined> {
        return seq(
            hws,
            literal("<:"),
            hws1,
            pascalIdent,
            seq(hws, literal(","), hws, pascalIdent).many(),
        )
            .map(([, , , first, rest]) => [
                first as string,
                ...(rest as unknown[][]).map(([, , , parent]) => parent as string),
            ])
            .opt()
            .map((parents) => parents ?? undefined)
    }

    /**
     * ```
     * protocolDecl ::= "protocol" pascalIdent ( "<:" ␣ pascalIdent ( "," ␣ pascalIdent )* )? ⏎ protocolBody
     * ```
     * body at 4 (`surface-grammar.md` §4.6).
     *
     * A protocol is the one declaration whose members are signatures rather than
     * definitions: it declares no variants, so nothing here can recurse and no
     * member body is an arm list. Its head is also the one that admits more than one
     * parent.
     */
    @rule
    protected protocolDeclProd(): Parser<S["declaration"]> {
        return seq(
            keyword("protocol"),
            hws1,
            this.declarationName(),
            this.protocolParentClause(),
            lineEnd,
            this.body(DECL_BODY_COLUMN, (c) => this.protocolMemberProd(c)),
        ).map(([, , name, parents, , members]) =>
            this.protocolDecl(
                name as string,
                (parents as string[] | undefined) ?? [],
                members as ProtocolMember[],
            )
        )
    }

    /**
     * ```
     * protocolMember ::= protocolKind ␣ operationName specRecord defaultBody?
     * protocolKind   ::= "fold" | "map"
     * defaultBody    ::= defaultClauses? ⏎ ␣(8) expr
     * defaultClauses ::= ␣(8) contractClause ( trivia contractClause )* gap
     * ```
     *
     * The spec record is **required**: it is the member's type, and a signature
     * without one says nothing a conformer could provide.
     *
     * `unfold`, `merge` and `scan` are absent because a member is an obligation on
     * every conforming type and no `data` body can declare any of the three; a kind
     * that nothing could discharge is not a form this version offers
     * (`surface-grammar.md` §4.6). A `fold`/`map` member is reached through an
     * instance, so its name is an `operationName` — the same rule a `data`
     * body's `fold`/`map` follows.
     *
     * A default is a single indented expression **preceded by an optional contract
     * block**, because a protocol cannot see its conformers' variants: it has no
     * arm head to dispatch on, so it composes operations over `self` instead
     * (`elaboration.md` §3.3). The clause block and the body are separated by
     * `gap`, the same two-block shape a `fold` uses.
     */
    @rule
    protected protocolMemberProd(column: number): Parser<ProtocolMember> {
        const shaped = (operation: ProtocolMember["operation"]) =>
            seq(
                spaces(column),
                keyword(operation),
                hws1,
                this.instanceNameProd(),
                hws,
                this.specRecordProd(),
                this.memberDefault(ARM_COLUMN).opt(),
            )
                .map(([, , , name, , spec, body]) =>
                    this.protocolMember(
                        operation,
                        name as string,
                        spec as SpecRecord,
                        (body as { clauses: ContractClause[] } | undefined)?.clauses ?? [],
                        (body as { item: Expr } | undefined)?.item,
                    )
                )

        return or<ProtocolMember>(shaped("fold"), shaped("map"))
    }

    /**
     * A member's default: an optional contract block, a separating gap, then one
     * expression.
     *
     * Both alternatives begin with the member line's `lineEnd`, because a default
     * always starts on a line below the member. A member with no default consumes
     * nothing beyond its own line.
     *
     * The two are disjoint on what begins the next line: a clause kind is a
     * lowercase keyword and a body is an expression. The clause form is tried
     * first because it is the longer one — an expression never begins at the
     * clause column with a clause keyword followed by `@`.
     */
    private memberDefault(
        column: number,
    ): Parser<{ clauses: ContractClause[]; item: Expr }> {
        return or(
            seq(
                lineEnd,
                this.body(column, (c) => this.contractClauseProd(c)),
                gap,
                seq(spaces(column), this.exprProd(), lineEnd).map(([, e]) => e as Expr),
            ).map(([, clauses, , item]) => ({ clauses: clauses as ContractClause[], item })),
            seq(lineEnd, spaces(column), this.exprProd(), lineEnd).map(
                ([, , e]) => ({ clauses: [] as ContractClause[], item: e as Expr }),
            ),
        )
    }

    /**
     * A block: items at exactly `column`, interleaved with trivia.
     *
     * Each item consumes its own line end, so a dedent ends the block rather
     * than being absorbed. The column is a parameter, so a misplaced item fails
     * the branch instead of being silently accepted.
     */
    @rule
    protected body<T>(column: number, item: (column: number) => Parser<T>): Parser<T[]> {
        return this.block(column, item, trivia)
    }

    /**
     * Items at exactly `column`, with no leading trivia.
     *
     * The leading trivia of a `body` is the same production a `gap` consumes, so
     * a block that follows a gap must not claim it again: with both able to, one
     * run of blank lines splits n ways and every enclosing forest doubles
     * (`surface-grammar.md` §2.7 records the same doubling for a line's trailing
     * spaces). `operationBody` uses this for the block after the gap.
     */
    protected items<T>(column: number, item: (column: number) => Parser<T>): Parser<T[]> {
        return this.block(column, item, epsilon(""))
    }

    private block<T>(
        column: number,
        item: (column: number) => Parser<T>,
        lead: Parser<string>,
    ): Parser<T[]> {
        return seq(
            lead,
            item(column),
            seq(trivia, item(column)).map(([, i]) => i).many(),
        ).map(([, first, rest]) => [first, ...(rest as T[])])
    }

    /**
     * An operation body: an optional contract block, then the arms or
     * transforms it governs.
     *
     * The two blocks are separated by `gap`, so the contract set is visibly a
     * property of the declaration rather than of the item beneath it
     * (`surface-grammar.md` §4.3). A declaration with no clauses is unchanged:
     * the second alternative is exactly `body`'s shape with no clauses.
     *
     * The block after the gap takes no leading trivia, because `gap` has already
     * consumed the whole break. The alternatives are disjoint on the first item,
     * because a clause kind is a lowercase keyword while an arm head is a
     * `pascalIdent` and a transform's key is an `ident`.
     */
    protected operationBody<C, I>(
        column: number,
        clause: (column: number) => Parser<C>,
        item: (column: number) => Parser<I>,
    ): Parser<{ clauses: C[]; items: I[] }> {
        return or<{ clauses: C[]; items: I[] }>(
            seq(
                this.body(column, clause),
                gap,
                this.items(column, item),
            ).map(([clauses, , items]) => ({
                clauses: clauses as C[],
                items: items as I[],
            })),
            this.body(column, item).map((items) => ({ clauses: [], items })),
        )
    }

    /** `dataBodyItem ::= variantDecl | foldDecl | mapDecl | mergeDecl | scanDecl | satisfiesClause` (`surface-grammar.md` §4.1). */
    @rule
    protected dataBodyItem(column: number): Parser<DataBodyItem> {
        return or<DataBodyItem>(
            this.mergeDeclProd(column),
            this.scanDeclProd(column),
            this.unfoldDeclProd(column),
            this.mapDeclProd(column),
            this.foldDeclProd(column),
            this.satisfiesClauseProd(column),
            this.variantDeclProd(column),
        )
    }

    /**
     * `mergeDecl ::= "merge" ␣ operationName ␣ "<" ␣ stage ( "," ␣ stage )* ␣ ">"`
     * (`surface-grammar.md` §4.5).
     *
     * A merge has no body: its stages are the whole declaration, applied in the
     * order written. The name is an `operationName` rather than a bare `ident`
     * because a hylomorphic merge (one whose **first** stage is an `unfold`)
     * takes a seed and is therefore a **static constructor**, spelled
     * PascalCase, while a merge of folds and maps is reached through an instance
     * and spelled camelCase. The case is load-bearing, not cosmetic, so the
     * production admits both and resolution decides which applies.
     *
     * The separator's optional space belongs to the repeated group, so every
     * comma spelling has exactly one derivation — the rule `surface-grammar.md`
     * §4.6 states for a protocol's parent list, applied here to the same shape.
     */
    @rule
    protected mergeDeclProd(column: number): Parser<MergeDecl> {
        return seq(
            spaces(column),
            keyword("merge"),
            hws1,
            this.mergeNameProd(),
            hws,
            char("<"),
            hws,
            this.mergeStageProd(),
            seq(hws, char(","), hws, this.mergeStageProd()).many(),
            hws,
            char(">"),
            lineEnd,
        ).map(([, , , name, , , , first, rest]) =>
            this.mergeDecl(name as string, [
                first as string,
                ...(rest as Array<readonly [string, string, string, string]>).map(
                    (entry) => entry[3],
                ),
            ])
        )
    }

    /**
     * A merge's name is an `operationName` or a `pascalIdent`.
     *
     * The case is carried by the declaration because it follows from the
     * stages, which the name is parsed before: a merge whose **first** stage is
     * an `unfold` takes a seed and is a static constructor (PascalCase), while
     * one over folds and maps is reached through an instance (camelCase).
     * Resolution checks the case against the stages; the grammar admits both
     * spellings so the mistake is reported rather than being a parse failure
     * with no remedy (`surface-grammar.md` §4.5).
     */
    private mergeNameProd(): Parser<string> {
        return or(this.operationNameProd(), pascalIdent)
    }

    /**
     * `stage ::= "#" operationName` — a reference to a declared operation.
     *
     * `pascalIdent` is admitted for the same reason `mergeNameProd` admits it: an
     * unfold stage is declared PascalCase (`#Range`), so a composition whose first
     * stage is one would otherwise be unspellable — and the whole point of a merge
     * is to fuse an unfold with a fold (`overview.md:599`'s `merge Total <#From,
     * #sum>`). Admitting both casings keeps the mistake a resolver diagnostic
     * (`unknown-operation`) rather than a parse failure with no remedy.
     */
    private mergeStageProd(): Parser<string> {
        return seq(char("#"), or(this.operationNameProd(), pascalIdent)).map(
            ([, op]) => op as string,
        )
    }

    /**
     * `scanDecl ::= "scan" ␣ ident ␣ "<" ␣ "#" operationName ␣ ">"`
     * (`surface-grammar.md` §4.6).
     *
     * One target, not a list: a scan says which fold to apply at every subterm,
     * and a set of targets would produce a set of result sequences from one
     * receiver. The name is a camelCase `ident` because a scan is reached
     * through an instance — it takes the receiver and nothing else.
     */
    @rule
    protected scanDeclProd(column: number): Parser<ScanDecl> {
        return seq(
            spaces(column),
            keyword("scan"),
            hws1,
            this.instanceNameProd(),
            hws,
            char("<"),
            hws,
            char("#"),
            this.operationNameProd(),
            hws,
            char(">"),
            lineEnd,
        ).map(([, , , name, , , , , target]) => this.scanDecl(name as string, target as string))
    }

    /**
     * `satisfiesClause ::= "satisfies" ":" ␣ pascalIdent` (`surface-grammar.md` §4.1).
     *
     * A conformance claim is a typing fact, not a value, so it emits no operation
     * and no constructor (`elaboration.md` §3.7). The colon is tight against the
     * keyword the way a spec key's is, and the name is a `pascalIdent` because a
     * protocol is a type-shaped declaration.
     */
    @rule
    protected satisfiesClauseProd(column: number): Parser<SatisfiesClause> {
        return seq(
            spaces(column),
            keyword("satisfies"),
            char(":"),
            hws,
            pascalIdent,
            lineEnd,
        ).map(([, , , , protocol]) => this.satisfiesClause(protocol as string))
    }

    /**
     * `variantDecl ::= pascalIdent ( ␣ ident ":" ␣ typeExpr )*` (§4.1).
     *
     * Fields are positional in declaration order; the surface spells them by
     * name.
     */
    @rule
    protected variantDeclProd(column: number): Parser<VariantDecl> {
        return seq(
            spaces(column),
            pascalIdent,
            this.fieldDecls(),
            lineEnd,
        ).map(([, name, fields]) => this.variantDecl(name as string, fields as FieldDecl[]))
    }

    /** The zero-or-more `name: Type` fields of a variant declaration. */
    private fieldDecls(): Parser<FieldDecl[]> {
        return seq(hws1, ident, hws, char(":"), hws, this.atomTypeProd())
            .map(([, name, , , , type]) => ({ name: name as string, type }))
            .many()
    }

    // ── Fold declarations (§5.1) ─────────────────────────────────────────────

    /**
     * ```
     * foldDecl ::= "fold" ␣ operationName specRecord? ⏎ foldBody
     * foldBody ::= ␣(8) foldItem+
     * operationName ::= ident | symbolicOp
     * ```
     *
     * The name may be symbolic (`fold + <out: Self>`): `+` is the operation's
     * own name, not an alias of a named twin (`surface-syntax.md` §2.1). The
     * two alternatives are lexically disjoint — `ident` admits letters and `_`,
     * `symbolicOp` admits only operator characters — so no ordering or
     * lookahead is needed. The mandatory space after `fold` is what separates
     * the name from the spec record's `<`.
     */
    @rule
    protected foldDeclProd(column: number): Parser<FoldDecl> {
        return seq(
            spaces(column),
            keyword("fold"),
            hws1,
            this.instanceNameProd(),
            hws,
            this.specRecordProd().opt(),
            lineEnd,
            this.operationBody(
                ARM_COLUMN,
                (c) => this.contractClauseProd(c),
                (c) => this.caseArmProd(c),
            ),
        ).map(([, , , name, , spec, , body]) =>
            this.foldDecl(
                name as string,
                spec as SpecRecord | undefined,
                body.clauses,
                body.items,
            )
        )
    }

    /**
     * `unfoldDecl ::= "unfold" ␣ operationName specRecord? ⏎ unfoldBody`
     * (`surface-grammar.md` §4.9).
     *
     * A data unfold builds a value from a seed, so its arms are variant-keyed and
     * each carries a **guard** and a **payload**: the guard decides whether the
     * seed produces that variant, the payload supplies the variant's fields and
     * the next seed for each recursive one (`lc.md` §5.4's `T-Unfold, data`).
     *
     * The name is an `operationName` and the item shares the `dataBodyItem`
     * alternation with `fold`, so the two are distinguished by their keyword
     * before anything else is read.
     */
    @rule
    protected unfoldDeclProd(column: number): Parser<UnfoldDecl> {
        return seq(
            spaces(column),
            keyword("unfold"),
            hws1,
            this.unfoldNameProd(),
            hws,
            this.specRecordProd().opt(),
            lineEnd,
            this.operationBody(
                ARM_COLUMN,
                (c) => this.contractClauseProd(c),
                (c) => this.unfoldArmProd(c),
            ),
        ).map(([, , , name, , spec, , body]) =>
            this.unfoldDecl(
                name as string,
                spec as SpecRecord | undefined,
                body.clauses,
                body.items,
            )
        )
    }

    /**
     * An unfold's declared name, admitted in either casing so the resolver can
     * reject the wrong one **with a remedy**.
     *
     * A `fold`/`map`/`merge` is *sent* to a value that already exists, so its name
     * is the camelCase of a message. An unfold takes a seed and **builds** its
     * result, so it is reached as a construction and named the way a type is — the
     * same construction/instance split `merge`'s `operation-case` draws for a
     * stage-0 unfold (`overview.md` §12.134).
     *
     * The grammar deliberately admits `ident` too. Rejecting `unfold range` at the
     * lexeme produces `forest=0` and no diagnostic, which is the silent failure this
     * codebase treats as a defect class; accepting it here and reporting
     * `operation-case` with the corrected spelling is what `merge` already does, and
     * the two must agree about a rule they share.
     */
    @rule
    protected unfoldNameProd(): Parser<string> {
        return pascalIdent
    }

    /**
     * `unfoldArm ::= armHead "->" expr` (`surface-grammar.md` §4.9).
     *
     * The head names a variant of the **seed** type and the body is the payload
     * for that seed. There is no guard: a guard is an arbitrary `Bool`, so the
     * premise "some guard holds for every seed" could not be checked at compile
     * time, and a declaration that stranded a seed would be accepted here and fail
     * at run time. Keying on the seed's own variants makes the premise a finite
     * set comparison instead.
     */
    @rule
    protected unfoldArmProd(column: number): Parser<UnfoldArm> {
        return seq(
            spaces(column),
            this.armHeadProd(),
            hws,
            literal("->"),
            hws,
            this.exprProd(),
            lineEnd,
        ).map(([, head, , , , payload]) => ({
            head: head as ArmHead,
            payload: payload as Expr,
        }))
    }

    /**
     * `operationName ::= ident | symbolicOp` (`surface-grammar.md` §2.3) — the
     * declared name.
     */
    @rule
    protected operationNameProd(): Parser<string> {
        return or(ident, symbolicOp)
    }

    /**
     * The name of a **camelCase-only** declaration: `fold`, `map`, `scan`, and a
     * protocol member.
     *
     * These are *instance members* — sent to a value that already exists — so
     * their names are camelCase (`surface-grammar.md` §2.3), and here the rule is
     * the grammar's: `fold Size` is `forest=0`.
     *
     * **That is the opposite of what `mergeNameProd` and `mergeStageProd` do, and
     * the asymmetry is deliberate.** Those admit both casings so a wrong one is a
     * resolver diagnostic naming the remedy. Here the two spellings denote
     * different declarations rather than one declaration written wrongly — a
     * PascalCase head is how an `unfold` is introduced (`unfoldNameProd`) — so
     * there is no "you meant this other casing of the same thing" to say. The
     * cost is real: the failure carries no message, and a reader who wrote
     * `fold Size` sees only that their declaration did not parse. `overview.md`
     * §12.158 records the trade-off rather than leaving it to be rediscovered.
     */
    @rule
    protected instanceNameProd(): Parser<string> {
        return or(ident, symbolicOp)
    }

    /**
     * A map is **field-keyed**, not variant-keyed: each transform names a field
     * and binds its own parameter, so only the named fields change. Recursion
     * through `Family` descends automatically — that is what makes it a map
     * rather than a fold that happens to rebuild, and what makes it fusible.
     */
    @rule
    protected mapDeclProd(column: number): Parser<MapDecl> {
        return seq(
            spaces(column),
            keyword("map"),
            hws1,
            ident,
            hws,
            this.specRecordProd().opt(),
            lineEnd,
            this.operationBody(
                ARM_COLUMN,
                (c) => this.contractClauseProd(c),
                (c) => this.fieldTransformProd(c),
            ),
        ).map(([, , , name, , spec, , body]) =>
            this.mapDecl(
                name as string,
                spec as SpecRecord | undefined,
                body.clauses,
                body.items,
            )
        )
    }

    /**
     * `fieldTransform ::= ident ␣ ":" name "->" ␣ expr` — the field's value binds
     * to the marked name.
     */
    @rule
    protected fieldTransformProd(column: number): Parser<FieldTransform> {
        return seq(
            spaces(column),
            ident,
            hws1,
            char(":"),
            this.binderName(),
            hws,
            literal("->"),
            this.armBody(),
            lineEnd,
        ).map(([, field, , , param, , , body]) => ({
            field: field as string,
            param: param as string,
            body: body as Expr,
        }))
    }

    /**
     * `contractClause ::= clauseKind ␣ clauseSlot* ␣ "->" ␣ armBody`
     * (`surface-grammar.md` §4.3).
     *
     * The arrow is the same one a case arm uses, so a clause and an arm read
     * alike. The head is a list of names the machinery supplies — the
     * bindable-name set per kind is a resolution rule, not a parse rule — and it
     * may be empty, which the arrow itself separates from the body.
     *
     * A clause cannot be confused with the items around it: a clause kind is a
     * lowercase keyword while an arm head is a `pascalIdent` and a transform's
     * key is an `ident`, so the alternatives are disjoint on their first token.
     */
    @rule
    protected contractClauseProd(column: number): Parser<ContractClause> {
        return seq(
            spaces(column),
            or(
                keyword("demands").map(() => "demands" as const),
                keyword("ensures").map(() => "ensures" as const),
                keyword("rescue").map(() => "rescue" as const),
            ),
            // The head is a `(hws1 slot)*` run, which is exactly what
            // `bindings()` is, and it may be empty — the arrow's own `hws`
            // supplies the space in that case. No `hws1` is written here:
            // `bindings()` already carries one per slot, and adding another
            // would let a single run of spaces split between the two.
            this.clauseSlots(),
            hws,
            literal("->"),
            // A clause body is the one body in which a slot name is in scope, so
            // it is the one body where a bare `old` must be readable.
            this.armBody(true),
            // A clause owns its line terminator, exactly as an arm and a
            // transform do. Without it the `gap` that follows would read this
            // clause's own newline as the break, and a body with no blank line
            // would parse as though it had one.
            lineEnd,
        ).map(([, kind, bindings, , , body]) => ({
            kind: kind as ContractClause["kind"],
            bindings: bindings as Binding[],
            body: body as Expr,
        }))
    }

    /**
     * A clause's parameter list — **the same production an arm head uses**.
     *
     * A head is a binder list, so juxtaposition in it never means a send
     * (`surface-grammar.md` §2.2.1): every slot carries the `:` marker, and `_`
     * discards one. `ensures :self :old :result -> …` therefore reads as a head
     * for exactly the reason `M :a :b -> …` does, and no slot's spelling can
     * collide with a keyword in the body — `:old` binds the name, and `old` in
     * the body is then an ordinary name in scope.
     *
     * The separator is `hws1`, not `hws`: an empty-matching separator inside a
     * repetition makes the segmentation ambiguous (n names, hundreds of
     * derivations, one list). `bindings()` already uses `hws1`, which is why the
     * two heads can share it.
     */
    private clauseSlots(): Parser<Binding[]> {
        return this.bindings()
    }

    /** `caseArm ::= armHead "->" armBody` */
    @rule
    protected caseArmProd(column: number): Parser<CaseArm> {
        return seq(
            spaces(column),
            this.armHeadProd(),
            hws,
            literal("->"),
            this.armBody(),
            lineEnd,
        ).map(([, head, , , body]) => ({
            head: head as ArmHead,
            body: body as Expr,
        }))
    }

    /** A variant name with its bindings, or the wildcard `_`. */
    @rule
    protected armHeadProd(): Parser<ArmHead> {
        return or(
            seq(pascalIdent, this.bindings()).map(([variant, bindings]) => ({
                variant: variant as string,
                bindings: bindings as Binding[],
            })),
            seq(underscore, this.bindings()).map(([, bindings]) => ({
                bindings: bindings as Binding[],
            })),
        )
    }

    /**
     * The binders an arm head carries, each preceded by horizontal space.
     *
     * A binder is the marker `:` with a name the author chose, or the discard
     * `_`, which introduces no name. The marker is what says the name is the
     * author's rather than the declaration's, so a head never reads as a
     * construction's selector while behaving positionally.
     *
     * The two alternatives are disjoint on their first character — `:` is not an
     * identifier start and `_` is no identifier either — so no input is reachable
     * by both branches.
     */
    private bindings(): Parser<Binding[]> {
        // `:name` is the **shorthand**: the name IS the field's, so the label is
        // the name. An arm head is label-keyed (`surface-grammar.md` §4.1), which
        // is what makes a head's order carry no meaning.
        const shorthand = (name: string): Binding => ({
            name: authorName(name),
            label: name,
        })
        return or(
            seq(hws1, char(":"), this.binderName()).map(([, , name]) => shorthand(name as string)),
            // `label: name` — the label selects field `label` and `name` is what
            // the body reads. One colon separates two different things, so this
            // is the spelling for a rename and there is no second marker to
            // spell (`distance: d`, never `distance: :d`).
            seq(hws1, ident, char(":"), hws, this.binderName()).map(([, label, , , name]) =>
                ({
                    name: authorName(name as string),
                    label: label as string,
                }) as Binding
            ),
            // `label: _` discards a field **by name**, which bare `_` cannot do:
            // a discard carries no name to be keyed by, so only this form states
            // which field it means (`surface-grammar.md` §4.1).
            seq(hws1, ident, char(":"), hws, underscore).map(([, label]) =>
                ({
                    name: authorName("_"),
                    label: label as string,
                }) as Binding
            ),
            // A bare `_` discards the field in the position it is written, which
            // is the one remaining place position still carries meaning: it has
            // no name to be keyed by.
            seq(hws1, underscore).map(() => ({ name: authorName("_") }) as Binding),
            // `@name` is a **machine parameter**: it carries no label, because it
            // names no field. That is what makes it extra to the variant's field
            // count, and it is why the head is where an arm declares which
            // machine values its body may read (`surface-grammar.md` §4.1).
            seq(hws1, metaMarker, this.binderName()).map(([, , name]) =>
                ({
                    name: machineName(name as string),
                }) as Binding
            ),
        ).many().map((bindings: Binding[]) => bindings)
    }

    /**
     * An arm body: inline, or indented to 12 on the next line. The indented form
     * is tried first (longer match) so a continued body is not misread as inline.
     *
     * Both forms carry the construction-continuation column a construction
     * nested in the body may use (`surface-grammar.md` §4 L1: "continuation
     * lines ... are indented further"). It is the body's own column, so a
     * continuation pair sits where the body does — there is no extra tier.
     */
    private armBody(clause = false): Parser<Expr> {
        return or(
            seq(
                hws,
                lineEnd,
                spaces(ARM_BODY_COLUMN),
                this.exprProd(ARM_BODY_COLUMN, clause),
            ).map(([, , , e]) => e as Expr),
            seq(hws1, this.exprProd(ARM_BODY_COLUMN, clause)).map(([, e]) => e as Expr),
        )
    }
    // ── Spec records (§3.7) ──────────────────────────────────────────────────

    /**
     * ```
     * specRecord ::= "<" ( specEntry ( "," ␣ specEntry )* )? ">"
     * specEntry  ::= ident ":" ␣ expr | ident
     * ```
     */
    @rule
    protected specRecordProd(): Parser<SpecRecord> {
        return seq(
            char("<"),
            hws,
            this.specEntryProd(),
            seq(hws, char(","), hws, this.specEntryProd())
                .map(([, , , e]) => e as SpecEntry)
                .many(),
            hws,
            char(">"),
        ).map(([, , first, rest]) => ({
            entries: [first as SpecEntry, ...(rest as SpecEntry[])],
        })).or(
            seq(char("<"), hws, char(">")).map(() => ({ entries: [] })),
        )
    }

    /**
     * The value's shape follows the key, so the key selects the production. A
     * key-blind alternation would let `in: 5` parse as a type entry, and would
     * give `Any` two derivations (declared name and variant reference), doubling
     * every forest that declares a spec.
     */
    @rule
    protected specEntryProd(): Parser<SpecEntry> {
        return this.nameOrKeyword().bind((key) =>
            seq(hws, char(":"), hws, this.specValue(key))
                .map(([, , , entry]) => ({ ...(entry as object), key } as SpecEntry))
                .or(epsilon({ key, kind: "flag" as const } as SpecEntry))
        )
    }

    /**
     * The value's shape follows the key, so the key selects the production. A
     * key-blind alternation would let `in: 5` parse as a type entry, and would
     * give `Any` two derivations (declared name and variant reference), doubling
     * every forest that declares a spec.
     *
     * Which shape a key takes is `spec_keys.ts`'s answer, so this production and
     * the resolver that checks it cannot disagree about one key: a key admitted
     * here as a reference is a key resolution expects a reference for. An
     * unrecognised key falls through to an expression, so the resolver reports it
     * rather than it failing to parse.
     */
    private specValue(key: string): Parser<Omit<SpecEntry, "key">> {
        if ((SHAPE_SPEC_KEYS as readonly string[]).includes(key)) {
            return this.atomTypeProd().map((type) => ({ kind: "type" as const, type }))
        }
        if (isRefSpecKey(key)) return this.operationReferenceProd()
        if (isTermSpecKey(key)) {
            return this.exprProd().map((value) => ({ kind: "expr" as const, value }))
        }
        // Any other key — `para`/`histo` take no value at all, so this arm is
        // reached only by a key the record does not read. Parsing it as an
        // expression lets the resolver report the key instead of the value.
        return this.exprProd().map((value) => ({ kind: "expr" as const, value }))
    }

    /** `#name` — a reference to an operation, never a call of one. */
    private operationReferenceProd(): Parser<Omit<SpecEntry, "key">> {
        return seq(char("#"), ident).map(([, name]) => ({
            kind: "ref" as const,
            name: name as string,
        }))
    }

    // ── Types (§3.8) ─────────────────────────────────────────────────────────

    /**
     * The entire type grammar: a type is a name, never a shape. There is no
     * function-type production, so nothing here builds a type a later pass must
     * reject. The parenthesised branch re-enters this production, so `((Any))`
     * parses and the inner value is an `AtomType` by construction, not by cast.
     *
     * `Any`/`Nothing` are matched before `pascalIdent` because they are not
     * keywords: otherwise they would also match as declared names, yielding a
     * second, structurally identical parse.
     */
    @rule
    protected atomTypeProd(): Parser<S["atomType"]> {
        return or(
            seq(char("("), hws, this.atomTypeProd(), hws, char(")")).map(
                ([, , inner]) => inner,
            ),
            or(
                keyword("Family").map(() => atom("Family")),
                keyword("Self").map(() => atom("Self")),
                keyword("Any").map(() => atom("Any")),
                keyword("Nothing").map(() => atom("Nothing")),
            ),
            pascalIdent.bind((name) =>
                BUILTIN_TYPE_NAMES.includes(name) ? empty<AtomType>() : epsilon(atom(name))
            ),
        )
    }

    // ── Expressions (§3) ─────────────────────────────────────────────────────

    /**
     * `expr ::= keywordExpr` (§3.2).
     *
     * `clause` says the expression sits in a **contract clause's** body, which
     * is the only position where `old` is the snapshot slot rather than the
     * paramorphism read (§4.5). It threads through every level because a clause
     * body may nest: `(old size)` and `Roots plus: old size` both have to know.
     */
    @rule
    protected exprProd(
        continuation?: ConstructionContinuation,
        clause = false,
    ): Parser<S["expr"]> {
        return this.keywordExprProd(continuation, clause)
    }

    /** Three strictly ordered levels; binary is one flat left-associative level. */
    @rule
    protected keywordExprProd(
        continuation?: ConstructionContinuation,
        clause = false,
    ): Parser<Expr> {
        return this.binaryExprProd(continuation, clause).bind((receiver) =>
            this.keywordParts(receiver as S["expr"], clause).map((parts) => {
                const keyArgs = parts as KeyArg[]
                return keyArgs.length === 0 ? receiver : this.call(asPrimary(receiver), keyArgs, [])
            })
        )
    }

    /**
     * All `key: arg` pairs form one call, never nested sends. So a part's value is
     * a `binaryExpr`, not an `expr` — at `expr` level `a: b c: d` would nest as
     * `a: (b c: d)`, the reading the greedy rule forbids. And a construction
     * receiver takes no parts: its own production has this same shape.
     */
    private keywordParts(receiver: S["expr"], clause = false): Parser<KeyArg[]> {
        if (takesNoKeywordParts(receiver)) return epsilon([])
        // No continuation column, deliberately: a keyword part's value stays
        // inline (`x a: B b: C` is one call and its value may not continue).
        return seq(hws1, ident, hws, char(":"), hws, this.binaryExprProd(undefined, clause))
            .map(([, key, , , , value]) => ({ key: key as string, value: value as Expr }))
            .many()
    }

    /**
     * `binaryExpr ::= binaryExpr ␣ binaryOp ␣ unaryExpr | unaryExpr`.
     *
     * Left-associative by construction: the tail is `(op rhs)*`, folded left.
     */
    @rule
    protected binaryExprProd(
        continuation?: ConstructionContinuation,
        clause = false,
    ): Parser<Expr> {
        return seq(
            this.unaryExprProd(continuation, clause),
            this.binaryTail(continuation, clause),
        )
            .map(([first, rest]) => {
                let acc = first as Expr
                for (const [op, rhs] of rest as [string, Expr][]) {
                    acc = this.binOp(op, acc, rhs)
                }
                return acc
            })
    }

    /** The `(op unaryExpr)*` tail of a binary expression. */
    private binaryTail(
        continuation?: ConstructionContinuation,
        clause = false,
    ): Parser<[string, Expr][]> {
        return seq(hws1, this.binaryOpProd(), hws1, this.unaryExprProd(continuation, clause))
            .map(([, op, , rhs]) => [op as string, rhs as Expr] as [string, Expr])
            .many()
    }

    /**
     * `binaryOp ::= symbolicOp | ident` (§3.2).
     *
     * The symbolic form is tried first: a declared operator is a symbolic name,
     * and `ident` excludes keywords, so the two are lexically disjoint in the
     * position that matters.
     */
    @rule
    protected binaryOpProd(): Parser<string> {
        return or(symbolicOp, ident)
    }

    /**
     * `unaryExpr ::= unaryExpr ␣ ident | primary`.
     *
     * The postfix unary send of §3.1 level 3. A `primary` that is not a paren
     * yields itself.
     */
    @rule
    protected unaryExprProd(
        continuation?: ConstructionContinuation,
        clause = false,
    ): Parser<Expr> {
        return seq(this.primaryProd(continuation, clause), this.unaryMessages())
            .map(([first, messages]) => {
                const msgs = messages as string[]
                return msgs.length === 0 ? first : this.call(first as Primary, [], msgs)
            })
    }

    /**
     * A unary message stops before a `key:` pair: `x rest: Empty` is a keyword
     * call whose receiver is `x`, not a send of `Empty` to `rest:`. Without the
     * guard both readings parse and mean different things.
     */
    private unaryMessages(): Parser<string[]> {
        return seq(hws1, this.nameOrKeyword(), seq(hws, char(":")).opt())
            .bind(([, name, colon]) =>
                colon === undefined ? epsilon(name as string) : empty<string>()
            )
            .many()
    }

    /**
     * Ordered by specificity. A parenthesized expression re-opens the message
     * chain; a PascalCase name is a constructor position, so it is tried before
     * `ident` (which admits lowercase names only).
     */
    @rule
    protected primaryProd(
        continuation?: ConstructionContinuation,
        clause = false,
    ): Parser<S["primary"]> {
        return or(
            this.parenOrRecord(clause),
            this.constructionOrVariantRef(continuation, clause),
            this.referenceProd(clause),
            this.literalProd(),
            ident.map((name) => opRef(name)),
        )
    }

    /** `( expr )` — parentheses re-open the message chain. */
    private parenOrRecord(clause = false): Parser<Primary> {
        return seq(char("("), hws, this.exprProd(undefined, clause), hws, char(")"))
            .map(([, , inner]) => ({ kind: "paren", inner: inner as Expr }) as Primary)
    }

    /**
     * `Type Variant field: v …` (qualified construction or qualified reference),
     * `Variant field: v …` (bare construction), or `Variant` (bare reference).
     *
     * One production: the qualified form is `pascalIdent ␣ pascalIdent …`, and
     * bare/qualified is a resolution concern, not a syntactic one.
     */
    private constructionOrVariantRef(
        continuation?: ConstructionContinuation,
        clause = false,
    ): Parser<Primary> {
        return seq(pascalIdent, this.qualifierOrFields(continuation, clause))
            .map(([first, tail]) => {
                const rest = tail as
                    | { kind: "qualified"; variant: string; fields: KeyArg[] }
                    | { kind: "bare"; fields: KeyArg[] }
                if (rest.kind === "qualified") {
                    return rest.fields.length === 0
                        ? ({
                            kind: "variantRef",
                            qualifier: first as string,
                            name: machineName(rest.variant),
                        }) as Primary
                        : ({
                            kind: "construction",
                            qualifier: first as string,
                            variant: rest.variant,
                            fields: rest.fields,
                        }) as Primary
                }
                return rest.fields.length === 0
                    ? ({ kind: "variantRef", name: machineName(first as string) }) as Primary
                    : ({
                        kind: "construction",
                        variant: first as string,
                        fields: rest.fields,
                    }) as Primary
            })
    }

    /** What follows a leading PascalCase name: a qualifier + variant, or fields. */
    private qualifierOrFields(
        continuation?: ConstructionContinuation,
        clause = false,
    ): Parser<
        | { kind: "qualified"; variant: string; fields: KeyArg[] }
        | { kind: "bare"; fields: KeyArg[] }
    > {
        return or<
            | { kind: "qualified"; variant: string; fields: KeyArg[] }
            | { kind: "bare"; fields: KeyArg[] }
        >(
            seq(hws1, pascalIdent, this.namedFields(continuation, clause)).map((
                [, variant, fields],
            ) => ({
                kind: "qualified" as const,
                variant: variant as string,
                fields: fields as KeyArg[],
            })),
            this.namedFields(continuation, clause).map((fields) => ({
                kind: "bare" as const,
                fields: fields as KeyArg[],
            })),
        )
    }

    /**
     * A field's value cannot be an unparenthesized construction. `key: arg` pairs
     * are collected greedily, so in `Push value: Empty rest: Empty` every pair
     * belongs to `Push`; letting the value absorb `rest:` would give the input a
     * second reading meaning something else. A nested construction is therefore
     * parenthesized, and the gate rejects the absorbing reading outright.
     *
     * `key: arg` pairs are the one place a body line may continue: with a
     * continuation column, every pair may follow the variant name either inline
     * or on a line of its own at that exact column (`surface-grammar.md` §4 L1).
     * The separator carries no leading space production of its own — `lineEnd`
     * already consumes the run before the newline, and two adjacent space
     * productions would let one run split between them, multiplying the
     * derivation count. Without a continuation column no pair may span lines.
     */
    private namedFields(
        continuation?: ConstructionContinuation,
        clause = false,
    ): Parser<KeyArg[]> {
        const pair = seq(ident, hws, char(":"), hws, this.binaryExprProd(undefined, clause)).bind(
            ([key, , , , value]) =>
                containsUnparenthesizedConstruction(value)
                    ? empty<KeyArg>()
                    : epsilon({ key: key as string, value: value as Expr }),
        )
        const separator = continuation === undefined ? hws1 : or(
            seq(lineEnd, spaces(continuation)).map(() => " "),
            hws1,
        )
        return seq(separator, pair).map(([, p]) => p).many()
    }

    /**
     * `self` | `in` | `Family` | `Self` | `old` | `old x` | `prev x` | `aux x`
     *
     * **A clause head binds its slots with `:` (§4.5), and that is what makes a
     * bare slot name readable in the body — but it is not enough on its own.**
     * `old` is a keyword whose prefixed form is the paramorphism read, so in an
     * arm `old p` is a read. A clause body that binds `:old` means `old` to be an
     * ordinary value, so `old p` there is a **send to the snapshot** — the same
     * shape as `result p`. One token sequence, two meanings, so `clause` picks
     * one and the other is not derivable:
     *
     * - clause body: bare `old` is the slot; `old x` is a send, not a read.
     * - arm: no bare `old`; `old x` is the paramorphism read.
     *
     * They cannot both be offered: a bare reference followed by a name is already
     * a unary send (`in p` sends `p` to `in`), so admitting the bare form beside
     * the prefix one would give `old p` two derivations meaning different things.
     * A head's `:` is what says the body's `old` is a *name*; this is where that
     * name gets a reading.
     */
    private referenceProd(clause = false): Parser<Primary> {
        // `Family`/`Self` are **type** references and stay keywords; a machine
        // *value* is written `@name` (`surface-grammar.md` §2.2.1), so nothing
        // here admits a bare `self`, `in` or `old` any more. A bare one is an
        // ordinary identifier — `ident` in `primaryProd` — which is what lets a
        // field, an operation or a declaration be named `in` while `@in` still
        // denotes the machinery's argument. Admitting both was the ambiguity:
        // `in` had two derivations, the keyword read and the identifier.
        // The **marked** machine values: `@self`, `@in`. `@` is what says the
        // name is the machinery's, so these are unreadable bare and a field may
        // still be called `in`/`self`.
        const marked = (word: string) =>
            seq(metaMarker, keyword(word)).map(() =>
                ({ kind: "ref", name: machineName(word) }) as Primary
            )
        return or(
            keyword("Family").map(() => ({ kind: "ref", name: machineName("Family") }) as Primary),
            keyword("Self").map(() => ({ kind: "ref", name: machineName("Self") }) as Primary),
            marked("in"),
            marked("self"),
            // The remaining clause slots. A clause body is applied to the
            // machinery's arguments, so every slot the head may declare has to
            // be readable in the body that names it — `ensures
            // @self @old @result -> @result` is the canonical use
            // (`surface-grammar.md` §4.5).
            marked("result"),
            marked("err"),
            marked("retry"),
            // A clause derives no read, and that is the one place the two forms
            // meet. A clause has no sub-node, no prior result and no companion,
            // so a read there names nothing (`surface-grammar.md` §4.1); what a
            // clause body *does* want from `@old` is a **send to the snapshot** —
            // `@old size` — which is why a clause admits the bare slot and no
            // prefixed read, and an arm the reverse.
            clause
                ? seq(metaMarker, keyword("old")).map(() =>
                    ({ kind: "ref", name: machineName("old") }) as Primary
                )
                : this.prefixedReadProd(),
        )
    }

    /**
     * The recursion-scheme reads — `old f`, `prev f`, `aux d` (§2.9).
     *
     * One production for all three, because they are one family and a caller
     * that wants to exclude one of them must exclude the family: gating `old`
     * alone is what made a clause body read `aux` while `old` became
     * unspellable.
     */
    private prefixedReadProd(): Parser<Primary> {
        // **Marked, necessarily.** `old`/`prev`/`aux` are ordinary identifiers
        // now, so an unmarked `old f` is a bare reference followed by a name —
        // already a unary send — and the read would be a second derivation of
        // the same tokens. The `@` is what keeps each spelling to one meaning;
        // that is the whole reason the read carries it (`surface-grammar.md`
        // §2.9).
        const read = (word: string) =>
            seq(metaMarker, keyword(word), hws1, ident).map(([, , , n]) =>
                ({ kind: "ref", name: machineName(`${word} ${n}`) }) as Primary
            )
        return or(read("old"), read("prev"), read("aux"))
    }

    /**
     * A pattern literal is tried last: it is a permissive numeric form and must
     * not shadow a symbolic operator.
     */
    private literalProd(): Parser<Primary> {
        return or(
            stringLiteral.map((text) => ({ kind: "lit", text }) as Primary),
            charLiteral.map((text) => ({ kind: "lit", text }) as Primary),
            // A pattern literal is tried last: it is a permissive numeric form
            // and must not shadow a symbolic operator.
            seq(patternLiteral, seq(hws1, ident).many()).bind(([text, trailing]) =>
                (trailing as string[][]).length === 0
                    ? epsilon(({ kind: "lit", text }) as Primary)
                    : empty<Primary>()
            ),
        )
    }
}

/** `AtomType` construction — one spelling for the four built-ins and names. */
function atom(name: string): AtomType {
    return { kind: "atom", name }
}

/** An operation reference — a `camelCase` name in `primary` position (§3.6.1). */
function opRef(name: string): Primary {
    return { kind: "opRef", name: authorName(name) }
}

/** Whether an expression is a variant construction (§3.4). */
function isConstruction(expr: unknown): boolean {
    return typeof expr === "object" && expr !== null &&
        (expr as { kind?: string }).kind === "construction"
}

/**
 * Whether a receiver cannot take keyword parts.
 *
 * Two shapes, both from §3.3's greedy collection — the `key: value` pairs after
 * a construction belong to that construction, so nothing enclosing it may claim
 * them:
 *
 * - A **variant reference or construction** is the construction production's own
 *   material (§3.4), so a PascalCase-led receiver followed by pairs _is_ a
 *   construction. Only a `camelCase` receiver — an operation or a binding —
 *   sends keyword messages.
 * - An expression that **contains** a construction holds one too: in
 *   `Push value: 1 + 2 rest: Empty`, the `rest:` pair belongs to `Push`, not to
 *   the `+` it appears to follow.
 */
function takesNoKeywordParts(expr: unknown): boolean {
    if (isConstruction(expr) || kindOf(expr) === "variantRef") return true
    return typeof expr === "object" && expr !== null &&
        containsUnparenthesizedConstruction(expr as Expr)
}

/** An AST node's discriminant, for the guards above. */
function kindOf(expr: unknown): string | undefined {
    return typeof expr === "object" && expr !== null ? (expr as { kind?: string }).kind : undefined
}

/**
 * Whether an expression contains a construction that is not parenthesized.
 *
 * A construction absorbs the `key: value` pairs that follow it (§3.3, §3.4), so
 * one appearing as a *field value* would swallow the enclosing construction's
 * remaining fields. The corpus writes such a nesting in parentheses —
 * `Cons head: 1 rest: (Cons head: 2 rest: Nil)` — and a value reached through a
 * `Paren` is already closed, so the walk stops there.
 */
function containsUnparenthesizedConstruction(expr: Expr): boolean {
    switch (expr.kind) {
        case "construction":
            return true
        case "call":
            return containsUnparenthesizedConstruction(expr.receiver) ||
                expr.parts.some((p) => containsUnparenthesizedConstruction(p.value))
        case "binop":
            return containsUnparenthesizedConstruction(expr.lhs) ||
                containsUnparenthesizedConstruction(expr.rhs)
        case "paren":
            return false
        default:
            return false
    }
}

/**
 * Reinterpret a parsed primitive as a message receiver.
 *
 * §3.2's `keywordExpr` heads a chain with a `binaryExpr`; when that expression is
 * not itself a call, the chain's receiver is its `primary`. A `BinOp`/`UnaryOp`
 * receiver means the chain applies to a computed value, which the surface
 * spells by parenthesizing — so the conversion is total for well-formed input.
 */
function asPrimary(expr: Expr): Primary {
    return expr.kind === "paren" ? expr : (expr as Primary)
}

/**
 * The AST-building surface grammar.
 *
 * `parse` yields the forest of programs; `parseOne` is the convenience form for
 * the single-parse case the pipeline uses.
 */
export class SurfaceParse extends AbstractSurface<SurfaceShape> {
    /**
     * Parse a program, returning it, or `undefined` when the input is not a
     * well-formed program.
     *
     * A well-formed input has exactly one parse — the grammar is unambiguous by
     * construction (declarations are keyword-led, the message chain is greedy,
     * and each precedence level is a single production).
     */
    parseProgram(source: string): SurfaceProgram | undefined {
        return [...this.parse(source)][0] as SurfaceProgram | undefined
    }

    override start(): Parser<SurfaceProgram> {
        return this.programProd()
    }

    // ── Semantic actions ─────────────────────────────────────────────────────

    protected program(declarations: Declaration[]): SurfaceProgram {
        return { declarations }
    }

    protected dataDecl(
        name: string,
        parent: string | undefined,
        items: DataBodyItem[],
    ): DataDecl {
        return parent === undefined
            ? { kind: "data", name, items }
            : { kind: "data", name, parent, items }
    }

    protected variantDecl(name: string, fields: FieldDecl[]): VariantDecl {
        return { kind: "variantDecl", name, fields }
    }

    protected foldDecl(
        name: string,
        spec: SpecRecord | undefined,
        contractClauses: ContractClause[],
        arms: CaseArm[],
    ): FoldDecl {
        return spec === undefined
            ? { kind: "foldDecl", name, contractClauses, arms }
            : { kind: "foldDecl", name, spec, contractClauses, arms }
    }

    protected unfoldDecl(
        name: string,
        spec: SpecRecord | undefined,
        contractClauses: ContractClause[],
        arms: UnfoldArm[],
    ): UnfoldDecl {
        return spec === undefined
            ? { kind: "unfoldDecl", name, contractClauses, arms }
            : { kind: "unfoldDecl", name, spec, contractClauses, arms }
    }

    protected mapDecl(
        name: string,
        spec: SpecRecord | undefined,
        contractClauses: ContractClause[],
        transforms: FieldTransform[],
    ): MapDecl {
        return spec === undefined
            ? { kind: "mapDecl", name, contractClauses, transforms }
            : { kind: "mapDecl", name, spec, contractClauses, transforms }
    }

    protected mergeDecl(name: string, stages: readonly string[]): MergeDecl {
        return { kind: "mergeDecl", name, stages }
    }

    protected scanDecl(name: string, target: string): ScanDecl {
        return { kind: "scanDecl", name, target }
    }

    protected protocolDecl(
        name: string,
        parents: readonly string[],
        members: ProtocolMember[],
    ): ProtocolDecl {
        // Absent and empty are the same declaration, so `parents` is always a list
        // and a reader never juggles both spellings of "no parent".
        return parents.length === 0
            ? { kind: "protocol", name, parents: [], members }
            : { kind: "protocol", name, parents, members }
    }

    protected protocolMember(
        operation: ProtocolMember["operation"],
        name: string,
        spec: SpecRecord,
        contractClauses: ContractClause[],
        body: Expr | undefined,
    ): ProtocolMember {
        return body === undefined
            ? { kind: "protocolMember", operation, name, spec, contractClauses }
            : { kind: "protocolMember", operation, name, spec, body, contractClauses }
    }

    protected satisfiesClause(protocol: string): SatisfiesClause {
        return { kind: "satisfies", protocol }
    }

    protected call(receiver: Primary, parts: KeyArg[], messages: string[]): Expr {
        return { kind: "call", receiver, parts, messages }
    }

    protected binOp(op: string, lhs: Expr, rhs: Expr): Expr {
        return { kind: "binop", op, lhs, rhs }
    }
}
