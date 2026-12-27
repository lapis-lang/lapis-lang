# Lapis Surface Grammar

> **Status:** Draft v0.1. This document covers what a production set cannot state about itself:
> lexical structure, layout, the per-production implementation status, and the open questions. The
> **productions themselves** are the `@rule` methods of
> [`src/surface/grammar.ts`](../../src/surface/grammar.ts), whose header carries the same grammar in
> EBNF. That file is normative on _shape_; this document is normative on _tokens_ and _layout_, and
> is the index from a production to its status.
>
> [`surface-syntax.md`](./surface-syntax.md) remains the _narrative_ specification: the pattern
> language, precedence rationale, railroad diagrams, and the worked examples. Where this document
> and the code disagree on the shape of the syntax, **the code wins** — a claim here that no `@rule`
> admits is a defect in this document.
>
> **Status of the surface grammar in the implementation:** the core calculus is implemented
> (`src/core/grammar.ts`) and the surface pipeline is under `src/surface/` — parse to an AST,
> resolve names, then elaborate to the core's concrete syntax. Implemented today: layout (§4),
> `data` with named variants, an in-body `fold`, and the expression forms an arm body needs. The
> other five declaration kinds (`behavior`, `protocol`, `relation`, `query`, `io`), variant
> inheritance, pattern members, and `merge`/`scan`/`map` are not. See §5 for the per-production
> status and for why the surface is a two-phase pipeline while the core is a one-pass executable
> grammar.

---

## 1. Notation

| Notation         | Meaning                                               |
| ---------------- | ----------------------------------------------------- |
| `X ::= Y`        | `X` is defined as `Y`                                 |
| `X?`, `X*`, `X+` | optional / zero-or-more / one-or-more                 |
| `X \| Y`         | alternation                                           |
| `"lit"`          | a literal token                                       |
| `{ X }`          | zero or more occurrences of `X`                       |
| `[ X ]`          | a bracketed group (not a token)                       |
| `⟨ X ⟩`          | a non-terminal written inline (for readability)       |
| `␣`              | one space (or the layout's required indentation — §4) |
| `⏎`              | a newline (the statement separator — §4)              |
| `ε`              | the empty sequence                                    |

**Terminals** are written as quoted strings; **non-terminals** as `camelCase` or `PascalCase`
identifiers. Keywords (`data`, `fold`, …) are terminals.

**Layout.** Two layout rules apply to every production and are _not_ written inline:

- **L1 — Indentation.** A block's contents must be indented exactly one unit (4 spaces) more than
  the line that introduces it. Continuation lines within a body line are indented further.
- **L2 — Newline.** A newline separates body lines. Blank lines and comments are consumed between
  them.

Both are formalized in §4.

---

## 2. Lexical Structure

### 2.1 Character classes

```
digit       ::= "0" … "9"
alpha       ::= "a" … "z" | "A" … "Z" | "_"
alnum       ::= alpha | digit
alphaLower  ::= "a" … "z"
alphaUpper  ::= "A" … "Z"
```

The one asymmetry is deliberate: `_` is an `alpha` — an identifier may _continue_ with one
(`rest_raw`) — but not an `alphaLower`, so no name may **begin** with one. That single character is
its own token (§2.2).

### 2.2 Identifiers

```
ident        ::= alphaLower alnum*          (* camelCase: field, operation, spec key, variable *)
pascalIdent  ::= alphaUpper alnum*          (* PascalCase: type, variant, unfold constructor *)
discard      ::= "_"
```

Keywords are reserved and cannot be used as identifiers: every keyword in §2.5 is excluded from both
classes, and a keyword must be followed by a non-`alnum` character (`dataFoo` is an identifier,
`data` is a keyword).

`discard` is the third kind of name-token, and it names nothing. Its single spelling has three
positions, and one meaning in each:

- **As a binding in an arm head** it discards the field at that slot. Since a real binder is
  `:name`, `_` is the one binder that names nothing (§2.2.1, §4.1).
- **As an arm head by itself** (`_ -> …`) it is the wildcard arm: exhaustiveness over an _open_
  variant set, which comb inheritance has yet to give a semantics. It parses and is reported
  (`wildcard-arm`), so the two positions cannot be confused.
- **In term position** it is **reserved and unspellable**: there is no production, so `x + _` and
  `Point x: 3 y: _` fail to parse. The meaning it is held for is partial application, which has no
  spelling yet — a section form (`(op arg …)`) is the candidate, and it is that decision's to adopt
  this token or leave it.

Because `discard` is not an `ident`, a field, an operation, a spec key, and a clause binding can
none of them be named `_`. That is what makes the arm-head rule sound rather than permissive.

### 2.2.1 The binder markers `:` and `@`

A head introduces names, and each one is written after a marker that says **which namespace it
belongs to**:

```
binder   ::= ":" name            (* the author's *)
           | "@" machineName     (* the machine's *)
           | name ":" name       (* the author's, for a named field *)
           | name ":" "_"        (* discard that named field *)
           | "_"                 (* discard the field in this position *)
```

**`@` is a namespace, not a note about who picked the name.** The machine supplies `self`, `in`,
`old`, `prev` and `aux`, and `@self` / `@in` / `@old` denote those values wherever they appear; a
bare `self`, `in` or `old` is an ordinary identifier the program owns. That is the whole point of
the sigil: the two namespaces never collide, so a variant field may be called `in` while `@in` still
means the fold's argument, and `ensures @self @old @result -> @old size` reads the snapshot twice
with no ambiguity.

**The five words are therefore not reserved.** They could not name a field, an operation, an arm
binder or a declaration for as long as they were keywords, and nothing needed them to be: a machine
value is spelled `@name`, which no user name can be. `Family` and `Self` stay reserved, because they
are **type** references rather than bindings (`RESERVED_DECLARATION_NAMES`); a head that binds one
is `reserved-binding-name`.

**An arm head is label-keyed, and a clause head is too.** A binding names the field it fills —
`X :a :b` and `X :b :a` denote the same handler, and the emitter normalizes to the declaration's
order — so a head's order carries no meaning. `:name` is the shorthand: the name **is** the field's,
which is why `X :p` over a field called `a` is `unknown-field` rather than a rename. A head that
wants another name writes the label:

```lapis
Cons :head :tail -> head                       (* shorthand: names are the fields' *)
Cons tail: t head: h -> h                      (* labelled: order free, renamed *)
Cons head: _ tail: t -> t                      (* discard a field by name *)
```

`_` alone discards the field in the position it was written. It carries no name, so it is the one
binder that cannot be keyed by a label; `label: _` is the form a reordered head needs.

**A `@name` binding is a machine parameter, not a field.** It is extra to the variant's field count
(`X :a :b @in` binds two fields and a parameter), and it carries no label because it names no field.
That is why the head is where an arm declares which machine values its body may read: a fold
declaring `<para>` makes `@old` _available_, and the arm that reads it writes `@old` in its head, so
a reader never has to scan the spec record to know what a body may use (§4.1).

**The tokens are free.** `:` and `@` are each outside the symbolic-operator alphabet (§2.3) and are
not `ident` starts, so a leading one has exactly one possible reading. `:` cannot be confused with a
keyword part's trailing colon (`contents: 3`) because **position** discriminates — the same
principle that separates a prefix constructor from an infix operation (`design-decisions.md`
§"Symbolic operation names").

### 2.3 Symbolic operation names

An operation name may be symbolic. Symbolic names are **contiguous non-whitespace sequences** of
operator characters, recognized by longest match among _declared_ operators.

```
symbolicOp ::= ( "+" | "-" | "*" | "/" | "<" | ">" | "=" | "!" | "?" | "&" | "|" | "," | "." )+
operationName ::= ident | symbolicOp
```

The set is **closed and pinned**: those thirteen characters are the non-delimiter punctuation. Each
excluded class is excluded for a reason, not by oversight:

- **Parentheses, square brackets, braces** are core syntax — `( expr )` grouping, `t[τ]` type
  application, fold/cofold handler braces. A name containing one would collide with the syntax
  around it, and maximal munch would swallow the delimiter: with `(` in the set, `(+)` lexes as a
  single name.
- **`#`** marks a core operation application (`lc.md` §2.2), so it can never begin a surface name.
- **Whitespace** delimits names, which is what lets a symbolic name sit beside a spec record —
  `fold <+> <out: Self>` is unambiguous because the space separates the name from `<`.
- **Angle brackets are inside the set.** `<` and `>` are not delimiters in the core, so `<+>` and
  `<>` are legal operation names.

**One sequence is excluded even though every character in it is legal: `->`.** The arrow separates a
case arm's head from its body and a contract clause's head from its body, so a name spelled the same
way cannot be told from the separator where one follows. `-` and `>` remain legal individually and
in every other combination (`-`, `>`, `<-`, `<->`), and `isOperationName` rejects `"->"` by name
rather than by dropping either character from the alphabet.

A symbolic name is never a pattern: the two live in different lexical contexts (expression level vs.
pattern level), and no pattern's symbolic prefix is drawn from this alphabet.

The name is declared by `foldDecl` (`fold <name> …`), so a symbolic operation needs no alias —
`fold
+` declares the operation named `+`. In core text that name is written `#+(a, b)` (`lc.md`
§2.2).

### 2.4 Literals

Literals are not lexical tokens: they are **pattern-matched data** (spec §1.3), and the lexer is
driven by the `data` declarations in scope. A literal token is whatever text a declared pattern
matched.

```
literal ::= <text matched by a declared pattern>
```

That is the **only** literal form. There is no category of value the language supplies without a
declaration: `true` and `false` are `Bool`'s `True` and `False` variants, and a null value would be
a declared variant like `Nil` — each is reached by _constructing_ the variant (`True`), not by a
reserved spelling. A lowercase `true`, `false`, or `nil` therefore lexes as an ordinary `ident` and
elaborates as an operation reference, so it is not a value: a program that has not declared the name
references nothing (`overview.md` §12.69).

The built-ins' _value spellings_ are:

```
stringLiteral  ::= '"' ( char | escape )* '"'
charLiteral    ::= "'" ( char | escape ) "'"
```

where `escape ::= "\\" ( '"' | "'" | "\\" )` — the delimiter escapes, pinned in spec §1.4. The
fuller escape vocabulary (`\n`, `\t`) is **open** (`surface-syntax.md` §9.1).

### 2.5 Keywords

```
keyword ::= "data" | "behavior" | "protocol" | "relation" | "query" | "io"
          | "fold" | "unfold" | "map" | "merge" | "scan" | "satisfies"
          | "demands" | "ensures" | "rescue"
          | "invariant"
          | "Family" | "Self"
```

**`self`, `in`, `old`, `prev` and `aux` are not here.** They were, and that was the defect §2.2.1
records: reserving a word so a body could read it also took it from every field, operation, arm
binder and declaration. The machine's values are spelled `@self` / `@in` / `@old f` now, and a bare
one of the five is an ordinary identifier. `Family` and `Self` stay, because they are **type**
references and no binding may shadow one.

The list is closed and carries no value spellings: there is no `true`, `false`, or `nil` keyword,
and no special-value form in any expression position. Those names are only reachable as declared
variants (§2.4).

**The three operation clause kinds are keywords, and that is now a decision rather than a forced
one.** The original reason was ambiguity inside a `map` body: a transform was `ident param -> expr`
and a clause is `clauseKind names -> expr`, so `demands self -> f` was byte-identical under both
readings whenever `demands` were a legal `ident`, and no lookahead could separate two alternatives
consuming the whole same sequence. **The binder marker removed that** — a transform is now
`ident ":" name -> expr`, so its second token is `:`, and no clause-shaped head can be read as a
transform (`demands @self -> f` and `demands self -> f` are different token sequences). The
reservation is kept anyway, for two reasons that do not depend on the ambiguity: it makes a clause
visibly distinct from a transform at the very first token, so a reader never has to count to the
`:`; and releasing the names would make a field, operation, or `map` named `demands` legal while
`fold` stays reserved, which is a difference with no principle behind it. The cost is unchanged — a
field, operation, or declaration cannot be called `demands`, exactly as none can be called `fold`. A
clause **head** may still bind one of the three: that is a name position, not a keyword position, so
`nameOrKeyword` admits them.

**`invariant` is also reserved, for a form that has no production yet.** It is not an operation
clause (`elaboration.md` §5.4): it describes the instance, so it belongs at the declaration level,
inside the variant declaration whose state it constrains. That form is specified and unimplemented —
`Push / invariant self -> … / value: Any` parses nothing today (`overview.md` §12.20) — so the word
is reserved ahead of its production, and a field or operation cannot take it. The reservation is
deliberate: the form is settled, and releasing the name now would mean a corpus spelling it in
another role the moment the production lands.

> **Open (overview §12.16).** `Family` is reserved in _type position_ — it is the language-defined
> μ-bound reference, and a user declaration may not take the name. The enforcement is not yet in the
> core's lexer (`LC_RESERVED_WORDS` gates only the lowercase `ident` lexeme).

### 2.6 Comments

```
comment ::= "/*" content* "*/"
content ::= [^*] | "*" !"/"      (* any non-star; or a star that begins no closer *)
```

**A comment is one level: the first `*/` ends it.** Nesting is not permitted — an inner `/*` is
ordinary text, and the next close delimiter closes the comment whether or not an opener preceded it.
There are no escapes either, so prose may not contain `*/` at all. Both follow from one decision:
the scanner has exactly one derivation per position.

A comment's content is **free text**: it may contain tabs, any `/*`, any `*` that begins no close
delimiter, and any other character except the close delimiter. The whitespace rules below apply to
code only.

**A star may end the content.** The second alternative of `content` excludes a star only when a
slash follows it, so a comment whose prose ends in a star parses — a Markdown-bold sentence ending
`**important`, followed by the delimiter, is the shape an author writes. A star immediately before
the delimiter is therefore content, and the delimiter is the last two characters.

**The two properties are one trade.** Nesting and one-level scanning cannot both hold, because a
nesting production's content alternation overlaps its opener — each `/*` may lex as one opener or as
two lone characters — so a run of `n` delimiters has `2^n` derivations and the engine keeps every
distinct one (`overview.md` §12.55). The flat scanner instead carries **one bit of state**,
"immediately after a star": a slash is not content there, so the close delimiter has exactly one
reading and every other character has one content arm. The state is the nesting counter's technique
with a boolean instead of a depth. Measured: 2,000 openers in one comment parse as one derivation in
120 ms.

The consequence is deliberate: **a region cannot be commented out**, because an inner close
delimiter ends the comment early. That is why the language has neither nesting nor an escape for the
delimiter — the alternative is the ambiguity above (`overview.md` §12.80).

Comments are **metasyntax**: they are consumed at statement boundaries before any token phase, and
they appear in no term of any semantic grammar. Their production is reachable only from `lineEnd`
and the between-items production (§4's L2), so no expression and no declaration body item can
contain a comment node: the parser discards the text, and a program's AST is identical with and
without it. (The implementation names those two productions `lineEnd` and `trivia`; §4 states the L2
rule in prose, and that prose is what they implement.)

### 2.7 Whitespace

```
hws        ::= " "*
hws1       ::= " "+
```

**Whitespace is spaces, never tabs.** A tab is not a whitespace character in any code position, so a
file that mixes the two is rejected rather than silently re-indented. The rule follows from L1 (§4):
the indent unit is exactly four spaces, so a tab would make a line's column depend on the reader's
tab width — and a mix of the two makes the nesting a matter of editor configuration rather than of
the source.

This is enforced at the lexical level, which is what makes it total: `hws` and `hws1` admit the
space character only, so a tab between tokens, after a line's code, or on an otherwise blank line is
a rejected character rather than a tolerated separator. Comments (§2.6) are the sole exception,
because their content is prose.

**A line ends at its newline: trailing spaces are `hws`, then an optional trailing comment, then
`hws`, then the newline.** The two readings of that description must not split one run of trailing
spaces between them. A production that composes the parts as `hws? comment? hws? newline` gives `n`
trailing spaces `n + 1` derivations, and the counts multiply per line, so a file with ordinary
trailing whitespace can exhaust the engine's value budget before any syntax is reached. The
production therefore has **two alternatives, disjoint on whether a comment is present** — one with
the comment, one without — so each line contributes exactly one derivation.

---

## 2.8 Constructor position

A **constructor** is a `pascalIdent` in expression position — a `variantRef` or a `construction` —
and nothing else. A `camelCase` name is a binding or an operation reference; a literal is whatever
text a declared pattern matched. Type names are checked where they are written (an annotation), but
a constructor names its variant _inside a body_, so it needs its own resolution rule (implemented by
`src/surface/resolve.ts`).

### Field names bind; order does not

A construction spells its fields as **named arguments**, and a name binds by name:

> A construction denotes its variant **iff** it names every declared field exactly once and nothing
> else. The order the pairs are written in carries no meaning — `P2 x: … y: …` and `P2 y: … x: …`
> are the same construction.

This is the point of named arguments: the caller says which slot each value fills, and a variant's
field names are unique within it, so there is no ambiguity for the order to resolve. Rejecting a
reorder would refuse valid code — the two spellings denote one value.

The core's construction is positional, `Cᵢ(t₁, …, tₙ)`, so **elaboration emits the arguments in
declaration order**, resolving each name to its slot (`elaboration.md` §2.7). That mapping is what
elaboration is for: the surface is order-insensitive, the core is positional.

A construction's pairs are the one form that may continue onto further lines (§4): a pair may sit on
the line that writes the variant name, and any later pair may start on the next line at the arm
body's column (12). No pair is privileged — the continuation is a property of the _pair list_, not
of one leading pair.

An undeclared field, a duplicated field, and an omitted field are all rejected — each leaves a slot
unbound or a value with no slot.

A **declaration** may not repeat a field's name either, and that is the premise the rule above rests
on rather than a second rule: the argument for order-insensitivity is that a name identifies exactly
one slot. A repeated name is `duplicate-field`, reported once per repeat. Nothing downstream could
resolve the collision — the core's `Variant` is positional and keeps both fields, while a
constructed value's `fields` is a name-keyed map, so the second slot is dropped at evaluation.

### A data field's type is the recursive position or nothing

A **`data`** variant field has exactly one recursive spelling, and it is `Family`. The two other
ways to write the type being declared are the carrier itself, which is a **closed** reference: a
value of that type is a sub-`DataType` rather than the fold's induction, so a fold over the
enclosing type cannot recurse at all — the arm that reads the field as its own result infers `Any`
rather than the induction, and once a declared `out:` disagrees the definition is a whole-definition
`not-well-formed` (overview §12.109, §12.110). Both are `invalid-field-type`:

| Field type              | What it denotes                                        | Verdict              |
| ----------------------- | ------------------------------------------------------ | -------------------- |
| `rest: Family`          | the μ-bound position, `α` of the carrier               | the recursive field  |
| `rest: Self`            | the carrier — `Self` in a `data` is the declaring type | `invalid-field-type` |
| `rest: List`, in `List` | the carrier, by its own name                           | `invalid-field-type` |

`Self` and the carrier's name are the _same_ closed reference once elaborated — both resolve to the
carrier's handle — which is what makes the mistake silent: the declaration reads as recursive and
builds a type whose folds are not. `Family` is a different slot entirely: it stays the symbolic
μ-bound and resolves per carrier at point of use.

**The rule is scoped to `data`, and `behavior` is its mirror.** An observer typed `Self` is the
_corecursive_ reference — the ν-bound position, the greatest-fixpoint counterpart of `Family` (§7;
`lc.md` §2.1) — so `next: Self` is the recursive spelling in a `behavior` and must stay legal. The
premise inverts because the fixpoint does: a `data` is read bottom-up from its base case, a
`behavior` outermost-observer first. Today `behavior` has no production (`overview.md` §12.111), so
the distinction is stated for the form that will exist rather than enforced against one that does.

The rule is also scoped to the **declaring** type. A `data` field naming a _different_ declaration
stays legal, and is load-bearing — two types may each hold the other, and `Family` cannot spell
that, because it is each type's own μ-bound:

```lapis
data A
    AX b: B
data B
    BX a: A
```

A declaration is read bottom-up, so this pair is a legal inductive family rather than a cycle: each
type's base case can be built first, and every fold over either recurses.

### Bare and qualified

A construction may name the type whose constructor is meant — `Point Point2D x: 1 y: 2` — and bare
is the default:

- A **bare** name resolves iff it is unique in scope. Two types with no ancestry relation declaring
  the same variant make it ambiguous, and the qualified form is required.
- A **qualified** name requires the qualifier to be a declared type that declares the variant. A
  qualifier naming no declaration, or a type whose variants lack the name, is an error.
- A **parent and child** that both declare a variant are **not** ambiguous. A child re-declaring an
  inherited variant is narrowing it (comb inheritance, `surface-syntax.md` §4.1), so the two
  declarations are one constructor. Only declarers with no ancestry relation collide.

A bare _inherited_ variant's constructing type — what `Cartesian2 x: 1 y: 2` denotes when
`Point3 <: Point2`, and therefore which member sets the value belongs to — is a different question,
and is not decided here (overview §12.7, [#86](https://github.com/lapis-lang/lapis-lang/issues/86)).

Qualification is resolved **and carried**: resolution checks the qualifier against the named
declaration's own variant set, and elaboration emits the qualified core form `#T Cₖ(…)`, which names
that same type. The named type is therefore the value's carrier and the source of its slot order, so
two types declaring one variant name with their fields in opposite orders each construct their own
shape (overview §12.81, [#165](https://github.com/lapis-lang/lapis-lang/issues/165)).

**Elaboration names the carrier whether or not the author wrote a qualifier.** The core's bare form
resolves a constructor by name alone, through an index that answers with whichever type registered
last, so a term that does not name its type means its program's declaration order. That is not a
question the surface leaves open: a construction is written inside some type's body, and the type
whose body it is in is the one the value belongs to.

- A construction in a **fold**'s arms belongs to the fold's carrier — the type the fold is declared
  in, whose variants its arms destructure.
- A construction in a **map**'s transform belongs to the map's result carrier (its `out:`), because
  a map rebuilds the type it produces.
- A construction neither of those declares belongs to its **single declarer**, whose name alone is
  then unambiguous.
- A name **several** types declare, where none is the emitting declaration's carrier, has no
  derivable answer. It is rejected at elaboration, naming the declarers and the qualifier that
  settles it (`List Nil`). Choosing the first or the last declarer would make the value's identity —
  and, with `out:` omitted, the operation's inferred result type — follow declaration order
  (overview §12.78, §12.94). A law's term argument is rendered in the declaring type's scope, with
  the operation's carrier standing in for case 2 — it belongs to no arm, so there is nothing finer
  to narrow the answer. The four cases otherwise apply unchanged, which is why
  `identity: (Num N value: (I value: Zero))` reports the inner `Zero` when two unrelated types
  declare it, and `identity: (Num N value: (I value: Nat Zero))` does not.

The emitted spelling is uniform: every construction names its carrier, so a reader never has to work
out which of two spellings applies. The bare form survives in the calculus for hand-written terms
and fixtures, and nothing the surface emits depends on it — a law's term argument included, which is
why an unnamed construction there is reported rather than emitted bare.

### Diagnostics

| Reason                                                                                              | When                                                                  |
| --------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------- |
| `unknown-constructor`                                                                               | A bare name no type in scope declares                                 |
| `ambiguous-constructor`                                                                             | A bare name declared by types unrelated by ancestry (names every one) |
| `bad-qualifier`                                                                                     | The qualifier is not a declared type, or lacks the named variant      |
| `selector-mismatch`                                                                                 | A field is omitted, duplicated, or undeclared                         |
| `selector-arity`                                                                                    | A keyword send has more than one keyword part                         |
| `arity-mismatch`                                                                                    | An arm head binds a count other than the variant's field count        |
| The walk covers every expression position a constructor can occupy — a construction's field values, |                                                                       |
| a call's receiver and its keyword-part values, a `binop`'s operands, and any depth of parentheses — |                                                                       |
| plus a fold's arm bodies and contract-clause bodies, and a `map`'s transform bodies.                |                                                                       |

**No scope is needed.** An arm head's binding is a `nameOrKeyword` (`ident` or a keyword, never a
`pascalIdent`), so it cannot shadow a constructor, and no other form introduces a name in an
expression. Constructor resolution is therefore a property of the name alone, plus the program's
declarations.

**A keyword part's key is a selector, not a binding.** A send names an operation, and a keyword send
names it in its selector: `recv k: v` applies the operation `k:` names to the receiver and `v`. So
every key must name one declared operation — a key naming a binding or a field is
`unknown-operation`, and two or more keys are `selector-arity`, because an operation takes the
receiver and at most one `in:` value (`elaboration.md` §2.3). The receiver is the one position a
binding may occupy: `pred size` reaches `pred` as a value and sends `size` to it. The same rule
covers a bare message and an operator: a binding is never the name of a send, only its receiver.

The check is the same whatever the receiver is. The **parser** decides which node a send becomes — a
`pascalIdent` receiver in head position builds a `construction`, whose field sequence
`validateConstruction` checks as `selector-mismatch`, while a binding, an `in`, or anything
parenthesised stays a `call` — so a selector rule that lived only with constructions would miss
every other receiver. The reason differs because the judgment does: a construction's parts name a
variant's **fields**, so a wrong one leaves a slot unbound (`selector-mismatch`); a send's key names
an **operation**, so a wrong one denotes nothing (`unknown-operation`).

A field offered a remedy is offered the fold its send form needs: a bare send is a property access,
so a parameterless fold satisfies it (`fold x <out: T>`), while a keyword send passes an argument
and needs `fold x <in: T, out: U>`. An operator send gets no remedy, because both operands are
positional and no fold takes them that way.

## 2.9 Reference position

A reference is a **primary** that names a value directly rather than by construction or send:

```
reference ::= "Family" | "Self"
            | "@" "self" | "@" "in"
            | "@" ("old" | "prev" | "aux") ident
```

**Every machinery value is `@`-marked, and that is what keeps one token to one meaning.** `old`,
`prev`, `aux`, `self` and `in` are ordinary identifiers (§2.5), so an unmarked `old f` is a bare
reference followed by a name — already a unary send — and admitting a read as well would give those
tokens two derivations meaning different things. Marking the read gives each exactly one.

The same reason applies inside a clause. `@old` there is the **slot** the head declares, and
`@old f` would be the read — but a clause runs once per call rather than once per subterm, so it has
no raw sub-node, no prior result and no companion for a read to name. The resolver therefore rejects
a read in a clause body: the form parses, and the rejection says why.

| Form      | Names                                 | Operand                         | Where it has a meaning                                                                                  |
| --------- | ------------------------------------- | ------------------------------- | ------------------------------------------------------------------------------------------------------- |
| `Family`  | the recursive position                | none                            | a **data variant field's** type; refused in a signature                                                 |
| `Self`    | the carrier of the enclosing scope    | none                            | a **spec record's** type and a **`behavior` observer's** recursive position; rejected in a `data` field |
| `@self`   | the instance an operation was sent to | none                            | a **contract clause's** body, where the head declares it                                                |
| `@in`     | the fold's `in:` argument             | none                            | an arm or transform body of a declaration with `in:`                                                    |
| `@old`    | the pre-call snapshot                 | none                            | a **contract clause's** body, where the head declares it (§4.5)                                         |
| `@old f`  | the raw pre-fold sub-node at `f`      | **a binder in scope**           | a `<para>` fold's arm, where the head declares `@old`                                                   |
| `@prev f` | the previous fold result at `f`       | **a binder in scope**           | a `<histo>` fold's arm, where the head declares `@prev`                                                 |
| `@aux d`  | the auxiliary fold's result           | **an operation on the carrier** | a fold declaring `<aux: …>`, where the head declares `@aux`                                             |

**A read is declared where it is used.** An arm head is the body's whole scope (§4.1), so a fold
declaring `<para>` makes `@old` _available_ rather than readable without saying so: the arm that
reads it writes `@old` beside its fields, and an arm whose variant has no recursive field declares
nothing. That is the same rule a clause head follows (§4.5), applied to the other head kind — a
reader sees in one line what a body may use.

> **A `data` variant field resolves to the recursive position or to nothing.** `Family` is the only
> spelling of "a value of the type being declared", and both other spellings of that carrier —
> `Self` and the declaration's own name — are rejected at resolution, because a field over either is
> a closed sub-_value_ rather than the fold's induction, so no fold over the type could recurse
> (`overview.md` §12.109, §12.110; `prelude.md` §3). The rule is scoped to `data`: in a `behavior`,
> an observer typed `Self` **is** the corecursive position (the ν-bound, §7), so it is the recursive
> spelling there and the opposite of a mistake. A `Family` in a `protocol` member is stated above
> but unenforced, because `protocol` has no production (§9's status row).

**`old` and `prev` take a binder, not a field.** The operand is read in the enclosing body's scope,
the same names the body may otherwise read. A binder is the author's own name and need not match its
field's spelling (§2.2.1), so `Push :v :r -> @old r` reads the raw sub-node of the second field by
the name the head gave it — `old rest` over that head names nothing, because `rest` is not a binder
there. This is the reason the operand cannot be specified as "a field of the carrier": after the
binder marker, a head makes no claim about the declaration's names.

`prev`'s worked case is `Succ :pred -> pred + prev pred` (`elaboration.md` §4.2), where the binder
and the field happen to share a spelling. The rule does not depend on which of the two it is — scope
answers it either way.

**`aux` takes an operation name, not a binder.** `elaboration.md` §4.3 requires the auxiliary fold
to be declared **on the same carrier**, so the operand is resolved against the operations the
declaring type declares — a companion belonging to another type is not the one the read names. It is
deliberately not a scope lookup: the operand denotes the fold named, even when a binder carries that
name, which is the hazard §4.1 records.

**Every operand is resolved.** An operand that names nothing is reported at the reference, rather
than surfacing later as one whole-definition `not-well-formed` at elaboration:

| Form              | Rejected when                            | Reason              |
| ----------------- | ---------------------------------------- | ------------------- |
| `old f`, `prev f` | `f` is not in the enclosing body's scope | `unknown-operation` |
| `aux d`           | `d` names no declared operation          | `unknown-operation` |

The reason is the reference position's, not a third category: a value position names a value, and a
name it cannot resolve denotes nothing. `fieldRemedy`'s "names a field of the variant" message does
not apply — the operand is not a send.

**A prefixed read outside its scheme's fold is rejected.** `old`, `prev` and `aux` are the
paramorphism, histomorphism and zygomorphism reads, so `old` in a fold declaring neither `<para>`
nor `<histo>` has no sub-node to name, `prev` has no history, and `aux` in a fold with no `<aux: …>`
has no companion. Each is `unknown-operation`, naming the scheme the fold would have to declare — a
read the fold cannot support is a mistake in the declaration, and reporting it at the read puts the
diagnostic beside the word that is wrong.

**A clause body reads that fold's schemes for `prev` and `aux`.** `prev` in an `ensures` of a
`<histo>` fold names the prior result, and `aux d` names the companion, on the same terms they do in
an arm (`elaboration.md` §5.2, §5.3).

**In a clause body `@old` is the slot the head declared, and a read has no subject there.**
`ensures @self @old @result -> …` puts `@old` in the body's scope (§4.5), and `elaboration.md` §5.2
applies the body to `(old, result, val)`, so `@old size` is a **send to the snapshot**, exactly as
`@result size` sends to `@result`. That is what the corpus writes (`@result size = @old size - 1`).
`@old f` parses there too, and the resolver rejects it: a clause runs once per call rather than once
per subterm, so it has no raw sub-node for a read to name.

## 2.10 The spec record's keys

A spec record is a `< … >` keyword list of `key` / `key: value` entries. **The key set is closed** —
it is the whole vocabulary an operation's declaration may say — and a key the record does not read
is `unknown-spec-key`, naming the nearest declared key.

```
specRecord ::= "<" ( specEntry ( "," ␣ specEntry )* )? ">"
specEntry  ::= key ( ":" ␣ specValue )?
key        ::= ident
```

| Group      | Keys                                                     | Value                                 |
| ---------- | -------------------------------------------------------- | ------------------------------------- |
| **shape**  | `in`, `out`                                              | a type                                |
| **scheme** | `para`, `histo`                                          | none — a bare flag                    |
|            | `aux`                                                    | `#name` — a companion on this carrier |
| **claim**  | `associative`, `commutative`, `idempotent`, `involutory` | none — a bare flag                    |
|            | `identity`, `absorbing`                                  | a term                                |
|            | `distributive`, `inverse`                                | `#name` — a declared operation        |

The three groups answer different questions, which is why they are listed apart: a **shape** key
states the operation's signature, a **scheme** key opts into a recursion scheme, and a **claim** key
asserts an algebraic law (`elaboration.md` §6.1). A claim's **argument shape follows from the law**,
not from a delimiter the author chose — `identity` takes a term because a schema instantiates `e`,
and `distributive` takes an operation because its schema applies `g` to the same element.

**A key that names an operation must have one.** `aux`, `inverse` and `distributive` are the three
reference-taking keys, and each requires a `#name`: a bare occurrence states no operand, so it is
`invalid-law` rather than an implied one. `aux` is the one key that is _both_ a scheme opt-in and a
reference, which is why its row sits under `scheme` — the opt-in **is** the companion it names. A
fold wanting the scheme with no companion does not exist: the scheme reads that companion's result,
so naming it is what the declaration contributes.

The key set is also **owner-scoped**, in exactly one place: `inverse` names a `map`'s partner, so it
is `unknown-spec-key` on a fold.

**There is no `properties:` key, and no list of laws inside one.** A law is a claim key, so the set
is written as itself:

```lapis
fold add <in: Self, out: Self, associative, commutative, identity: Zero>
fold multiply <in: Self, out: Self, distributive: #add>
```

A retired `properties:` is `unknown-spec-key` with a remedy naming the flat form. That is one rule
doing two jobs, and it is why the closure is worth having: before it, **any** key reached the AST
and was dropped, so a typo, a retired key and a misspelt law were one defect with no diagnostic
between them (`overview.md` §12.35).

**A key's position carries no meaning.** Each key is looked up by name (`elaboration.md` §6.1), so
`out:` before `in:` is the same record, and the claims need no required order. The record cannot
therefore say "the laws come first", and it does not try: a rule that one key kind must follow
another would be a second, positional notion of well-formedness that nothing else in the record uses
(`design-decisions.md` §"A law is a spec key, not a nested list").

---

## 3. Module Declarations

> **Open (overview §12.20).** The module system's _surface grammar_ is entirely unpinned — the spec
> has no module production at all, and the module mechanism is Stage 7 of the implementation plan.
> The candidate shape, from the overview's §5.3 and Bracha's ban on imports (modules are
> dependency→export functions):

```
moduleDecl     ::= "module" pascalIdent ( "(" ␣ moduleParam ( "," ␣ moduleParam )* ")" )? ⏎ moduleBody

moduleParam    ::= pascalIdent ":" ␣ typeExpr

moduleBody     ::= ␣(4) moduleExport+

moduleExport   ::= pascalIdent ":" ␣ moduleEntry
                | pascalIdent ":" ␣ "data" ␣ variantList

variantList    ::= variantDecl ( ⏎ ␣(4) variantDecl )*

moduleEntry    ::= dataDecl
                | behaviorDecl
                | relationDecl
                | queryDecl

moduleInstantiation ::= pascalIdent ( ":" ␣ expr )*
```

---

## 4. Layout

Layout is a grammar-level concern in Lapis, not a post-pass. Two rules:

### L1 — Indentation

A block's contents are indented exactly one **indent unit** (4 spaces) more than the line that
introduces the block. Continuation lines are indented further.

```
indentUnit    ::= "    " (4 spaces)
```

The declaration/body/case-arm/body nesting is:

| Context                         | Column | Example            |
| ------------------------------- | ------ | ------------------ |
| Top-level declaration           | 0      | `data Color`       |
| Body of a declaration           | 4      | `Red Green Blue`   |
| Case arms / contracts in a fold | 8      | `Red -> "#FF0000"` |
| Multi-line case arm body        | 12     | `expr`             |
| A construction's later pairs    | 12     | `key: expr`        |

The last row is not a fourth tier: a construction continuing onto further lines uses the column of
the body it sits in. It appears in the table because it is the one place a line may continue, so it
is the one place a reader needs to know the column.

The implementation uses **P4P-style column-parameterised productions** (see
`src/surface/layout.ts`): no pre-pass, no token rewriting. Every block-introducing production takes
the child column as a parameter, and `spaces(n)` matches exactly `n` spaces.

Because the column is measured in spaces, **a tab is not whitespace in code position** (§2.7): a
file that mixes the two has no well-defined column, so the mix is rejected rather than resolved by
an assumed tab width.

### L2 — Newline

A newline separates body lines. Blank lines and comments are consumed between them. Both `\r\n` and
`\n` are accepted.

### Inline vs. indented bodies

A case arm's body may be inline (same line, after `->`) or indented (next line, deeper). The parser
tries the indented form first (longer match), then falls back to inline. A `<aux: …>` clause body
and a `map` transform's body take the same two forms.

**A construction's field pairs are the one form that may span lines.** Each pair may start on the
line that writes the variant name or on a following line, indented to the column of the body the
construction sits in — 12 for an arm body, a `map` transform body, or a clause body alike. The
column is exact, not merely deeper, so a pair at any other depth does not parse:

```lapis
fold roots <aux: #discriminant, out: QuadraticRoots>
    Coeffs :a :b :c -> Roots
        plus: (((b negate) + ((@aux discriminant) sqrt)) / (2 * a))
        minus: (((b negate) - ((@aux discriminant) sqrt)) / (2 * a))
```

That column is what L1 already means by "continuation lines are indented further": the pairs sit
where the body does. The rule is one sentence — every pair may begin a line at the body's column, so
the variant name and the first pair need not share a line. One restriction does follow, and it is
about a different production: a _keyword part_'s value does not continue. `x a: Empty` is a send,
not a construction, so `b: Empty` on the next line is a parse error — only a construction's pairs
continue.

> **Decided (overview §12.6).** An arm body is a single expression. There is no arm-level binding
> form — no `let … in`, no `name ::= expr` header, no initialised-slot block. An intermediate needed
> by one arm is a declared operation (a sibling `fold`, possibly companion via `<aux: …>`), which
> carries a declared type, a law set, and a cost summary that an anonymous local could not. See
> `examples/quadratic.lapis` for the worked case.

---

### 4.1 Why a case arm has no bound intermediate

An arm body's bindings are exactly the arm head's, and the arm head binds exactly the variant's
fields. Nothing else can be introduced — there is no `let … in`, no `name ::= expr` header, and no
initialised-slot block. In particular a fold's `in:` argument is **not** an arm binding: it is a
keyword the body reads directly, so the head does not name it.

**A fold arm's head is label-keyed: a binding names the field it fills.** `:name` is the shorthand —
the name **is** the field's — so `M :a :b` and `M :b :a` denote the same handler and the emitted
argument list is always the declaration's order. That is what makes reordering a head mean what it
reads like, and it is the same property a construction's selector has (§2.8). The two therefore
agree, which is what the marker was for.

**A rename writes the label.** `:name` states that the name is the field's, so a head that wants
another name says which field it means: `M a: x b: y` binds field `a` to `x` and field `b` to `y`,
in any order. A label the variant does not declare is `unknown-field`, because the label is a claim
and a wrong one is a typo; the shorthand makes no claim, which is why `:x` is not checked against
the field set.

**A `@name` binder is a machine parameter.** It names no field, so it is extra to the variant's
field count and carries no label; `M :a :b @in` binds two fields and the fold's argument. That is
also how an arm declares what its body may read (§2.9): the fold declaring `<para>` makes `@old`
available, and the arm that reads it writes it here.

**The declaration an arm is checked against is the fold's carrier's.** A `fold` is declared inside
the type it folds, so its carrier is fixed by where it sits, and a variant name is not unique across
carriers: two types may each declare `Push`, with different fields. An arm therefore resolves on the
carrier and on no other type, in resolution and in elaboration alike. Resolving against some other
declaration would destructure a variant the fold does not take, and the emitted handler would bind
slots the head never wrote — an arity nothing then checks (overview §12.83).

`_` discards a field without naming it, so a partial pattern is `Cons _ :rest -> rest` rather than
an abbreviated name. It is the only binder that introduces nothing, which is why it is the only one
that takes no marker (§2.2.1) — a discard is not an act of naming.

A bare `_` carries no name to be keyed by, so it discards the field **in the position it was
written**. `label: _` says which field it means (`Cons tail: _ head: :h`), which is the form a
reordered head needs.

A discard names nothing, so nothing can read it: a body that writes `_` is a parse failure, not a
reference to the discarded field. The slot it leaves is the emitter's to spell, and it prefers the
field's own declared name — but **not unconditionally**, because that name is one the author never
wrote and so could not have avoided colliding with. A handler binds one variable per slot and the
core's binding list is positional, so a repeated name binds the same variable twice and the body
then reads the _other_ slot: `X :b _` over `X a: … b: …` wants `b` for field 1, and spelling the
discarded slot `b` would silently make the body read field 2. The fallback is therefore chosen
against the names already bound in that handler (`freeBinderName`), exactly as the `in:` binder is.
The slot stays unreadable; the name it mints need not be unused elsewhere.

An arm that needs fewer values than fields writes `_` for each one it ignores. A head binds
**nothing else**: the fold's `in:` value is not one of its binders.

> **Scope.** This is the _fold_ arm's rule. An **unfold** arm binds the **seed**, which no variant
> declares, so its name was always the author's choice —
> `unfold FromArray <in: List> / Empty :arr -> arr isEmpty` binds the seed as `arr`. The marker
> makes that explicit rather than incidental: a seed binder is `:`-marked for the same reason a fold
> arm's is, and both are checked the same way (a repeat is `duplicate-binding`, a reserved name is
> `reserved-binding-name`). A fold arm's binders correspond to declared fields; an unfold arm's do
> not, but neither claims to name one.

**The `in:` argument is machinery-supplied and read from the body.** A fold that declares `in:`
receives the value under the name `in`, which the body reads directly:

```lapis
fold add <in: Self, out: Self>
    Zero -> @in
    Succ :pred -> Succ pred: pred
```

`in` appears in no arm head, exactly as `self` does not: both are names the machinery supplies and
the author only reads. The same word serves the spec record's key and a protocol default body's
scope (`elaboration.md` §3.3), so one name means one thing in all three positions — and because `in`
is a keyword, it cannot name a variant field, so no field can collide with it.

**The `in:` value is a lambda binding, not a handler binding.** The elaborated definition is
`λe:<declaring type>. λ<core-name>:<in-type>. fold_T e {…}` (`elaboration.md` §3.1), so the binder
encloses the whole fold and is visible in every arm's body. The handler's positional binding list
holds only the variant's fields — `Zero -> @in` emits `Zero() -> <core-name>`, because the value is
already in scope from the enclosing lambda and the core's `E-Fold` supplies no value for it (`lc.md`
§3.1). The `<core-name>` is not `in`: the core reserves that word (`LC_RESERVED_WORDS`, its
`let … in` delimiter), so elaboration chooses a core-legal spelling that also avoids the arm's own
field names.

**The same hazard applies to `aux`.** `referenceProd` takes `aux` as a keyword followed by a bare
`ident`, and it is tried before a plain identifier, so the operand is always read as an
**operation** — never as an arm binding that happens to share its name. Here the arm binds `size`
while the companion fold is also `size`:

```lapis
fold size <out: Any>
    Nil -> Nil
    Cons :head :rest -> Nil

fold f <aux: #size, out: Any>
    Nil -> Nil
    Cons head: size rest: r @aux -> (@aux size) /* the companion fold, not the binder */
```

An arm binding a value as `size` therefore has no way to read it as `size` inside `aux size` — the
operand only ever names an operation, and one the declaring type declares (§2.9). Unlike `in`, this
is not a name the language can reserve away: the collision is between an _operation_ name and a
_field_ name, both legitimate identifiers, and `aux`'s operand is syntax. A program whose auxiliary
fold and a field share a name needs one of them renamed (`overview.md` §12.26).

Two consequences follow, and both are enforced at resolution:

- **The names are the author's.** Each of the `variant.fields.length` binders is a `:`-marked name
  or `_`, and a repeat is `duplicate-binding` — the same rule every other binding site applies
  (§4.2). The names are checked for a repeat and for a reserved name, never compared to the
  declaration's: a binder that differs from the field's spelling is legal.
- **The count is exact.** An arm head binds exactly `variant.fields.length` names — no more, because
  the `in:` value is read from the body, and no fewer, because every field must be bound. A mismatch
  is `arity-mismatch` rather than a silently dropped binding.
- **One arm per variant.** A fold's handler list is a dispatch table keyed by constructor — `E-Fold`
  selects exactly one handler (`lc.md` §3.1) — and arm order carries no meaning (`elaboration.md`
  §10: arms are a total function from variants). A second arm for one variant makes it a first-match
  chain: the first wins, the rest are unreachable, and `T-Fold` still types them, so nothing else
  would report the dead code. It is `duplicate-arm`, and textual identity of the two bodies is no
  exemption. This is a _within-declaration_ rule; a child re-declaring an inherited arm is a
  different relationship (`surface-syntax.md` §4.1, "Extension semantics",
  [#86](https://github.com/lapis-lang/lapis-lang/issues/86)).

A repetition at any _other_ binding site is §4.2's rule, not this section's.

At most one `in:` is declared (`surface-syntax.md` §2.3: an operation takes the receiver and at most
one `in:` value), so a spec record repeating a key is `duplicate-spec-key` — `specRecord` is a
keyword list, and the second `in:` would otherwise be dropped without a diagnostic.

The motivating case is the quadratic formula, whose two roots share the discriminant and the `2a`
denominator. The discriminant is spelled as a **declared sibling operation** and fused into `roots`
via `<aux: …>`, rather than bound in the arm. The full worked file — with the result type, the
`sqrt` domain as a `demands:` contract, and the `Int`-pattern trap on `-b` — is
[`examples/quadratic.lapis`](../../examples/quadratic.lapis); the shape is:

```lapis
data Quadratic
    Coeffs a: Float b: Float c: Float

    fold discriminant <out: Float>
        Coeffs :a :b :c -> (b * b) - (4 * a * c)

    fold roots <aux: #discriminant, out: QuadraticRoots>
        demands @self -> self hasRealRoots

        Coeffs :a :b :c @aux -> Roots
            plus: (((b negate) + ((@aux discriminant) sqrt)) / (2 * a))
            minus: (((b negate) - ((@aux discriminant) sqrt)) / (2 * a))
```

> **Illustrative.** Nothing in this example resolves past its own annotations, and the arm head is
> the part that matters — `@aux` sits beside the fields because the body reads
> `(@aux discriminant)`, and the fold's `<aux: …>` key makes the companion _available_ without
> making it readable (§2.9). Every failure here is separately owned: `Float` is undeclared
> (`overview.md` §12.18), `QuadraticRoots` is undeclared, `Roots` names no declared variant, and
> `hasRealRoots`, `negate`, `sqrt` and the operators `+ - * /` are all operations no type declares.
> The example teaches the shape of a `<aux:>` fold, not a runnable program.

Two details in that snippet are load-bearing rather than stylistic. `b negate` is a **suffix** send,
never `- b`: a symbol at the start of a token introduces data, so `-3` is one `Int` token (the
`-?[0-9]+` pattern) and `- b` would be that pattern failing to match `b`. Prefix position belongs to
constructors, which is why a unary operation is written as a message. And the `demands:` clause is
how `sqrt`'s partiality is handled — the principal square root is undefined over the reals for a
negative radicand, so `roots` is callable only on a value with a non-negative discriminant, which
makes the precondition checkable instead of a silent domain error.

**This example is a target, not runnable code.** `Float` and `sqrt` are deferred by the prelude
([`prelude.md`](./prelude.md) §5.3) because `sqrt`'s domain restriction needs `demands:` and
contract elaboration is not in the surface implementation's first cut; `Float`'s language
(`-?[0-9]*\.[0-9]+`) is disjoint from `Int`'s, so adding it later costs no collision. The `Int`
arithmetic it also depends on has its own blocker
([#119](https://github.com/lapis-lang/lapis-lang/issues/119)).

This is strictly better than a local would be, on four counts that an anonymous binder cannot match:

- **Type.** `discriminant` is declared `out: Float`; a local would carry only the type of its
  expression, and the surface has no binder that could introduce one in the first place (there is no
  `let`, and no block literal).
- **Reuse.** It is callable elsewhere (`q discriminant`) instead of being scoped to one body.
- **Laws and cost.** As an operation it holds a place in `Ω`, so it can carry law claims and a
  memoized cost summary (`cost.ts`); a local has neither.
- **Identity under substitution.** `E-Op` keeps the named form through elaboration so operation
  identity survives inlining (`lc.md` §3) — the property the optimizer's law-aware passes need.

The corpus bears this out: across every worked example in `_docs/`, no arm body computes an
intermediate it needs twice, except the two-root case above, which `<aux: …>` already serves.

---
## 4.2 Every binding site introduces one name

A variant's fields, a fold arm's head, an unfold arm's seed, a contract clause's head, and a `map`
transform's parameter are all _declarations_, not assignments (`design-decisions.md` §"Program
shape and name introduction"). Each therefore introduces one name once, and a second introduction
in one scope is a resolution error naming its site:

| Site                  | Reason                 |
| --------------------- | ---------------------- |
| a variant's field     | `duplicate-field`      |
| a data field's type    | `invalid-field-type`   |
| an arm's binders      | `duplicate-binding`    |
| a clause's head       | `duplicate-binding`    |
| a `map` transform     | `duplicate-transform`  |
| an arm per variant    | `duplicate-arm`        |

The rule is the same one read at five places, not five rules. `invalid-field-type` is listed
beside them because it is reported at the same site, but it is a different judgment: the other five
reject a repeated *name*, while this one rejects a field's *type* — a `data` field must be the
recursive position `Family` or a different declaration, never the carrier itself (§2.5). §4.1 states the arm clause because an
arm is checked against its variant; the others are here because they need no variant to check
against. An arm's binders only became a real site when they stopped being the declaration's field
names (§4.1) — field names are distinct by construction, an author's `:`-marked names are not.

A `map` transform keeps a reason of its own (`duplicate-transform`) because what it names twice is
not a parameter but a **field**: a second transform for one field would replace the first, so the
key must be unique across the map. The transform's own binder has no repeat to report — one
transform binds one parameter — and two transforms may share a parameter name, because each is its
own scope (§4.3).

**A clause kind may repeat, and repeats conjoin — except `rescue`.** Several `demands` are clauses
of one precondition — every one must hold — not competing requirements, which is the rule Design by
Contract states for an assertion assembled from several clauses. `ensures` is
AND-composed the same way. So a second clause of those kinds narrows its group rather than
conflicting with the first, and the only ordering requirement is that a group's clauses sit
together, in §4.3's run order: `demands`, `ensures`, `demands` is `out-of-order-clause`, because the
second precondition would be stated after the postcondition it is meant to precede.

A `rescue` is a handler rather than a condition, so there is nothing for a repeat to conjoin: two
would be two candidates for one failure with no rule choosing between them. Recovery alternatives
live inside one handler, where `retry` and its budget are declared, so a second `rescue` is
`duplicate-rescue`.

A `map` transform's key is a binding site *and* a name that must denote something: it names a field
of the declaring type. A key naming a variant, another type's field, or nothing at all is
`unknown-field` — a map describes the fields it changes, so a key that matches no field would
describe nothing while the declaration still read as if it did.

**A name the language defines may not be introduced either.** `Family` and `Self` are the
carrier's μ-bound and the declaring type, and `in`, `self`, `old`, `prev` and `aux` are supplied by
the machinery (`elaboration.md` §4). Taking any of them at an author-chosen binding site is
`reserved-binding-name` — the same rule `RESERVED_DECLARATION_NAMES` applies to a declaration name
(`overview.md` §12.16), read from the other side. A **clause head** is the one exception, and it is
not a loosening: §4.5 makes the head a parameter list, so `self` there names the argument the
machinery passes in that position rather than borrowing a name from somewhere else. `Family` and
`Self` stay rejected at every site. A `map` transform's parameter and an arm's binders are chosen
by the author and read only inside their own item, so every machinery name reaches them.

**`self` is read in a clause and not in an arm or a transform.** A clause belongs to the operation,
and an operation has a receiver, so `demands self -> self size > 0` names the instance the operation
was sent to — read from the head's first slot, never invisibly (§4.5). An arm and a transform bind
values rather than receive one: an arm's binders are the values its variant carries and a
transform's binder is one field's current value, so neither has a `self` to be.
Writing it in either names nothing the emitter can spell, so it is rejected at the name instead of
surfacing later as one whole-definition type error.

**An arm head used to be exempt from this check by grammar, and the marker removed the exemption.**
Its binders were the declaration's own field names, and a field is an `ident` (`grammar.ts`), which
excludes every keyword — so none of these names was spellable. A `:`-marked binder is the author's,
so `X :self`, `X :in`, and `X :Family` all parse, and all of them would shadow the machinery for the
whole arm. They are now rejected where they are written.
---

## 4.3 The `map` production

```
mapDecl         ::= "map" ␣ ident specRecord? ⏎ mapBody
mapBody         ::= contractBlock? armBlock
contractBlock   ::= ␣(8) contractClause ( trivia contractClause )* gap
armBlock        ::= ␣(8) fieldTransform ( trivia fieldTransform )*
gap             ::= ( blank line | comment-only line )+ trivia
contractClause  ::= clauseKind ␣ clauseSlot* ␣ "->" ␣ armBody
clauseSlot      ::= ␣ name | ␣ "_"
fieldTransform  ::= ident ␣ ":" name "->" ␣ expr
```

`ident` is the field the transform rewrites (§2.2); the `:`-marked name binds that field's current
value inside the transform's body, so it is the author's and takes the marker (§2.2.1). That
parameter and, when the map declares `in:`, the keyword `in` are its scope, plus the whole-program
operation set (`elaboration.md` §4.4). The body is an expression, not a case arm: a map has no
variant in hand, which is what makes one transform apply at every variant declaring the field.

**A map takes the same contract set a fold does, in the same shape.** A map is an operation, so its
precondition, postcondition and recovery are declared the same way —
`clauseKind ␣ names ␣ "->" ␣
expr` — and a clause belongs to the map as a whole, never to one
transform. Two consequences follow from that, and both are grammar rather than a rule a pass
applies:

- **The clauses come first, as one block, separated from the transforms by a gap.** A clause set
  describes the operation, so it may not sit between two transforms. The gap is at least one blank
  or comment-only line; how many, and whether a comment appears, is free.
- **A clause needs no `:` and no `|`.** The arrow that separates an arm's head from its body
  separates a clause's head from its body too, so the two forms read alike. A clause head is a list
  of names the machinery supplies and may be empty — `demands -> expr` binds none. `|` does not
  appear in the form at all, so it has one role everywhere: the OR operator (§2.3).

The two item forms cannot be confused: a clause kind is a keyword and a transform's key is an
`ident` (§2.5), so `or(contractClause, fieldTransform)` needs no ordering and no lookahead. That
disjointness is the reason the three clause kinds are keywords at all — `demands self -> x` is
exactly the token sequence a transform named `demands` would have, so nothing else could separate
the readings. The ordering _within_ the clause block — `demands`, `rescue`, `ensures` — is a
resolution rule, not a parse rule (`elaboration.md` §5).

## 4.4 The `fold` production

```
foldDecl        ::= "fold" ␣ operationName specRecord? ⏎ foldBody
foldBody        ::= contractBlock? caseArmBlock
caseArmBlock    ::= ␣(8) caseArm ( trivia caseArm )*
caseArm         ::= armHead "->" armBody
armHead         ::= pascalIdent binder*  |  "_" binder*
binder          ::= ␣ ":" name  |  ␣ "_"
operationName   ::= ident | symbolicOp
```

`contractBlock`, `contractClause` and `gap` are §4.3's productions, unchanged — a fold and a map
share the contract form rather than each stating it, which is what makes a clause mean the same
thing on either operation. The only difference is the item that follows the gap: case arms here,
field transforms there.

The two bodies are therefore the same shape, and a clause sits at the same column in both:

```
fold size <out: Nat>
    demands @self -> Zero
    ensures @self @old @result -> result

    Zero -> Zero
    Succ :pred -> Succ :pred
```

A fold's arms are keyed by variant, so every variant of the carrier needs one (exhaustiveness),
while a map's transforms are keyed by field and say nothing about the fields they do not name
(`elaboration.md` §4.4). That difference lives in the item production, not in the block structure —
which is why the clause block is stated once.

```
map double <out: Box>
    contents :x -> x * 2
```

A `map`'s `out:` names the result carrier, and it may differ from the declaring type — a self-map
(`scale` on an integer list) names its own type, while a `toString` names a different one whose
shape mirrors the source's (`elaboration.md` §4.4). `Family` is never a result type. `in:` is one
extra argument, curried around the fold exactly as a fold's is, which is what `scale` needs for its
factor. No other key in the spec record is read by any pass.

---

## 4.5 A clause head names its kind's arguments

```
contractClause ::= clauseKind ␣ clauseSlot* ␣ "->" ␣ armBody
clauseSlot     ::= "@" machineName | "_"
```

**A clause head's slots are machine names, so they carry `@`.** The head is a binder position, so
juxtaposition inside it never means a send (§2.2.1); `@` says something further — that the name is
one the machinery supplies rather than one the author chose. `@old` is therefore the snapshot's
identity and is **not** renameable: `@snapshot` is `clause-name`, because a slot is identified by
its label, not by where it sits.

This is what makes `:in` and `@in` different things rather than two spellings of one. A fold writes
`in: <type>` in its spec record to declare the argument, and a clause head writes `@in` to receive
it; an author may separately have a _field_ called `in`, which an arm binds with `:in`. The two
never collide, because one is in the machine's namespace and the other is in the program's.

A clause's body is applied to the arguments the machinery passes it, so its head **is** that
argument list: one name per argument. The set is closed and per kind, and — because each name
identifies its argument — the head is compared as a **set**, so its order carries no meaning.

| Kind      | Slots                    | Applied to                                         |
| --------- | ------------------------ | -------------------------------------------------- |
| `demands` | `@self`                  | `demands_check(self)` (§5.1)                       |
| `ensures` | `@self` `@old` `@result` | `ensures_check(self, old, result, val)` (§5.2)     |
| `rescue`  | `@self` `@err` `@retry`  | `rescue_handler(self, err, args, retry_fn)` (§5.3) |

**The operation's `in:` argument is the last slot, and only where the declaration has one**, which
§5.2 spells `val`. `rescue` keeps `retry` last: a retry is not an argument the machinery passes but
the closure the handler returns, so it belongs where the body's result does, and the extra argument
sits before it.

```
demands @self -> self size > 0
ensures @self @old @result -> result size = old size + 1
rescue @self @err @in @retry -> err
```

**The slots are all required, including one a body does not read.** `rescue` declares `retry` in the
head whether or not its body retries — the head is the argument list, and an author may ignore an
argument. That is why the example above writes `retry` and then returns `err`: a handler that
declines to retry is a handler returning a fallback. Invoking `retry` needs an application form the
surface does not have (§5's "Surface application"), which is `overview.md` §12.104.

**Nothing in a clause is ambient.** A slot names an argument, so the head is the body's whole scope:
`self` is readable because the head wrote it, not because the clause kind supplies it somewhere
invisible. A head that names nothing makes no name readable, and `in:` being declared does not put
`in` in a clause body — the head has to write it. Writing the names is the point: the head is the
only place a reader can see what the body may use.

**Every slot is readable, and a `@`-slot takes a send.** The marker binds the name, so `@old size`
in the body is a **send to the snapshot** — the same shape as `@result size` — which is what
`elaboration.md` §5.2's application to `(old, result, val)` requires. A slot the head does not
declare is `unknown-operation`: `demands @self -> @old` has no snapshot to read.

**A clause body reads its slots and derives no prefixed read.** Every slot the head declares is
readable by the same `@name` it was declared with — `ensures @self @old @result -> @result` is the
canonical use — and a slot the head omitted is `unknown-operation`: `demands @self -> @old` has no
snapshot to read.

The three prefixed reads are the other half, and a clause has none. A read is a _value_ production
here, so `@old p` in a clause body would be the paramorphism read by its spelling; a clause runs
once per call rather than once per subterm, so it has no raw sub-node, no prior results and no
companion for one to name. The grammar therefore admits the bare `@old` slot in a clause and the
prefixed read in an arm, and each has exactly one derivation.

**A wrong head is reported, not reinterpreted.** The count is exact, because a head that is one
short leaves a slot unnamed and one that is over names an argument nothing passes. The **set** is
what a head is checked against, not the order: a slot's name is the machinery's, so `@old`
identifies the pre-call snapshot wherever it is written. `ensures @self @result @old` is therefore
the same clause as `ensures @self @old @result`, not a swap that reads the wrong argument — name to
argument is a total function and never consults position.

**What a clause head may declare is closed by kind; an arm head declares what its scheme provides.**
`ensures @self @old @result` is legal and `@extra` is `unknown-operation`; an arm head declares
`@in`, `@self`, and the reads its fold's spec record enables. The difference is what the name _is_:
a clause slot identifies which argument the machinery passes, so its set is fixed by `kind` and the
table above enumerates it, while an arm's parameters depend on what the declaration declares —
`<para>` enables `@old`, no scheme enables nothing. Both are the machine's namespace, and neither
admits an author name: `:h` in an arm binds a field, and a clause slot is not the author's to name.

**This is the construction rule read at a clause head.** A construction's selector names each slot
(`x: … y: …`), so it is order-insensitive (§2.8); so is a clause head, for the same reason — each
name identifies what it denotes. What IS reported is a name that is no slot at all (`demands err`),
and a slot no name covers (`ensures self old`). Those are the two ways a head can fail to denote the
argument list, and they are the only two.

**A wrong count is reported alone.** The set comparison needs one name per slot to be meaningful, so
a head whose length is wrong has no honest set to compare against and only the count is reported;
the message names the length it should have been and every slot in order, which is what an author
needs to fix the head. `duplicate-binding` and `reserved-binding-name` are separate checks over the
names themselves, so they can still appear beside a count error.

**`_` discards a slot, and discards the one it sits at.** It is the way to say "this argument exists
and I do not read it", and it introduces no binding: `_` is a token, never a name, so a body cannot
read it. Because it carries no name, it cannot identify a slot the way a name does — it covers its
own position, which is the one thing that is not a `:`-marked name's job.

Two rules from §4.2 still apply and are unchanged: a slot may not repeat (`duplicate-binding`), and
`Family`/`Self` may not name one (`reserved-binding-name`). A repeat is now the only positional
mistake a clause head can make, since a permutation denotes the same clause.

---

## 5. Implementation Status

Per-production, against the core in `src/core/` and the surface pipeline in `src/surface/`. The core
grammar is the abstract base `AbstractLC` (`grammar.ts`); the semantic passes are its subclasses
`LCTypeCheck` (`typing_grammar.ts`) and `LCEval` (`eval_grammar.ts`). The surface language uses a
_different_ shape, explained below the table.

| Production group                                                                                                                                                                                               | Status                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            |
| -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Core terms (`lc.md` §2.2)                                                                                                                                                                                      | **Implemented** — `lambdaProd`, `foldProd`, `unfoldProd`, `cofoldProd`, `letProd`, `variantProd`, `patternTokenProd`, `patternMatchProd`, `obsProd`, `appProd`, `opProd`, `typeAbsProd`, `typeAppProd`                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            |
| Types (`lc.md` §2.1)                                                                                                                                                                                           | **Implemented** — `typeProd`, `atomType`                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          |
| Surface layout (§4)                                                                                                                                                                                            | **Implemented** — `src/surface/layout.ts`: exact-column `spaces(n)`, newline-excluding `hws`/`hws1`, `lineEnd`, one-level block comments, and `trivia`. Column threading is a `@rule` method parameter, the engine's documented answer for context-sensitive grammars.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            |
| Surface expressions                                                                                                                                                                                            | **Partial** — `primary`, the three call forms, references, literals, spec records, and types are implemented in `src/surface/grammar.ts`. Not yet: array and record literals, contract-clause semantics (#110), and pattern-driven literals beyond the numeric subset. There is no special-value form (§2.4): `True`/`False` are ordinary variant references, so no emitter mapping is involved. **Consequences.** `properties`'s `recordLiteral` value shape has no production, so every law spelling in the corpus is a parse failure (overview §12.35). **Operation names are resolved** (§5's status row): a bare lowercase name is a **reference** and must be a binding in scope, while a name in an **operator, message, or keyword-part** position is a send and must be an operation some type declares — a binding is not a selector, so `pred bogus: Zero` and `pred pred` are both `unknown-operation`, several keyword parts are `selector-arity`, and a reference position remains `unknown-operation` for anything undeclared (§12.70, §12.103). The scope is per body — an arm binds its own head's fields, plus `self` and, when the fold declares one, `in` — and a forward reference stays legal because the operation set is collected whole-program. The emitted infix form still has no core production (§12.49), which is the emitter's question and not this pass's. **Constructor position is resolved** (§2.8): a bare or qualified name must denote a declared variant, and a construction's keyword sequence must equal the variant's declared field sequence (#84). A qualifier is checked against the named declaration's own variant set, and the emitted construction carries it — `#T Cₖ(…)` — so the named type is the value's carrier and the source of its slot order (overview §12.81, [#165](https://github.com/lapis-lang/lapis-lang/issues/165)). A qualified operation reference still has no grammar path and no core spelling (§12.39). Elaboration **names the carrier in every construction it emits**, whether or not the author wrote a qualifier — the emitting declaration's carrier when it declares the variant, else the single declarer, else the operation is rejected because no reachable type answers (overview §12.78, §12.94). A fold's `in:` value is the keyword `in`, read from the body (§4.1) and emitted as a curried lambda, so a two-argument operation's                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      |
| signature and its definition agree (§12.48); a structurally recursive one enters `Ω`, because its recursion is the fold's own induction (`lc.md` §5.2), while a self-call in an arm body is rejected (§12.50). |                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   |
| Reference position (§2.9)                                                                                                                                                                                      | **Partial** — `self`, `Family`, `Self`, `old f`, `prev f` and `aux d` all parse. `self` is `unknown-operation` in a fold arm and in a map transform, and is readable in a clause whose head binds it; the resolver also accepts it in an unfold generator, which is unreachable today because a data-body `unfold` has no production (`overview.md` §12.45). A scheme read's operand is now checked — `old`/`prev` take a binder in scope, `aux` an operation on the declaring type — and so is the fold's declared scheme. **Only the `@old` read has an encoding.** A `<para>` fold that declares `@old` and reads it installs, type-checks and computes — `@old f` elaborates to a projection of the handler's result/raw pair (`elaboration.md` §4.1). `@prev` and `@aux d` resolve but have no encoding: a `<histo>` fold reading `@prev` and an `<aux: …>` fold reading `@aux` are each reported `not-well-formed`, naming the missing encoding rather than failing as one whole-definition error. All three keys are inert until their read is written, so a fold declaring `<histo>` or `<aux: …>` without reading it is an ordinary fold (`overview.md` §12.87, §12.117).                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                |
| Spec records (§2.10)                                                                                                                                                                                           | **Implemented** — the key set is closed, and a key the record does not read is `unknown-spec-key` naming the nearest declared key. `in`/`out` take a type, `para`/`histo` are flags, `aux`/`inverse`/`distributive` take a `#name`, and the eight law kinds are claim keys whose argument shape follows from the kind. A law installs in `E` as `asserted`; nothing screens it yet (`elaboration.md` §6.1). There is no `properties:` key.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        |
| Surface declarations (§4, §5)                                                                                                                                                                                  | **Partial** — `data` with named variants and an in-body `fold` (declarations and case arms) are implemented. Not yet: `behavior`, `protocol`, `relation`, `query`, `io`; pattern members; `merge`/`scan`; `satisfies`. **Variant inheritance is implemented** ([#86](https://github.com/lapis-lang/lapis-lang/issues/86)): `data T <: Parent` builds a parent link, the child's variant set is the lineage's (a _set_ — a re-declared variant replaces the inherited entry, §4.1), an inherited variant constructs through the child, and `isSubtype(child, parent)` holds. Resolution enforces §4.1's remaining rules: `[<: Any]`/`[<: Nothing]` are `invalid-parent`, an ancestor cycle (including `data A <: A`) is `parent-cycle`, and a re-declaration that widens a field or adds one is `invalid-narrowing`. **A field's type must be the recursive position**: `Family` is the only spelling of "a value of the type being declared", and a field typed `Self` or the enclosing declaration's own name is `invalid-field-type` (§2.5), because a field over either is a closed sub-value and no fold over the type could recurse (§12.109, §12.110). A field naming a _different_ declaration stands — that is mutual recursion. **Fold inheritance is implemented**: a child's fold emits a handler for every variant in its lineage — its own arms plus the parent's, re-rendered against the child — so a child writes arms only for its new variants and may override an inherited one outright. An inherited fold must agree with the parent's `in:` presence and declared `out:`; a disagreement, and a variant no arm covers, are reported at the variant or the key rather than as a whole-definition failure. **The wildcard arm is implemented**: `_` covers every variant the named arms do not and is expanded at elaboration into one handler per uncovered variant, so it never shadows a named or inherited arm and binds no field. **`map` is implemented** — its production, result type, contract clauses and elaboration are pinned (§4.3, `elaboration.md` §4.4): a map emits a fold that rebuilds every variant with its named fields transformed, checks that each key names a declared field, curries a map's `in:` argument, rejects a map that transforms one field at two types, and takes the same contract set a fold does, written and placed the same way — the map is an operation a body may send to (§12.40, [#124](https://github.com/lapis-lang/lapis-lang/issues/124), [#186](https://github.com/lapis-lang/lapis-lang/issues/186)); **Consequences.** Elaboration **has a verdict** (§12.47, closed): each emitted operation is checked against its declared signature by the core's own `opWellFormedness`, and `elaborateProgram` returns `ok`, per-operation `errors`, and an `opRegistry` holding only the operations that passed — so every elaborated operation is an `Ω` entry, checked by one implementation. A fold's `in:` parameter is compared against the definition's by the same check, so a declaration whose `in:` names something other than what the emitted lambda takes is `not-well-formed` (§12.58). A fold's `out:` is **declared or inferred** (`elaboration.md` §1.3): a declared one is a premise on every arm, checked case by case so a disagreement names the arm rather than the σ fixpoint's `Any`, and an omitted one is inferred as the arms' LUB — an inference that lands on `Any` from disagreement is reported, not admitted (§12.61). A **structurally recursive** operation enters `Ω` like any other: data folds are bottom-up, so a recursive `Family` field arrives at its arm already folded and the recursion is the fold's own induction rather than a self-reference (`lc.md` §5.2; `prelude.md` §3.2's `add` installs and computes). What stays open is **identity**, not recursion: `Ω` is flat, so two types cannot both declare `size` (§12.50, [#152](https://github.com/lapis-lang/lapis-lang/issues/152)). A **self-call** in an arm body is the spelling the acyclicity rule rejects — it is not structural recursion and carries no termination argument, so it surfaces as `not-well-formed`. Contract-clause bodies are parsed and **resolved**, then reported: the head is a parameter list (§4.5) whose count is exact and whose names are compared as a **set** against its kind's slots — so nothing is ambient and a clause name is the argument it names, while a permutation denotes the same clause — and the body resolves in the carrier's variants and operations through a receiver — never an arm's bindings. **A clause head marks its slots with `:`**, the same binder list an arm head is, so `:old` binds the name and `old size` in the body is a send to the snapshot (§2.9, §4.5); an unbound slot is `unknown-operation`, exactly as `in` is. A clause body derives **no** prefixed read at all — the family is gated as one production (§2.9) — so a prefixed read is judged by its two premises only where an arm has a scheme to declare, with no clause exemption to reason about. The three kinds are checked for multiplicity and order (`invariant` is not one: it describes the instance, `elaboration.md` §5.4), and no clause elaborates yet, so a clause-bearing operation is `unevaluated-contract` and stays out of `ok` while still installing in `Ω`. |
| Modules (§3)                                                                                                                                                                                                   | **Not implemented** — Stage 7                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     |

**A rule change owns a corpus re-check.** The worked examples in this document and in
`elaboration.md`, `overview.md`, `surface-syntax.md` and `users/rationale.md` are checked by
`test/surface_grammar.test.ts`, which does two different jobs — and it is worth knowing which one a
change needs:

- The **spelling rules** are textual: a read keeps its `@`, a clause head keeps its `:` markers.
  They cover the fences that never reach the resolver, where a stale form still parses as something
  else.
- The **resolution verdict** is the resolver's own answer over every fence that parses, and it pins
  the reason counts, so a fence that starts failing a new way is reported. This is the check that
  catches a decided rule the examples predate, because that mistake has no distinctive spelling:
  `(@aux d)` is correctly marked and still rejected when the arm head declares nothing
  (`overview.md` §12.118).

A new rule therefore needs the second kind of check, not a new regex over spellings. When the pinned
counts move, the commit says which document changed and why.

### The hybrid architecture

The surface language is **parse-to-AST plus tree-consuming passes**, while the core stays a one-pass
executable grammar. Two requirements force the difference:

1. **Whole-program knowledge before elaboration.** A declaration's meaning depends on every other
   declaration — which variants exist, which operations are in scope — and the surface has no
   declaration ordering rule. A one-pass production cannot know a later declaration.
2. **A representation to elaborate _from_.** The message chain has no core counterpart, so the
   parsed form must be held while the target is constructed. The core's terms are themselves
   concrete syntax (`OpSig.definition`), so elaboration emits LC source text and the core parses it.

The pipeline (`src/surface/index.ts`):

```
surface source
     │  SurfaceParse              (executable grammar → surface AST)
     ├─ resolveProgram            (declaration table, reserved names, name resolution)
     ├─ elaborateProgram          (AST → DataType + Ω operations, as LC source)
     └─ LCTypeCheck / LCEval      (the core's one-pass grammar)
```

**Why the AST and not the `DerivationTree`.** `parseToTree` retains _where a `@rule` matched_, not
the shape of a production: a repeated production yields nested same-label nodes carrying partial
values (`many()` over a rule produces `[as] → [as] → [as] → [one]`), and a fixed-arity `seq` yields
one node with no children. A pass dispatching on those labels fires once per repetition and cannot
distinguish a partial value from a complete one. The AST is built by the productions' own semantic
actions, which see each production exactly once. `parseToTree` remains available — and is the right
vehicle — for spans, diagnostics, and unparsing (#34).

**The implemented keyword set** for the core is `<:`, `cofold`, `fold`, `in`, `let`, `match`,
`unfold`; the surface adds `data` and `fold`. `in` and `let` are the core's terminator and former,
**not** surface keywords: the surface grammar has no `let` production (§4).

---

## 6. Open Questions

The questions this grammar does _not_ settle, with their owning finding in
[`overview.md`](../overview.md) §12:

| #                                                         | Question                                                                                                                                               | Finding |
| --------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------ | ------- |
| 1                                                         | The generator-arm payload's collision with the greedy keyword-send collection — the arm body needs its own restricted production                       | §12.2   |
| 2                                                         | `\|` as the generator separator — reserve it, or pick `=>`?                                                                                            | §12.2   |
| 3                                                         | Variant qualification at construction — **decided** (`src/surface/grammar.ts`); the remaining open half is the bare default for an _inherited_ variant | §12.7   |
| 4                                                         | `scan`'s surface spelling                                                                                                                              | §12.20  |
| 5                                                         | The module system's surface grammar                                                                                                                    | §12.20  |
| 6                                                         | The symbolic operator character set (whether `:` is an operator character)                                                                             | §2.1    |
| 7                                                         | `Family`'s reservation in type position (decided, but unenforced in the core)                                                                          | §12.16  |
| 8                                                         | The string-escape vocabulary (`\n`, `\t`)                                                                                                              | §1.4    |
| 9                                                         | Pattern captures: capture-vs-type-reference disambiguation, delimited regions, `\|` in patterns, and slice gating                                      | §12.8   |
| 10                                                        | The user-declared pattern member's surface syntax (the mixed-carrier form)                                                                             | §12.4   |
| 11                                                        | The `aux` reference's read spelling (`aux d` vs. `aux #d`)                                                                                             | §12.26  |
| 12                                                        | Partial application (sections): supplying some of an operation's arguments — spelling, elaboration, and effect on the cost algebra                     | §12.27  |
| 13                                                        | The law argument's spelling: `identity:` wants a value, `#name` is a reference, and a protocol's identity is an operation                              | §12.32  |
| 14                                                        | Operation aliasing (`.as(...)`): no surface spelling, and a protocol is where two naming conventions must coexist                                      | §12.33  |
| **Closed (recorded here so the numbering stays stable):** |                                                                                                                                                        |         |

- **The conditional's branch arity** — there is no conditional. `ifTrue:ifFalse:` is retired: no
  declaration, no sugar. `Bool` appears in result position only, and branching is structural
  dispatch (fold arms on variants, `guard | payload` arms on unfold seeds). A decision over a value
  with no discriminating variants belongs in an unfold over a declared seed type — `take` is the
  worked case (`syntax-design.md` §"Behavior"). See also `elaboration.md` §10.
- **Surface application** (`expr expr` vs. a `value:` send) — there is **no application
  production**, and no surface receiver of function type either: a type is `atomType`, so no
  declaration can state one. Application is a **core** rule (a send to a function-typed receiver
  applies it, exactly as μ-types eliminate by `fold` and ν-types by observation), reached by
  elaboration rather than written.
- **The top-level definition form** (`name = expr`) — there is none; see §4 and overview §12.6.
- **Arm-level bindings** — there is no `let`/definition/initialised-slot form in any body; see §4.1.
- **The block literal** (`[params | expr]`) — retired.
- **Type variables and type parameters** — there are none, by design and permanently; see §4.1, and
  overview §12.29.
- **Protocol members** — the kind keyword is required and so is the member's type (a spec record, or
  the `#name` form for `merge`/`scan`); `fold` and `map` members admit a default body,
  `unfold`/`merge`/`scan` do not; a default body binds `self` and (when `in:` is declared) `in`, and
  is an expression rather than an arm list. See overview §12.30. `between:and:` is retired: a
  selector has at most one keyword part.

---

## 7. See Also

- [`surface-syntax.md`](./surface-syntax.md) — the narrative specification: lexical structure, the
  pattern language, precedence rationale, railroad diagrams, indentation strategy, worked examples.
- [`lc.md`](./lc.md) — the core calculus: grammar, typing rules, evaluation rules, soundness.
- [`elaboration.md`](./elaboration.md) — the surface→core mapping this grammar's productions feed.
- [`grammar-as-semantics.md`](./grammar-as-semantics.md) — the implementation architecture: grammar
  subclassing as compiler pipeline.
- [`language-design.md`](./language-design.md) — the staged implementation plan this grammar is
  written against.
- [`../overview.md`](../overview.md) — the 10,000ft view: the language in one document, with the
  sanity-check findings this grammar defers to.
