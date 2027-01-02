# Lapis Surface Syntax

> **Status:** Draft v0.1. This document specifies the surface syntax of Lapis: lexical structure,
> expression precedence, declaration forms, and the indentation strategy. Railroad diagrams are
> rendered as Mermaid flowcharts. The executable core grammar lives in
> [`src/core/grammar.ts`](../../src/core/grammar.ts); this document is the human-readable
> specification that the grammar implements.
>
> The **consolidated EBNF** for the surface language is `src/surface/grammar.ts` (its header is the
> production set; the `@rule` methods are the executable form). This document is the narrative.
> Where they disagree on the _shape_ of the syntax, the code wins.

## 1. Lexical Structure

### 1.1 Character Classes

| Class   | Definition      | Used for                 |
| ------- | --------------- | ------------------------ |
| `digit` | `0-9`           | Numeric patterns         |
| `alpha` | `a-z A-Z _`     | Identifier tails         |
| `alnum` | `a-z A-Z 0-9 _` | Identifier continuations |

`_` is an `alpha` but never an identifier's **first** character, so a name may contain one and may
not begin with one. A lone `_` is its own token — the discard — described in §1.2.

### 1.2 Identifiers

| Class                      | Pattern                            | Used for                                           |
| -------------------------- | ---------------------------------- | -------------------------------------------------- |
| `ident` (camelCase)        | `a-z` `alnum*` (head is lowercase) | Field names, operation names, spec keys, variables |
| `pascalIdent` (PascalCase) | `A-Z` `alnum*` (head is uppercase) | Variant names, type names, unfold constructors     |
| `discard`                  | `_`                                | An arm head's discarded field (see below)          |

Keywords are reserved and cannot be used as identifiers. The grammar checks word boundaries (next
char after keyword must not be `alnum` or `_`) to prevent `dataFoo` from matching `data`.

`_` is a token, not a name. It has three positions and one meaning in each: as a binding in a head
it **discards** the slot at that position (`Cons _ :rest -> rest`); as an arm head by itself
(`_ -> …`) it is the **wildcard arm** over an open variant set, which parses and is reported pending
comb inheritance; and in **term position** it is reserved and unspellable, so `x + _` and
`Point x: 3 y: _` fail to parse. The form it is held for there is partial application via sections
(`(op arg …)`); that decision either adopts this token or leaves it unused.

Because `_` is no identifier, no field, operation, spec key, or clause binding can be named `_`.

### 1.3 Pattern-Matched Data Types

Base types are eliminated (see [`design-decisions.md`](../design-decisions.md) §"No base types").
`Int`, `String`, `Bool`, etc. are `data` types with pattern-matched or named constructors. The lexer
is driven by `data` declarations: each pattern constructor is a lexical rule.

**Pattern language** (restricted regular fragment with type references):

| Construct         | Syntax               | Example             | Matches                                |
| ----------------- | -------------------- | ------------------- | -------------------------------------- |
| Character literal | any non-special char | `a`, `-`            | that character                         |
| Any character     | `.`                  | `.`                 | any single character                   |
| Character class   | `[...]`              | `[0-9]`, `[a-fA-F]` | one char in the set                    |
| Negated class     | `[^...]`             | `[^"]`              | one char NOT in the set                |
| One or more       | `+`                  | `[0-9]+`            | one or more of the preceding           |
| Zero or more      | `*`                  | `[^"]*`             | zero or more of the preceding          |
| Optional          | `?`                  | `-?`                | zero or one of the preceding           |
| Counted — exact   | `{n}`                | `#[A-F0-9]{6}`      | exactly n of the preceding             |
| Counted — min     | `{n,}`               | `x{2,}`             | n or more of the preceding             |
| Counted — range   | `{n,m}`              | `#[0-9]{1,3}`       | between n and m of the preceding       |
| Type reference    | `<TypeName>`         | `<Char>`, `<Int>`   | match the pattern of another data type |
| Escape            | `\`                  | `\+`, `\.`, `\<`    | literal special char                   |

**Metacharacters** (must be escaped when meant literally): `+ * ? [ ] \ . < > { }`.

**Counted repetition semantics — the SET reading.** `p{n,m}`'s language is the union of the inner's
powers Pⁱ for i ∈ [n..m]: each power is the inner's string set concatenated i times, the union
DEDUPS overlapping powers (`a?{2,3}` holds each string once even though P² = P³ for a nullable inner
— the per-variant sum would double-count), and the per-length profile reads off the merged set. The
sugar desugars at parse: `{0,}` → `*`, `{1,}` → `+`, `{0,1}` → `?`, `{1}` → the inner itself; the
residual shapes become one `repeat` node (min ≥ 2 or a bounded max). Exactness is by construction —
the counts and the enumeration share one set-closure walk, so the certificate's two derivations
agree for `{n,m}` exactly as they do for `*`. A closure past the counting budget declines loudly
(the honest bound).

**Practical limits — definition size AND match reach.** Two hygiene caps bound a user-defined
pattern, both loud at their edges:

1. **Definition size: 80 characters.** A pattern's SOURCE is capped at
   `MAX_PATTERN_SOURCE_LENGTH =
   80` characters (`pattern_lang.ts`); the parse edge rejects
   anything longer, naming the limit. The bound is a hygiene cap, not a semantic one — it is
   INCLUSIVE (a pattern of exactly 80 characters parses). A pattern beyond that length is
   unmaintainable to spell correctly (escape accounting, canonical-source identity, review
   legibility), and a lexical rule that genuinely needs more belongs in a second declared variant
   (alternation-by-variant is the fragment's own decomposition tool). The counted postfix keeps real
   lexical rules far under the cap: `#[A-F0-9]{6}` (11 characters) says what a 20+-character
   hand-written expansion would say, and more legibly.

2. **Match reach: 80 characters of consumed text.** An open-ended pattern (`[0-9]+`, `x{2,}`,
   `.*`-shaped forms) does NOT license an unbounded match: a pattern may consume AT MOST
   `MAX_PATTERN_SOURCE_LENGTH` characters from the input — the same 80-character bound. The
   rationale is the token's downstream cost: the token's size is its text length (the counting
   equations, the enumeration's per-length classes, the certificate's coefficients all scale with
   it), so an unbounded reach would let a single 10 GB token into a source file — past every budget
   the algebra declares. The counted postfix is the tool for large-but-bounded classes:
   `#[A-F0-9]{6}` consumes exactly 6, `x{2,80}` consumes up to 80 — a pattern whose reach needs more
   than 80 characters is declaring a token no source file should carry. (Enforcement edge: the LC
   core's token routes carry the canonical pattern source as the text — a pinned, bounded value —
   and the surface lexer that applies this cap at match time is the surface elaboration's scope; the
   cap is stated here as language fiat so the lexer's contract is already fixed.)

**Excluded:** alternation `|` (use multiple variants), groups `()`, anchors, backreferences. Flat
patterns compile to a DFA; type references (`<TypeName>`) make the pattern language context-free
(handled by the lang-forma engine's lazy `DelayedExp` recursion).

**Character universe:** `.` and character classes range over **code points 0–127 (ASCII)**. This is
a one-line language fiat, not a per-type declaration: the universe fixes what `.` matches and what a
negated class excludes, which in turn fixes the counting equations for pattern types (e.g. `.`
counts exactly 128 single-character strings; `[^"]` counts 127). Unicode widening is a later,
separate decision — widening changes every such count, so it must be made consciously, once, in one
place. Patterns may still mention code points above 127 only via escape sequences if widening lands;
today a non-ASCII literal inside a pattern is rejected loudly.

**Whitespace and patterns:** patterns match contiguous characters. A pattern may consume whitespace
if its structure includes it (via `.`, `[^...]`, classes containing space, or delimited regions like
`"..."`). Whitespace that no pattern consumes is a token boundary. Undelimited patterns (like
`[0-9]+`) naturally exclude space; delimited patterns (like `"<Char>*"`) naturally include it. This
is standard lexer behavior — no special rule needed.

**Anchoring:** patterns must start with a specific literal character or character class (not `.*` or
`*` or `?`). A pattern starting with `.` is allowed only if preceded by a literal delimiter (e.g.,
`".*"` is fine; bare `.*` is rejected). This prevents a pattern from matching everything from any
position.

**No reserved-head patterns:** a pattern's **leftmost-matchable set — computed from its AST, not its
source — must exclude `A-Za-z` and the reserved literal heads `'` and `"`**, and its **reserved
two-character prefix language** must exclude the comment pair: a pattern whose matchable strings can
begin with `/*` is rejected. The reserved set is computed exactly as the delimiters are lexed — the
single-character heads (`'`, `"`) as the FIRST character's matchable set, the comment pair as the
possible two-character PREFIX (`/` at position one whose next matchable character is `*`): a pattern
like `/*` or `[^0][*]`-led shapes that could spell a comment opener are rejected, while a slash-led
pattern that can never begin `/*` (e.g. `/[0-9]`) remains legal. Letter-initial matches are reserved
for the grammar's other forms (identifiers, keywords, named variant construction); the quote
spellings are reserved for the value forms and the `/*` prefix for the comment form (§1.4: string
values `"..."`, char values `'...'`, comments `/* ... */`). The check is computed, not syntactic,
from the pattern AST's per-position first-sets (the same walk `isResolvableAndAnchored` runs):
`[0-9]?[a-z]+` source-starts with a digit class, but its language contains letter-initial strings
(the optional digit can be absent) — rejected. `#[0-9A-F]{6}`'s leftmost set is `{#}` — accepted.
Rejected loudly at declaration; pinning and grammar work tracked in
[#85](https://github.com/lapis-lang/lapis-lang/issues/85) (with `_docs/overview.md` §12.11).

**Disambiguation:** longest match wins; declaration order breaks ties. Named constructors take
precedence over patterns when both could match.

**Lexer priority:** patterns > operators > identifiers. Within each phase, longest match wins.

**Default (built-in) data types and their patterns** — derived from [`prelude.md`](./prelude.md) §2,
which is the single definition site:

| Type     | Pattern(s)                 | Example         | Notes                                                  |
| -------- | -------------------------- | --------------- | ------------------------------------------------------ |
| `Char`   | `'.'`                      | `'a'`, `'7'`    | Any single character; the first data type              |
| `String` | `"<Char>*"`                | `"hello"`       | Double-quoted sequence of Chars (type reference)       |
| `Int`    | `-?[0-9]+`                 | `-3`, `42`      | Signed integer, one pattern covering both signs        |
| `Bool`   | `True` and `False` (named) | `true`, `false` | Named constructors, not patterns                       |
| `Nat`    | none (named)               | `Nat Succ …`    | Peano: `Zero`, `Succ pred: Family` — no pattern member |

User-defined types (e.g., `Complex`, `Rational`) declare their own patterns. The built-ins are
**examples-shaped here in their VALUE spellings** — a Char value is spelled `'a'` (§1.4's quoted
forms), and Char's PATTERN is the quoted form `'.'` too: the delimiters are part of the pattern, so
the pattern matches its own example and the quote heads stay reserved (§1.3's `'`/`"` ownership
rule). Escape handling inside quoted values (`\n`/`\t` vs the delimiter escapes only) stays open —
see §9.1.

`Int` is a single pattern, not two: `-[0-9]+` and `[0-9]+` would be two pattern members claiming the
same token language where one suffices, and a lone `-?[0-9]+` is what makes `Int` the sole owner of
the integer lexeme space.

**Elimination (pattern-matched fold):** a fold over a pattern-matched data type eliminates the
token, not a variant. The annotation names the pattern-matched carrier — a registered `DataType`
carrying pattern members (e.g., the `IntPat = -?[0-9]+` pattern type, distinct from a variant-based
`data` type; a variant-carrier fold takes the §4.1 form instead). In the LC core's concrete syntax
the handler head re-spells the constructor — the same `match("p")` form the introduction uses — and
the body references the fixed binding `match` (the matched token, typed at `Token`); there is no
binding-list position (a pattern has no fields):

```lapis
fold [IntPat] tok { match("-?[0-9]+") -> toNumber(match), ... }
```

The handler's pattern must be declared on the fold's carrier (the same gate the introduction form
runs — anchored, resolvable, declared), exhaustiveness covers every declared pattern keyed
canonically, and dispatch compares the token's canonical source. See [`lc.md`](./lc.md) §5.2b
(T-FoldMatch) and §3.1 (E-FoldMatch). The surface language's declarative fold form (§5.1) elaborates
to this form when the carrier is a pattern type.

`toNumber` is illustrative, not declared: turning a matched token into a runtime number is part of
the machine-numbers gap ([#119](https://github.com/lapis-lang/lapis-lang/issues/119),
[`prelude.md`](./prelude.md) §5.5). The handler's shape — one arm per declared pattern, `match`
bound at `Token` — is what this section pins; what the body does with the token is the fold author's
business.

### 1.4 Comments

Comments are `/* ... */` — a C-family block form, **one level deep**: the first `*/` ends the
comment, so an inner `/*` is ordinary text and prose may not contain the close delimiter at all.
There are no escape sequences inside comments. Dropping nesting is what buys the scanner a single
derivation per position; the alternative is a grammar whose content alternation overlaps its opener,
which is exponential in the number of delimiter runs (`surface-grammar.md` §2.6, `overview.md`
§12.80).

Comments are **metasyntax**: they are consumed at statement boundaries before any token phase (the
precedence whitespace already has — §6.4), and they are present in no term of any semantic grammar.
They cost nothing: no token, no budget, and no node in any AST — the production is reachable only
from the line-end and between-items positions, so a program's AST is identical with and without a
comment.

A comment's **position is its grade**:

- **Trailing** (following an expression on the same line) — a _result annotation_: a record of what
  that expression produces. Documentation-grade; the language never checks it. The checker is the
  future doc-example harness (evaluate the fragment, compare the record), not the compiler —
  comments are consumed at statement boundaries and appear in no semantic grammar. In-source claims
  about results route to contracts (`ensures:`/`invariant:`/`demands:`), which are the language's
  own claim forms — and which are documented in advance of their elaboration (`elaboration.md` §5,
  `prelude.md` §5.1), so a clause is resolved and reported today rather than run.
- **Own-line** (above a construct) — a _prose comment_: it describes the construct below it (the
  next declaration or body line at greater-or-equal indent). The example's first line shows the
  prose grade: it describes the expression below; the second line's trailing comment is the result
  annotation grade.

```lapis
/* the toHex fold, applied to the Red singleton */
Color Red toHex            /* "#FF0000" */
```

**String and character values** — the value spellings are disjoint from comments: strings are
double-quoted (§1.3's built-ins, `"<Char>*"`; a `"` inside is `\"` — the same delimiter-escape
convention the LC core's `match("p")` form uses), and characters are single-quoted (a Char value is
`'a'`, exactly one character; `'\''` escapes a quote). The delimiter escapes (`\"`, `\'`) are pinned
here; whether the fuller escape vocabulary (`\n`, `\t`) lands at the `Char` level or in the fold
handler that processes the matched token stays open — §9.1 decides that, and §1.3's value table
spells the quoted forms the surface language recognizes.

### 1.5 Keywords

| Keyword     | Purpose                                |
| ----------- | -------------------------------------- |
| `data`      | Data type declaration (μ-type)         |
| `behavior`  | Behavior type declaration (ν-type)     |
| `protocol`  | Protocol declaration (qualified type)  |
| `relation`  | Relation declaration (data + span)     |
| `query`     | Query declaration (behavior + cospan)  |
| `io`        | IO declaration (Mealy machine)         |
| `fold`      | Fold operation (catamorphism)          |
| `unfold`    | Unfold operation (anamorphism)         |
| `map`       | Map operation (field transformation)   |
| `merge`     | Merge operation (deforestation)        |
| `scan`      | A fold's every partial result          |
| `satisfies` | Protocol conformance clause            |
| `self`      | Current instance (always in scope)     |
| `in`        | A fold's `in:` value (read in an arm)  |
| `Family`    | Recursive self-reference in data       |
| `Self`      | Corecursive self-reference in behavior |
| `old`       | Raw pre-fold sub-node (paramorphism)   |
| `prev`      | Previous fold result (histomorphism)   |
| `aux`       | Auxiliary fold result (zygomorphism)   |

### 1.6 There Are No Special Values

There is no reserved spelling for a value. A literal is whatever text a declared pattern matched
(`surface-grammar.md` §2.4), and every other value is a **declared variant**: `true` and `false` are
`Bool`'s `True` and `False`, and a null value would be a declared variant such as `Nil`. A program
writes the variant's own name — `Bool True` when the type has to be named, `True` when it does not —
exactly as it writes any other constructor.

The names `nil`, `true`, and `false` therefore have no reserved meaning. Each of them lexes as an
ordinary `ident` (`true`, `false`, `nil` are lowercase) and elaborates as an **operation
reference**, so none of them is a value: a program that has not declared the name emits a reference
to nothing (`overview.md` §12.69). This is the same rule that keeps a name the corpus teaches from
being accepted silently — the surface has no type variables and no value variables, so every name
must denote a declaration.

> **Open (§12.70, [#154](https://github.com/lapis-lang/lapis-lang/issues/154)).** Operation
> references are the one name position resolution does not walk, so an undeclared operation name is
> reported by the core as "the definition does not type-check" rather than at its own span. The rule
> is enforced; only the diagnostic is downstream.

## 2. Expression Precedence

Expressions use three operation-application forms with three precedence levels between form _types_
(unary > binary > keyword) and **uniform precedence within binary messages** (all binary operators
have the same precedence, evaluated left-to-right).

### 2.1 Precedence Table

| Level       | Production    | Message type                          | Associativity      | AST Node |
| ----------- | ------------- | ------------------------------------- | ------------------ | -------- |
| 1 (lowest)  | `keywordExpr` | Keyword calls                         | Left               | `Call`   |
| 2           | `binaryExpr`  | Binary calls (all symbolic operators) | **Left (uniform)** | `BinOp`  |
| 3 (highest) | `unaryExpr`   | Unary calls                           | Left               | `Call`   |
| —           | `primary`     | literals, refs, records, parens       | —                  | various  |

**No application level.** There is no `expr expr` production. A surface type is `atomType` — a name,
never a shape — so the surface has no receiver of function type and application never appears as a
surface send; it is a **core** rule reached by elaboration (§3.1).

**Uniform binary precedence:** ALL binary operators (`+`, `-`, `*`, `/`, `<`, `<=`, `=`, `,`, `&`,
`|`, etc.) have the same precedence. `1 + 2 * 3` parses as `(1 + 2) * 3 = 9`. Explicit parentheses
are required for mathematical grouping: `1 + (2 * 3) = 7`. This follows the Smalltalk model: binary
calls are simply operation applications, and the language does not assign one higher priority than
another. See [`design-decisions.md`](../design-decisions.md) §"Symbolic operation names".

**Symbolic operation names:** Binary operators are fold names. They can be symbolic (`+`, `*`, `<`,
`<=`, `<+>`, `<>`) or named (`add`, `mul`, `lessThan`). Symbolic operators are recognized by longest
match among declared operators. Multi-character operators (`<=`, `==`, `<>`, `<+>`) are supported.
Operation names are contiguous non-whitespace sequences of the operator characters
`+ - * / < > = ! ? & | , .` — the set is closed and pinned in
[`surface-grammar.md`](./surface-grammar.md) §2.3. They can never be patterns — they're in a
different lexical context (expression level, not pattern level).

**Grouping characters are not operator characters.** Parentheses, square brackets and braces are
core syntax (`( expr )` grouping, `t[τ]` type application, fold/cofold handler braces), so a name
containing one would collide with the syntax around it and maximal munch would swallow the
delimiters — `(+)` would lex as a single name. Angle brackets are inside the operator set (`<+>` is
a legal name); the rest are outside it.

**Position discriminates data from operations:** Symbolic characters in prefix position (start of
token) are pattern-matched constructors (data introduction). Symbolic characters in infix position
(between whitespace-delimited tokens) are symbolic operations (folds/elimination). The lexer
alternates between "expecting a token" (prefix — try patterns > identifiers > named constructors)
and "expecting an operator" (infix — try operators > identifiers for named operations).

### 2.2 Railroad Diagram: Expression Hierarchy

```mermaid
flowchart TD
    expr --> keywordExpr
    keywordExpr --> kw_op["binaryExpr (key: arg)+"]
    keywordExpr --> binaryExpr
    binaryExpr --> bin_op["binaryExpr op unaryExpr"]
    binaryExpr --> unaryExpr
    unaryExpr --> unary_chain["unaryExpr ' ' ident"]
    unaryExpr --> primary
    primary --> prim_data["pattern-matched data (Int, String, ...)"]
    primary --> prim_ref["self / Family / Self / old f / prev f / aux f"]
    primary --> prim_paren["( expr )"]
    primary --> prim_pascal["PascalIdent (VariantRef)"]
    primary --> prim_ident["camelCase ident  (a binder, else an operation reference)"]
```

**Note:** The `binaryExpr` production is a single level — all binary operators parse at the same
precedence, left-associative. The previous 6-level ladder (`orExpr` through `consExpr`) is collapsed
into one level.

### 2.3 Calls (Operation Application)

Lapis uses three operation-application forms with three precedence levels:

**Unary messages** (tightest bind, no arguments):

```lapis
Color Red toHex
instance size
nats first
```

Parses as: `((Color Red) toHex)` — left-to-right chain of unary sends. Each name is a declared
operation: `toHex` and `size` as `prelude.md` declares them, and `first` rather than the field's own
name `head`, because a field is not a selector (`elaboration.md` §2.5).

**Binary messages** (uniform precedence, left-to-right):

```lapis
a + b * c          /* parses as (a + b) * c — uniform precedence */
a + (b * c)        /* explicit grouping required for mathematical precedence */
3+4j < 1+6j        /* Complex pattern tokens, then binary <  */
```

All binary operators (`+`, `-`, `*`, `/`, `<`, `<=`, `=`, `,`, etc.) have the same precedence. There
is no operator hierarchy. Binary operators are fold names — symbolic (`+`, `*`) or named (`add`,
`mul`) — recognized by longest match among declared operators.

**Keyword messages** (lowest precedence, multi-argument, collected greedily):

```lapis
stack append: 3
nats take: 5
```

A keyword send is `receiver key1: arg1 key2: arg2 ...`. The selector is the concatenation of the
keyword parts: `take:`, `append:`. **A selector has one keyword part at most**, because an operation
takes the receiver and at most one `in:` value. The grammar still collects keyword parts greedily,
so a two-part spelling parses as one call — it simply names no operation and fails on arity.

**Message chain rule** (from `src/core/grammar.ts`):

```
messageChain = primary (unarySuffix* keywordSuffix?)?
unarySuffix  = ' ' ident
keywordSuffix = (' ' ident ':' ' ' expr)+
```

A primary followed by zero or more unary suffixes, optionally followed by a keyword suffix. If
keyword suffixes are present, they collect all `key: arg` pairs greedily into a single
`KeywordCall`.

### 2.4 Railroad Diagram: Message Chain

```mermaid
flowchart LR
    primary --> unaryLoop{"' ' ident"}
    unaryLoop -->|yes| unaryLoop
    unaryLoop -->|no| kwCheck{"' ' ident ':' ' ' expr"}
    kwCheck -->|yes| kwLoop{"more key:arg?"}
    kwLoop -->|yes| kwCheck
    kwLoop -->|no| done["KeywordCall"]
    kwCheck -->|no| done2["UnaryCall chain / primary"]
```

## 3. Composite Expressions

### 3.1 Function Values (no block literal)

There is **no block literal**. `[params | expr]` is not a production of the surface language, and
nothing in the grammar introduces an anonymous binder.

A function value has type `σ → τ` — the operation's curried `FunType` chain, not a prelude name —
but that type is read from `Ω` rather than written, since `typeExpr` is `atomType`:

```lapis
double                    — the function value (an operation reference)
Int double                — the same, qualified by its declaring type
```

**A function value cannot be passed.** Because no declaration can state a function type, there is no
surface position that receives one: an operation reference names a function value, and the core
applies it by juxtaposition, but no `in:`, field, or result can be of function type. See
`src/surface/grammar.ts` (function values).

**Why the literal goes away.** A block literal is an anonymous binder, and every other binder the
language had was already removed (no top-level definition form, no `let … in`, no arm-level binding
— overview §12.6, `design-decisions.md` §"Program shape and name introduction"). A block literal is
the last one, and it buys nothing that a declared operation does not: the reference form carries a
declared type, a set of law claims, membership in `Ω`, and a memoized cost summary (`lc.md` §2.2,
`E-Op`), none of which an anonymous lambda has.

**Where blocks used to appear, and what replaces them:**

| Site                                 | Was                       | Now                                       |
| ------------------------------------ | ------------------------- | ----------------------------------------- |
| Contract clauses (`demands:` etc.)   | `demands: [guard]`        | `demands:` on its own line, indented body |
| `map`'s transform                    | `map f <…> [params \| e]` | `field param -> body` — field-keyed       |
| A transformed codata observer (§4.4) | `<in: transform Block>`   | a field-keyed `map` transform             |
| Call-site callback                   | `xs map: [n \| n * 2]`    | the same arm form as a `fold`             |

**Under-application is an error.** `xs append` where `append` takes an `in:` argument is an arity
error, never a silent function value — the uniform-access getter/method split (§2.3) is unchanged.
Partial application (a function value of fewer arguments than the operation's arity) has no
production yet; see overview §12.27 and [#109](https://github.com/lapis-lang/lapis-lang/issues/109).

### 3.2 Record `(key: val, ...)`

Inline record / named-argument record. Used for specs, named-argument construction, and Mealy
machine state transitions.

```lapis
(x: 3, y: 4)
(commutative, associative, identity: (Num N: 0))
```

```mermaid
flowchart LR
    lp["'('"] --> ws --> entries{"ident ': ' expr (', ' ident ': ' expr)*"}
    entries -->|yes| ws2 --> rp["')'"]
    entries -->|empty| ws3 --> rp
```

**AST:** `Record(entries: RecordEntry[])` where `RecordEntry(key: string, value: Node)`

### 3.3 Spec Record `<key: val, key, ...>`

The spec record appears after a fold/unfold/map name. Entries are either `key: value` or bare flags
(boolean presence).

```lapis
<out: Int>
<in: Any, out: Bool>
<para>
<histo, out: Int>
<aux: #length, out: Int>
<out: Self, distributive: #sum>
```

```mermaid
flowchart LR
    lt["'<'"] --> ws --> entries{"specEntry (', ' specEntry)*"}
    entries -->|yes| ws2 --> gt["'>'"]
    entries -->|empty| ws3 --> gt
    specEntry --> kv["ident ':' ws expr"]
    specEntry --> flag["ident (bare flag)"]
```

**AST:** `Spec(entries: SpecEntry[])` where `SpecEntry(key: string, value: Node | null)`

**Recognized spec keys:**

| Key          | Value                       | Meaning                                |
| ------------ | --------------------------- | -------------------------------------- |
| `in`         | `typeExpr`                  | Input parameter with type              |
| `out`        | `Type`                      | Output/return type                     |
| `para`       | (flag)                      | Paramorphism — `old field` available   |
| `histo`      | (flag)                      | Histomorphism — `prev field` available |
| `aux`        | `#foldName` or `(#f1, #f2)` | Zygomorphism — auxiliary fold result   |
| `properties` | `(prop1, prop2, ...)`       | Algebraic property annotations         |

**Elaboration note:** entries in `properties` elaborate to algebraic contract claims — intrinsic
laws (`associative`, `commutative`, `identity: E`, `idempotent`, `involutory`) about one operation,
and relational laws (`distributive: #opName`) between two operations. The elaborated representation
keeps the two categories distinct (different axiom schemas, different screening arities); the
surface syntax is deliberately uniform. See [`elaboration.md`](./elaboration.md) §6.1. Also note:
parser associativity (this document's left-associative grouping for binary operators) is a syntactic
convention — it is independent of algebraic associativity declared via `properties`, which licenses
the optimizer to reassociate.

## 4. Declaration Forms

### 4.1 `data` — Algebraic Data Type (μ-type)

```lapis
> The block below is **meta-notation, not Lapis** — `TypeName`, `Type1`, `Seed` and
> `ProtocolName` are placeholders for a type the author writes, and `...` is an ellipsis. It is
> deliberately left as a `lapis` fence so it highlights, which is why the drift probe reports
> those names: they resolve to nothing by design. Every other fence in this document is source
> the implementation accepts.

data TypeName [<: Parent]
    Variant1 field1: Type1 field2: Type2
    Variant2
    ...
    fold opName <spec>
        Variant :field -> body
        ...
    unfold ConstructorName <in: Seed>
        SeedVariant field: seed -> field: value ...
        ...
    map opName <spec>
        field :value -> body
        ...
    merge opName <#op1, #op2>
    scan derivedName <#opName>
    satisfies: ProtocolName
```

> **Each body item is keyed by a different thing, and that is what the shape says.** A `fold` arm is
> keyed by a **variant** and yields a result. An `unfold` arm is keyed by a **seed variant** — the
> seed type's own, not the type being built — and its body supplies the declaring type's fields
> together with the next seed for each recursive one (`overview.md` §3.2, `lc.md` §5.4's
> `T-Unfold, data`). Keying on the seed is what makes the unfold **total at compile time**: a seed
> always is one of its type's variants, so one arm per variant covers every seed, and no expression
> decides anything. A `map` transform is keyed by a **field**, not a variant, which is why one
> transform reaches every variant declaring that field.

```mermaid
flowchart TD
    kw["'data '"] --> name["PascalIdent"]
    name --> parent{"' <: ' PascalIdent?"}
    parent --> nl["newline"]
    nl --> body["indented body lines"]
    body --> bodyItem["variant / fold / unfold / map / merge / satisfies"]
    bodyItem --> more{"newline + body line?"}
    more -->|yes| bodyItem
    more -->|no> done["DataDecl"]
```

**Body items** (each indented by 4 spaces under the `data` header):

| Item      | Starts with                | Grammar production |
| --------- | -------------------------- | ------------------ |
| Variant   | PascalCase identifier      | `variantDecl`      |
| Fold      | `fold` + camelCase name    | `foldDecl`         |
| Unfold    | `unfold` + PascalCase name | `unfoldDecl`       |
| Map       | `map` + camelCase name     | `mapDecl`          |
| Merge     | `merge` + camelCase name   | `mergeDecl`        |
| Satisfies | `satisfies:` + PascalCase  | `satisfiesClause`  |

**AST:** `DataDecl(name, parent, body: DataBodyItem[])`

**`satisfies: ProtocolName` asserts conformance**, which is a typing fact rather than a value: the
declaration emits no operation and no constructor for it. The claim is checked at elaboration, after
the type's own operations are installed, in the order declared → inherited → default → error
(`elaboration.md` §3.7). A claim naming something that is not a declared protocol is
`unknown-protocol`; a requirement the type provides nothing for is `missing-operation`; and a
same-named operation of the wrong kind is `kind-mismatch`.

**The prototype spells this as a phase-one structural key** (`[satisfies]: [Monoid, Ordered]`),
beside `[extend]`. Lapis keeps it a body item: the same claim, in the same place as the members it
is checked against.

**Extension semantics** (when `parent` is present — comb inheritance, single parent):

- **Variant inheritance.** The child's variant set is the parent's variant set plus its own.
  Inherited variants are constructible through the child (`Child ParentVariant`) and the resulting
  values are members of both the child and the parent type. The membership direction is asymmetric:
  every child value is a parent value (wherever the parent is expected, the child may appear), but a
  parent value is _not_ a child value. Declaring a variant name that exists in the parent (or any
  ancestor) is an error unless the declaration is a valid field narrowing (below).
- **Fold inheritance.** An operation declared on the parent works on the child. The child
  re-declares the operation with arms only for its new variants (override-mode extension —
  polymorphic recursion; recursive positions dispatch through the extended operation). The child may
  also override an inherited arm outright — one variant, one handler, and the child's wins.

  The dispatch is resolved **at elaboration**, not at run time (`elaboration.md` §9.1): the emitted
  handler list is total over the combined variant set, so the core keeps its static, variant-keyed
  `fold` and exhaustiveness remains a typing premise. An inherited arm is re-rendered against the
  child, so `Family` and `Self` in it mean the child — a recursive field arrives as the child, not
  as the parent.

  A child fold inherits only from an ancestor that declares a fold **of the same name**, and the two
  must agree on the `in:` parameter's presence and on a declared `out:` — an inherited arm is typed
  against the parent's signature, so a child that changes either must declare every arm itself. A
  variant introduced by an ancestor that declares no such fold therefore has no handler anywhere and
  is reported as an uncovered variant.

- **The wildcard arm.** An arm whose head is `_` covers every variant the fold's named arms do not,
  sharing one body. It is a **fallback**, so a variant any named arm covers keeps that arm —
  including one inherited from an ancestor. It binds nothing: it matches variants whose field lists
  differ, so it has no fields to destructure, and a head naming one is an error. The expansion is
  part of elaboration rather than a run-time test, so exhaustiveness stays a static premise
  (`elaboration.md` §9.1's choice, applied here).
- **Field narrowing (covariant re-specification).** A child may re-declare an inherited variant,
  specifying a (possibly partial) field record:
  - Each re-specified field's type must be a subtype of the parent's field type (covariant);
    widening is rejected.
  - The child may not introduce fields absent from the parent's spec.
  - Unmentioned fields are inherited unchanged.
- **No `Any`/`Nothing` extension.** `[<: Any]` is rejected (every data type is already an implicit
  subtype of `Any`); `[<: Nothing]` is rejected (the bottom type has no subtypes).

### Construction and qualification

A construction names its variant and spells its fields as **named arguments**:

```lapis
Point2D x: 1 y: 2
Point2D y: 2 x: 1      /* the same value — the names bind, the order does not */
```

Each `field: value` pair binds that field by name, so the order the pairs are written in carries no
meaning. This is what named arguments are for: the caller says which slot a value fills, and
`Point2D y: 2 x: 1` is the same construction as `Point2D x: 1 y: 2`, not a different one. A
variant's field names are unique within it, so there is no ambiguity to resolve — the two spellings
denote one value.

A construction is valid **iff** it names every declared field exactly once and nothing else. An
omitted, duplicated, or undeclared field leaves a slot unbound or a value with no slot, and is
rejected. Order is not part of that check.

The core's construction is positional — `Cᵢ(t₁, …, tₙ)` — so **elaboration emits the arguments in
declaration order**, resolving each name to its slot. That mapping is the whole point: the surface
is order-insensitive, the core is positional, and elaboration is where the one becomes the other.

A construction may also name the type whose constructor is meant — `Point Point2D x: 1 y: 2`. **Bare
is the default; qualification is disambiguation**, and it does two distinct jobs:

- **Collision.** Two types with no ancestry relation declaring the same variant make the bare form
  ambiguous, and the qualifier selects.
- **Selecting the constructing type.** The qualifier names the type that _declares_ the constructor.

A parent and a child that both declare a variant are **not** a collision: the child's declaration is
the parent's, narrowed (above). Which type constructs a bare _inherited_ variant is not decided in
this section — see [overview §12.7](../overview.md) and
[#86](https://github.com/lapis-lang/lapis-lang/issues/86).

A construction in expression position is checked by resolution, which reports an unknown name, an
ambiguous one (naming every candidate), a bad qualifier, or a mismatched selector. See
[`surface-grammar.md`](./surface-grammar.md) §2.8 for the rule and its diagnostics.

### 4.2 `behavior` — Final Coalgebra (ν-type)

```lapis
behavior TypeName [<: Parent]
    observer1: <out: Type>
    observer2: <in: ParamType, out: Type>
    ...
    fold opName <spec>
        _ observations -> body
    unfold ConstructorName <spec>
        observer -> generator
    map opName <spec>
        observer -> transform
    merge opName <#op1, #op2>
```

Observers are declared as `name: <spec>` (a field with a spec record as its type). The `Self`
keyword in an observer's spec declares a continuation (lazy self-reference).

**AST:** `BehaviorDecl(name, parent, observers: Field[], body: BehaviorBodyItem[])`

### 4.3 `protocol` — Qualified Type

```lapis
protocol ProtocolName [<: Parent]
    fold opName <spec>
    fold opName <spec>
        demands @self -> …
        default expression
    map opName <spec>
```

Protocol members are operation **signatures**: the kind keyword is required, and so is the member's
type — a spec record. **Only `fold` and `map` are admitted** in this version. `unfold`, `merge` and
`scan` are absent because a member is an obligation on _every_ conforming type, and no `data` body
can declare any of the three (they have no body-item production); a member of one of those kinds
would be an obligation nothing could ever discharge. They return when their declarations do
(`surface-grammar.md` §4.6). A member with an indented body below it supplies a default
implementation; one without is abstract (required).

**A member's name is an `operationName`** — camelCase or a symbolic run — because both admitted
kinds are reached through an instance. The kind therefore does not change the name's spelling, and a
member may be a symbolic operator exactly as a `data` body's `fold` may be.

**The member's record is its signature, and conformance compares it.** A conforming type must
declare an operation of the same name whose **kind**, **arity** and **declared types** agree with
the member's: a `map` does not satisfy a `fold` member, a getter does not satisfy a member declaring
`<in: …>`, and `out: A` is not satisfied by `out: B` for unrelated types. Each disagreement is
reported separately (`kind-mismatch`, `arity-mismatch`, `signature-mismatch`) — `elaboration.md`
§3.3.

**The record is closed**, exactly as a `data` body's is (`surface-grammar.md` §2.10): a key a member
does not read is `unknown-spec-key`, so the retired `properties:` and a plain typo share one
diagnostic.

A default body is an expression rather than an arm list — a protocol cannot see its conformers'
variants, so a default composes operations over `self`. It may read `self` and, when `in:` is
declared, `in`, and **may be preceded by a contract clause block**, separated from the body by a
blank or comment-only line exactly as a `fold`'s is:

```lapis
protocol Ordered <: Eq
    fold compare <in: Self, out: Bool>
        demands @self -> @self equals: in
        @self equals: in
```

Those clauses are parsed and reported as `unevaluated-contract`, like a fold's: no clause elaborates
yet (`elaboration.md` §5).

**AST:** `ProtocolDecl(name, parent, members: ProtocolMember[])`

### 4.4 `relation` — Span-Structured Data

> **Declined for this version.** A `relation` elaborates to a `data` type plus four auto-generated
> operations (`origin`, `destination`, `closure`, `reachableFrom`, `reachingTo`) that Lapis has not
> decided are `Ω` entries or an accepted runtime library — a decision about what an operation _is_,
> not about this declaration's shape. The form below is the intended state, not one the compiler
> accepts; writing it is a parse failure.

```lapis
relation RelationName
    Variant1 from: Type to: Type
    Variant2 hop: Family rest: Family
    fold origin <out: Type>
        ...
    fold destination <out: Type>
        ...
```

A relation is a `data` type with two required fold operations (`origin` and `destination`) that
project each variant to its endpoints. The join invariant for recursive variants is auto-generated.

**AST:** `RelationDecl(name, variants: Variant[], folds: FoldDecl[])`

### 4.5 `query` — Cospan-Structured Behavior

> **Declined for this version**, for the same reason as `relation`: `explore()` is auto-generated,
> and whether it is an `Ω` operation or a runtime library is undecided. Writing one is a parse
> failure.

```lapis
query QueryName
    observer1: Type
    observer2: Type
    ...
    unfold ConstructorName <spec>
        observer -> generator
```

A query is a `behavior` type with cospan projections (`output`, `done`, `accept`) that name the
observer fields serving each coalgebraic role. The `explore()` operation is auto-generated.

**AST:** `QueryDecl(name, observers: Field[], unfolds: UnfoldDecl[])`

### 4.6 `io` — Mealy Machine

> **Declined for this version.** An `io` transition function returns a record with the next state
> and an output, and the calculus has no record or product type (`elaboration.md` §9's record below
> is a proposal with no prototype antecedent either: the JS DSL spells a Mealy machine as a function
> returning `{init, request, respond}`, not as a declaration (`overview.md` §12.121). Writing this
> form is a parse failure.

```lapis
io MachineName
    stateField1: Type
    stateField2: Type
    ...
    StepName :binding -> (state: newState, output: value)
    ...
```

IO programs are Mealy machines: state fields + PascalCase step handlers. Each step handler binds the
current state and returns a record with the next state and output.

**AST:** `IoDecl(name, stateFields: Field[], arms: CaseArm[])`

## 5. Fold/Unfold/Map/Merge Declarations

### 5.1 Fold Declaration

```lapis
fold opName <spec>
    [contractClause]
    [contractClause]
    Pattern :bindings -> body
    Pattern :bindings -> body
    ...
```

Contract clauses — `demands`, `ensures`, `rescue` — appear **before** the case arms and **as one
block**, separated from them by at least one blank or comment-only line. A clause is written
`keyword names -> expression` — the same arrow a case arm uses, so the two forms read alike — and it
needs no colon and no other separator:

```lapis
fold pop <para, out: List>
    demands @self -> self size > 0
    ensures @self @old @result -> result size = old size - 1

    Empty -> Error signal: "Cannot pop empty stack"
    Push :value :rest -> value , @old rest
```

**`invariant` is deliberately not among them.** An invariant describes the _instance_ — "a `Stack`
never has negative size" holds of the type, not of one operation — so it is declared once at the
declaration's own level and checked around every operation, rather than being restated on each
(`elaboration.md` §5.4). A clause belongs to an operation; an invariant belongs to the type.

A clause's head is the **argument list its body is applied to**, so it binds one name per argument
the machinery passes, in order — `self` for a `demands`, `self old result` for an `ensures`,
`self err retry` for a `rescue`, with the operation's `in:` argument last where it declares one.
Nothing is ambient: the head is the body's whole scope, so `self` is readable because the head wrote
it, and an empty head makes no name readable. `_` discards a slot the body does not use. Writing a
different name, or the wrong number, is reported rather than reinterpreted (`surface-grammar.md`
§4.5).

The body is an expression, inline after the arrow or indented on the next line one column deeper
than the clause (like a multi-line case arm). Clauses are declarative rather than a case of the
fold, so they may not be interleaved with the arms and they apply to the operation as a whole — the
blank line is what makes that visible.

Their order is fixed: `demands`, `rescue`, `ensures`, which is the order the machinery runs them in
(`elaboration.md` §5.5). A kind may repeat, and repeats of one kind sit together: a second `demands`
is a further clause of the same precondition and every clause must hold, so it narrows the
requirement rather than competing with it. Splitting a group — `demands`, `ensures`, `demands` — is
`out-of-order-clause`, because the second precondition would be stated after the postcondition it
precedes. `rescue` cannot repeat (`duplicate-rescue`): it is a handler, so alternatives belong
inside one handler, where `retry` lives.

Each case arm is `VariantName :binder1 :binder2 -> body`, where each binder is a name the author
chose (camelCase, or a keyword where a name position admits one) marked with `:`, or `_` (the
discard, §1.2). Position ties binder _i_ to field _i_, so the names need not match the declaration's
— see `surface-grammar.md` §2.2.1 and §4.1. The body is either inline (same line after `->`) or
indented on the next line.

```mermaid
flowchart TD
    kw["'fold '"] --> name["camelCase ident"]
    name --> spec["<spec>?"]
    spec --> nl["newline"]
    nl --> line["indented line"]
    line --> contract{"contractClause?"}
    contract -->|yes| cline["demands/ensures/rescue: <body>"]
    cline --> more{"newline + line?"}
    contract -->|no> arm["caseArm"]
    arm --> more
    more -->|yes| line
    more -->|no> done["FoldDecl"]
```

**Case arm:**

```mermaid
flowchart TD
    pat["PascalIdent"] --> bind{"' ' binding (' ' binding)*?"}
    bind -->|yes| binds["ident or '_'"]
    binds --> arrow1["' -> '"]
    bind -->|no> arrow2["' ->'"]
    arrow1 --> inline["expr (same line)"]
    arrow2 --> nl["newline + deeper indent"]
    nl --> block["expr (indented)"]
```

**AST:** `FoldDecl(name, spec, contractClauses, arms: CaseArm[])`

### 5.2 Unfold Declaration

Same structure as fold, but:

- Name is PascalCase (constructor name)
- No contract clauses (v0 — contracts on unfolds are checked at observation time)
- Arms are generators: `observer -> generatorExpr`

**AST:** `UnfoldDecl(name, spec, arms: CaseArm[])`

### 5.3 Map Declaration

```lapis
map opName <spec>
    [contractClause]
    [contractClause]

    field param -> body
    ...
```

A map is **field-keyed**: each line names one field and binds that field's current value, and every
field it does not name — and the variant itself — is copied. That is what makes it different from a
fold that happens to rebuild, and what lets one transform apply at every variant declaring the
field. It is not the case-arm form; a map has no variant in hand. `out:` names the result carrier
and may name a different type whose shape mirrors the source's (`toString`), so a field's type may
change (`elaboration.md` §4.4, `surface-grammar.md` §4.3).

A map is an operation, so it takes the **same contract set** a fold does, written the same way and
placed the same way: one block before the transforms, separated from them by a blank or comment-only
line. A clause describes the map, not one transform, so it may not sit between two of them.

```lapis
map bump <out: Nat, in: Nat>
    demands @self @in -> @in notZero

    pred p -> p add: in
```

**AST:** `MapDecl(name, spec, contractClauses, transforms: FieldTransform[])`, where a transform is
`{field, param, body}` and a clause is `{kind, bindings, body}` — the same record a fold's clauses
use.

### 5.4 Merge Declaration

```lapis
merge opName <#op1, #op2, ...>
```

Composes named operations into a single fused operation. The references are symbol literals
(`#name`).

**AST:** `MergeDecl(name, foldNames: string[])`

## 6. Indentation Strategy

### 6.1 Fixed 4-Space Indent Unit

Lapis uses significant indentation with a fixed 4-space indent unit. This replaces explicit
delimiters (`{...}`, `begin...end`) for declaration bodies and case tables.

### 6.2 Column-Parameterised Productions

The grammar (in `src/core/grammar.ts`) implements indentation via **P4P-style column-parameterised
productions** — no pre-pass, no token rewriting. Every block-introducing production is a `@rule`
method accepting `col: number` (the child column):

```typescript
@rule foldDecl(col: number): Parser<S['foldDecl']> {
    const childCol = col + INDENT;  // INDENT = 4
    const armLine = this.seq(this.spaces(childCol), this.caseArm(childCol))
        .map(([, a]) => a as CaseArm);
    // ...
}
```

`spaces(n)` matches exactly `n` space characters via recursion, cached per `n` by the `@rule`
decorator. This means:

- `spaces(4)` matches exactly 4 spaces
- `spaces(8)` matches exactly 8 spaces
- Each is a separate memoised parser node

### 6.3 Indentation Levels

| Context                         | Column | Example            |
| ------------------------------- | ------ | ------------------ |
| Top-level declaration           | 0      | `data Color`       |
| Body of a declaration           | 4      | `Red Green Blue`   |
| Case arms / contracts in a fold | 8      | `Red -> "#FF0000"` |
| Multi-line case arm body        | 12     | `expr`             |

### 6.4 Newline as Statement Separator

Newlines separate statements and body lines. The grammar matches `\r\n` or `\n`. Blank lines and
block comments (`/* ... */` — §1.4) are consumed between body lines.

### 6.5 Inline vs Indented Bodies

Case arms support two body forms:

**Inline** (single expression on same line):

```lapis
Red -> "#FF0000"
```

**Indented** (expression on next line, deeper indent):

```lapis
Point2D :x :y ->
    (x squared + y squared) sqrt
```

The grammar tries the indented form first (longer match), then falls back to inline.

## 7. Special References in Expressions

| Reference    | Syntax         | Meaning                                | AST Node    |
| ------------ | -------------- | -------------------------------------- | ----------- |
| `self`       | `self`         | Current instance (always in scope)     | `SelfRef`   |
| `Family`     | `Family`       | Recursive self-reference in data       | `FamilyRef` |
| `Self`       | `Self`         | Corecursive self-reference in behavior | `CoSelfRef` |
| `old field`  | `old` + ident  | Raw pre-fold sub-node (paramorphism)   | `OldRef`    |
| `prev field` | `prev` + ident | Previous fold result (histomorphism)   | `PrevRef`   |
| `aux fold`   | `aux` + ident  | Auxiliary fold result (zygomorphism)   | `AuxRef`    |

These are parsed in the `primary` production, before regular identifiers, so `old`, `prev`, `aux`,
`self`, `Family`, and `Self` are reserved as keyword-like references.

## 8. Complete Example

```lapis
/* A stack — Empty or a value and the rest of the stack. */
data Stack
    Empty
    Push value: Any rest: Family

    fold size <out: Int>
        Empty -> 0
        Push _ :rest -> 1 + rest

    fold peek
        Empty -> Empty
        Push :value -> value

    fold pop <para>
        Empty -> Empty
        Push :value :rest -> value , @old rest

    unfold FromArray <in: List>
        Empty :arr -> arr isEmpty
        Push :arr -> arr notEmpty | value: arr first rest: arr tail
```

The three trailing annotations below are §1.4's grade rule in action — each records its expression's
result: one push, two deep. They are **documentation fragments**, not source: a program's top level
is declarations only, so the values they describe are named at the call site rather than bound by a
definition form (§12.6, §12.21 of [`overview.md`](../overview.md)).

```lapis
Stack Push value: 3 rest: (Stack Push value: 2 rest: Stack Empty)
        /* then: size 2, peek 3, pop [3, Push(value: 2, rest: Empty)] */
```

Result annotations are trailing comments; prose comments above a declaration describe what follows.
`pop`'s `<para>` makes `old` available — the original sub-value _before_ folding. The complete
reserved-word list is in the keyword table (§1.5): nothing here depends on a keyword this example
does not declare.

## 9. Open Questions

1. **String escapes.** Strings are now pattern-matched data types (`String = μ α. "<Char>*"`).
   Escape sequences (`\n`, `\t`, `\"`, `\\`) would need to be handled in the `Char` pattern or in a
   separate escape sub-pattern. Need to decide: add escapes at the `Char` level, or handle them in
   the fold handler that processes the matched token.

2. **Negative integer literals.** `-42` is a pattern-matched constructor of `Int`. The pattern
   `-[0-9]+` matches the negative form directly, so `-42` is a literal, not an operation
   application. `a - b` (subtraction) and `-42` (negative literal) are disambiguated by **position
   alone**: a symbol at the start of a token is a constructor, and between whitespace-delimited
   tokens it is an operation. There is no prefix operation form to confuse it with — negation is the
   suffix send `b negate`.

3. **Uniform binary precedence and `,` (cons).** With uniform binary precedence, `a + b , c` parses
   as `(a + b) , c` (left-to-right). This is the same as every other binary operator. The question
   of whether `,` should have different precedence is moot under the Smalltalk model — it doesn't.
   Users must use parentheses if they want different grouping.

4. **Keyword send ambiguity with specs.** A spec record `<out: Int>` uses `:` inside angle brackets,
   while a keyword send `append: 3` uses `:` in message position. The grammar disambiguates by
   context (specs only appear after fold/unfold/map names), but this is fragile. Consider whether a
   different spec syntax would be cleaner.

5. **Multi-line expressions.** An expression is one line, with two exceptions: an arm body (or a
   clause body, or a `map` transform body) may be indented on the next line, and a **construction's
   field pairs** may each begin a line at the body's column (`surface-grammar.md` §4). Every other
   long expression is broken up by **declaring** its pieces as sibling operations — a fold can be
   consumed by another fold, and `<aux: …>` fuses a companion computation into the same traversal
   (see the `quadratic`/`discriminant` example in
   [`examples/quadratic.lapis`](../../examples/quadratic.lapis)). There is no arm-level binding form
   (`overview.md` §12.6) and no general continuation operator. Is the pair list the right place to
   stop, or does a long _operation chain_ need one too?

6. **Indented bodies inside nested contexts.** A declaration body (a fold arm, a contract clause, a
   map arm) contains an expression that may itself be an indented body. The child column is the
   body's own: an arm body sits at 12, and a construction nested in it continues at 12 as well, so
   the nesting adds no new column (`surface-grammar.md` §4). What remains open is a _keyword part_'s
   value, whose continuation has no column of its own — `x a: Empty` cannot put `b: Empty` on the
   next line. (The block literal is no longer one of these contexts: it is not a production — §3.1.)

7. **Pattern constructors with captures (decided conceptually; pinning in
   [#85](https://github.com/lapis-lang/lapis-lang/issues/85)).** Pattern constructors support named
   captures (`<name: TypeName>`) that extract sub-matches as typed fields. E.g.,
   `Rect <real: Int>\+<imag: Int>j` for `Complex`, where `real` and `imag` are bound in fold
   handlers. Conceptually sound (pattern = parser, captures = semantic values). #85 owns the surface
   spelling, handler-schema, and capture-reading work; the fold arm-keying rule is decided in
   `_docs/overview.md` §12.10 (constructor-name keying; single-pattern types may key on the type
   name binding `value : Token`).

   Resolution note (mixed carriers + merged fold): the merged fold's two handler schemas — a variant
   arm binding its fields, a pattern arm binding `match : Token` — are the boundary a capture would
   collapse (a capture arm binds named sub-matches INSTEAD of the whole token). Captures stay
   deferred; the counted-repetition `{n,m}` semantics landed without them (the set reading, see
   §1.3), and a capture design would need to coexist with the counted postfix — a capture's
   `<name: T>` inside a counted range is undefined as of this change.
