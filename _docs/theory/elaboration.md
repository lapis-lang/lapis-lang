# Lapis Elaboration: Surface → Core

> **Status:** Draft v0.1. This document defines the elaboration (desugaring) from the Lapis surface
> language to the Lapis Core (LC) calculus defined in [`lc.md`](./lc.md). Every surface construct
> maps to a core term. The surface is rich (six declaration forms, specs, contracts,
> recursion-scheme modifiers); the core is small (μ/ν types, fold, unfold, observation, lambda,
> bounded polymorphism).
>
> **Implementation status.** What runs is `data`, a fold declared in its body, construction, and the
> reference/application/message-chain forms — §3.1 and §2.1–§2.5's literal, reference,
> function-value and selector rules — together with a `<para>` fold that declares `@old` and reads
> it: its reads encode to terms the core accepts, and such a fold installs, type-checks and computes
> (§4.1). `<histo>` and `<aux: …>` are **partially** there: their keys parse, resolve, and are inert
> until their read is written, but §4.2 and §4.3 have no encoding, so a fold that reads `@prev` or
> `@aux` is reported `not-well-formed` with a message naming the missing encoding rather than
> failing as one whole-definition error. Everything else here (the other five declaration forms,
> `map`/`merge`/`scan`, contracts, properties, `<:>`) is the intended translation and has no surface
> production yet. `surface-grammar.md` §5 is the authoritative implementation table; where a section
> here says more than that table, this document is stating the target. A section whose target is
> unreachable is marked where the gap is a surprise.
>
> **A rule change owns a corpus re-check.** The examples in this document are part of the corpus
> `test/surface_grammar.test.ts` checks, and that check is what catches a section whose prose moved
> ahead of its examples — the defect this document's own `<para>` guidance illustrated
> (`overview.md` §12.118). Stating a rule here means updating the examples that show it, and the
> corpus resolution verdict is the evidence that the two agree. That verdict covers resolution only:
> a claim about what _elaborates_ is not checked by it, so it must be verified against the code
> before it is written here.

## 1. Elaboration Principles

### 1.1 Surface vs Core

The **surface language** is what the programmer writes: `data`, `behavior`, `protocol`, `relation`,
`query`, `io`, `fold`, `unfold`, `map`, `merge`, `scan`, specs, contracts, `properties`, message
sends, case arms.

The **core calculus (LC)** is what the compiler type-checks and evaluates: μ-types, ν-types, variant
construction, fold, observation, unfold, cofold, lambda, application, bounded type
abstraction/application, let, subsumption.

Elaboration is a **syntax-directed translation** `ℰ : SurfaceAST → CoreTerm` that:

1. Resolves names (variant references, operation names, protocol names).
2. Inserts coercions (subsumption via `T-Sub`).
3. Desugars sugar (relation → data, query → behavior, io → Mealy record).
4. Elaborates contracts to `Result`-typed terms.
5. Elaborates recursion-scheme modifiers to fold/unfold combinations.

### 1.2 Elaboration is Type-Preserving

**Goal:** If the surface program type-checks, the elaborated core program type-checks, and the types
are preserved:

```
If  Γ ⊢_surface s : σ   then   ℰ(Γ) ⊢_core ℰ(s) : σ
```

This is the **type-preservation theorem** for elaboration. It ensures that the type checker only
needs to handle the core calculus, not the full surface language.

**The pipeline enforces it, it does not defer it.** Elaboration has a verdict: `elaborateProgram`
returns `ok`, a per-operation `errors` list, and an `opRegistry` holding only the operations that
hold up. Each emitted operation is checked against its declared signature by the core's own
`opWellFormedness` — the same check `OpRegistry.declare` runs — so the verdict and the `Ω` entry are
one judgement rather than two. A declaration that fails is absent from `Ω` and named in `errors`;
the rest of the program stays usable.

The failure reasons are `not-well-formed`, `unevaluated-contract`, and `invalid-law`. The first is
the emitted definition not typing as `paramTypes → resultType` (`lc.md` §2.5, well-formedness). One
reason covers every way the two can disagree, because they are one condition — the signature comes
from the spec (`in:` value, `out:` result), the definition from the arms, and `Ω` requires agreement
component-wise. It also covers what the core's declaration checks reject beyond typing: a
**self-referential** body, whose self-call `Ω`'s acyclicity rule forbids. That is narrower than
recursion as a whole — a structural fold never names itself, so its recursion is the fold's
induction and installs normally (`lc.md` §5.2); what cannot be installed is the non-structural
spelling, and reporting it here is honest because it genuinely does not type as a terminating
operation.

`unevaluated-contract` is the second, and it is reported **with the operation installed**: a
clause-bearing operation is well formed, so it enters `Ω`, while `ok` is false because the clause
states a claim the emitted term does not make (§5). That is deliberate — withholding it would make
every later body that calls it fail as undeclared.

`invalid-law` is the third, and it is reported **per claim** rather than per operation: the spec
record named a law the law machinery rejects, so no claim enters `E` while the operation's own
definition is untouched (§6.1). A construction the emitter could not name a carrier for is
`not-well-formed`, the same reason a fold body's would be — in a law's term argument it is reported
without withholding the operation, because the ambiguity is in the claim rather than the definition
(`surface-grammar.md` §2.8).

So "installed" and "passed" can disagree in two ways: `unevaluated-contract`, which keeps the
operation and fails `ok`, and `invalid-law` or an unnamed construction in a law term, which keep the
operation and withhold only the claim.

### 1.3 An operation's result type is declared, or inferred from its arms

A fold's `out:` is optional, and omission is **inference**, not a default.

**Declared `out:` — every arm must produce it.** `T-Fold`'s premise `Γ ⊢ tᵢ : Fᵢ(σ) → σ` requires a
common `σ`, but the fixpoint's `σ` is a different question: two arms of unrelated types join to
`Any`, which is the lattice **top**, so `τ <: Any` for every `τ` and the definition satisfies any
declared `out:` at the result position. The operation would install with a result describing none of
its arms. Elaboration therefore checks each arm against the declaration **before** the
signature/definition verdict, and names the arm:

```
the arm for "Succ" returns Nat, which is not <: the declared `out: Bool`
```

That is the same premise read case by case, so `T-Fold` needs no change.

**Omitted `out:` — the LUB of the arm bodies.** This is exactly what the σ fixpoint computes
(`lc.md` §5.2), so it is read off the emitted term's type — the residue after peeling one `FunType`
per declared parameter — rather than re-derived. Deriving it from the arms would be a second
implementation of `T-Fold`.

An inference that lands on `⊤` **from disagreement** is reported, not admitted:

```
`fold f` declares no `out:`, and its arms have no common type —
an `Any` result describes none of them, so declare `out: Any` if that is intended
```

`Any` is the top, so an entry typed `Nat → Any` says nothing about what its arms produce and is
substitutable into no narrower position. Naming it makes an accident a decision. `join` collapses
"is `Any`" with "no common supertype", so the arms are consulted to tell them apart: an arm that is
itself `Any`-typed makes the inference honest and is accepted.

**Why this is not a typing rule.** `T-Fold` is unchanged, and a fold typed `Any` stays well-typed in
the core. The rule constrains what an _operation declaration_ may omit — an `Ω` entry is a promise
to callers, and `τ <: Any` always holds while `Any <: τ` does not.

### 1.4 Elaboration is Semantics-Preserving

**Goal:** The meaning of the surface program equals the meaning of the elaborated core program:

```
〚s〛_surface = 〚ℰ(s)〛_core
```

This is the **adequacy theorem** for elaboration. It ensures that the evaluator only needs to handle
the core calculus.

## 2. Expression Elaboration

### 2.1 Literals and References

Base types are eliminated (see [`design-decisions.md`](../design-decisions.md) §"No base types").
Every literal is the text a declared pattern matched, so every literal is a constructor of a
pattern-carrier `data` type. There is no second category: no `nil`, no reserved `true`/`false`
(`surface-grammar.md` §2.4, `surface-syntax.md` §1.6).

| Surface                             | Core                                 | Notes                                                                                                                                                                                                                                                                                                                                                                              |
| ----------------------------------- | ------------------------------------ | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `'a'` (single char, spelled quoted) | `match("a") : Char`                  | Pattern-matched constructor of `Char = μ α. .` (any single character); the surface Char value is single-quoted — `surface-syntax.md` §1.4 — and the core form's payload is the matched character                                                                                                                                                                                   |
| `42`                                | `match("42") : Int`                  | Pattern-matched constructor of `Int = μ α. -?[0-9]+`                                                                                                                                                                                                                                                                                                                               |
| `-3`                                | `match("-3") : Int`                  | Pattern-matched constructor of `Int = μ α. (-[0-9]+ \| [0-9]+)`                                                                                                                                                                                                                                                                                                                    |
| `"hello"`                           | `match("hello") : String`            | Pattern-matched constructor of `String = μ α. "<Char>*"` (type reference)                                                                                                                                                                                                                                                                                                          |
| `True`                              | `True()`                             | Named variant construction of `Bool = μ α. (True \| False)`; spelled as the variant itself                                                                                                                                                                                                                                                                                         |
| `False`                             | `False()`                            | Named variant construction of `Bool`                                                                                                                                                                                                                                                                                                                                               |
| `self`                              | `self`                               | The current instance variable. Bound by an unfold generator (`lc.md` §3.1); a **fold** handler is built from the variant's fields alone, so an arm that reads `self` names nothing (`surface-grammar.md` §4.1)                                                                                                                                                                     |
| `Family`                            | `α` (the μ-bound type variable)      | The recursive position inside a **variant field**; no other position resolves it — not a term, not a construction qualifier, not a signature type (`surface-grammar.md` §2.5)                                                                                                                                                                                                      |
| `Self`                              | `α` (the ν-bound type variable)      | The carrier of the scope reading it: the declaring type in a `data`, the conforming type in a `protocol` member, and the **corecursive position** of a `behavior` observer (§3.3). In a `data` it is never the recursive field, and resolution rejects a data field typed `Self` or its own declaration's name, so that case cannot reach this mapping (`surface-grammar.md` §2.5) |
| `old f`                             | see §4.1 (paramorphism elaboration)  | Not a direct core term                                                                                                                                                                                                                                                                                                                                                             |
| `prev f`                            | see §4.2 (histomorphism elaboration) | Not a direct core term                                                                                                                                                                                                                                                                                                                                                             |
| `aux fold`                          | see §4.3 (zygomorphism elaboration)  | Not a direct core term                                                                                                                                                                                                                                                                                                                                                             |

**Pattern-matched construction:** When the lexer matches input against a pattern `pₖ` of type `T`,
the matched text (a `Token`) is introduced as a value of type `T` via T-Pattern. The `Token` is
carried as the implicit `match` field, accessible in fold handlers.

### 2.2 Variables and Identifiers

| Surface               | Core    | Notes                                                 |
| --------------------- | ------- | ----------------------------------------------------- |
| `x` (camelCase ident) | `x`     | Variable reference; resolved by name resolution pass  |
| `Color` (PascalCase)  | `Color` | Type or variant reference; resolved to a type binding |

### 2.3 Function Values

There is no block literal. A function value is an operation reference, and its type is the
operation's curried signature (`FunType` chain, `ops.ts`'s `OpSig.signature`). That type is read
from `Ω`, not written: `typeExpr` is `atomType` (`src/surface/grammar.ts`), so a declaration cannot
state `σ -> τ` and cannot declare a parameter, field, or result of function type. Since nothing in
the surface binds a name at top level or in a body (`overview.md` §12.6), an unbound camelCase
`ident` in `primary` position can only denote an operation, so no new resolution rule is needed.

| Surface      | Core                            | Notes                                                  |
| ------------ | ------------------------------- | ------------------------------------------------------ |
| `double`     | the operation's definition term | Function value; resolved through `Ω` when unbound in ρ |
| `Int double` | the same                        | Qualified: disambiguates a colliding name (§2.5)       |

A function value has type `σ → τ` — the operation's curried signature (`ops.ts`'s
`OpSig.signature`). There is no separate function-value type in the prelude: a function value is the
`FunType` it declares, and an operation reference is not an instance of some wrapper type — it is
the operation's definition, which _has_ type `σ → τ` directly. The core applies it by juxtaposition;
the surface does not, because no surface position can be of function type.

**Contract clauses are not function values.** `demands:`, `ensures:`, `invariant:`, and `rescue:`
take an indented body (`src/surface/grammar.ts`, `contractClause`) whose expression the fold
machinery forces at its own chosen moment. No thunk value is created, so no function value appears.

**Partial application** (a section: `(NatList append 3)`) has no surface spelling yet — see
`overview.md` §12.27 and [#109](https://github.com/lapis-lang/lapis-lang/issues/109).
Under-application at a normal expression site is an arity error, not a silently produced function.

### 2.4 Binary Operators

Binary operators are **operation applications** on the receiver. Each operator names a fold on the
appropriate type. All binary operators have **uniform precedence** (left-to-right, no hierarchy —
see [`surface-syntax.md`](./surface-syntax.md) §2.1). The operator's symbol **is** the operation's
name (`surface-grammar.md` §2.3), declared by `fold +`. The core column applies that name, with the
application sigil (`lc.md` §2.2):

| Surface  | Core              | Notes                                                        |
| -------- | ----------------- | ------------------------------------------------------------ |
| `a + b`  | `#+(ℰ(a), ℰ(b))`  | a fold on `Int`                                              |
| `a - b`  | `#-(ℰ(a), ℰ(b))`  |                                                              |
| `a * b`  | `#*(ℰ(a), ℰ(b))`  |                                                              |
| `a / b`  | `#/(ℰ(a), ℰ(b))`  |                                                              |
| `a = b`  | `#=(ℰ(a), ℰ(b))`  | `=` is a fold (structural for data, bisimulation for codata) |
| `a < b`  | `#<(ℰ(a), ℰ(b))`  | Requires `Ordered` protocol                                  |
| `a <= b` | `#<=(ℰ(a), ℰ(b))` |                                                              |
| `a > b`  | `#>(ℰ(a), ℰ(b))`  |                                                              |
| `a >= b` | `#>=(ℰ(a), ℰ(b))` |                                                              |
| `a \| b` | `#\|(ℰ(a), ℰ(b))` | fold on `Bool`                                               |
| `a & b`  | `#&(ℰ(a), ℰ(b))`  | fold on `Bool`                                               |
| `a , b`  | `#,(ℰ(a), ℰ(b))`  | list/structure cons                                          |

**The elaboration is the whole rule: apply the operator's name positionally.** `a + b` emits
`#+(ℰ(a), ℰ(b))`, and the postfix send is the same form (§2.5): `b negate` emits `#negate(ℰ(b))`.

**Operators are a closed set of spellings, not a closed set of operations.** Every row above names
an operation the program must _declare_ — `fold + <in: Self, out: Self>` on `Int`. The core has no
primitive operator and no infix level; the symbol is applied like any other operation name.

**Key principle:** There are no primitive operators in the core. Every operator is an operation
application that resolves to a fold on the appropriate type. For pattern-matched types (`Int`,
`String`), these are folds with pattern- matched handlers that transform the `Token`; for user
types, they are user-declared folds.

**Symbolic operation names:** Operators can be symbolic (`+`, `*`, `<`, `<=`, `<+>`) or named
(`add`, `mul`, `lessThan`). Symbolic operators are recognized by longest match among declared
operators. Position discriminates: symbolic prefix (no whitespace) = pattern-matched data; symbolic
infix (between tokens) = operation.

### 2.5 Unary and Keyword Applications

| Surface         | Core                                     | Notes                                  |
| --------------- | ---------------------------------------- | -------------------------------------- |
| `recv selector` | `fold_T recv {Cᵢ → hᵢ}` (applied)        | Unary call = parameterless fold access |
| `recv key: arg` | `fold_T recv {Cᵢ → hᵢ}` (applied to arg) | Keyword call = parameterized fold      |
| `recv negate`   | `#negate(ℰ(recv))`                       | Unary send = operation application     |
| `recv not`      | `#not(ℰ(recv))`                          | Unary send = fold on `Bool`            |

**There is no prefix operation form.** Prefix position belongs to constructors: a symbol at the
start of a token introduces data (`-7` is one `Int` token, `#x` a pattern match), never an
operation. Every unary operation is a **suffix send** — `b negate`, `p not` — so `- expr` and
`not expr` are not productions. Verified: `3 negate` parses and emits `#negate(3)`; `negate 3`,
`- 3` and `not A1` yield an empty forest.

**A selector has one keyword part at most.** A fold takes the receiver and at most one `in:` value,
so a two-part selector (`recv k1: a k2: b`) can name no declared operation — it is an arity error,
not a differently-grouped call. The surface grammar collects keyword parts greedily
(`src/surface/grammar.ts`, `keywordParts`), so the parse is unambiguous; the arity rule is what
makes the two-part case unsatisfiable. A multi-argument operation is spelled by currying through the
result, not by a longer selector.

**Uniform access principle:** A unary call `recv selector` where `selector` is a parameterless fold
is _not_ a function call — it is a property access (the fold is applied with no arguments, producing
a value). A keyword call `recv key: arg` is a method call (the fold takes an argument). The
distinction is made by the fold's spec: if it has no `in` parameter, it's a getter; if it has `in`,
it's a method.

**A field is not a selector.** The rule above is stated in terms of _operations_, and a field has no
declaration of its own — it is a slot a variant declares, so `recv field` names no selector and
elaborates to an operation reference for a name nothing declares. Reading a field requires a
**declared parameterless fold** that destructures the variant and returns the slot (`overview.md`
§2.2); the selector is that fold's name, and it may be the field's own, since the two are different
namespaces — `fold x` beside `Point2D x: Int` makes `p x` the send a reader expects. Resolution
reports the mistake at the name, distinguishing a field of some variant ("`x` names a field of
`Point2D`, not an operation") from an unknown name. What a field names is shared vocabulary with
patterns — a construction's `key:` part, an arm head's binding — and neither of those positions is a
selector either.

**The representative case: one type, two representations.** The decisive example is a `Plane` whose
variants do not store the same coordinates:

```lapis
data Plane
    Cartesian x: Float y: Float
    Polar r: Float theta: Float

    fold x <out: Float>
        Cartesian :x :y -> x
        Polar :r :theta -> r * theta cos
```

On `Cartesian` the arm is a projection; on `Polar` it is `r · cos θ`, a computation. So `x` is a
relation over the variant set rather than a slot any one variant owns — and a field read could not
have expressed the `Polar` arm at all. The fence is a shape illustration: `Float` and `cos` are the
prelude's deferred numeric story (`prelude.md` §5.3), and the point is the arm's _form_, a declared
operation applied to the variant's own fields, not the arithmetic's availability.

Three things follow, and they are why the rule is a rule rather than a convenience:

- **`x` is a relation, not a slot.** A field is only the degenerate case where every variant happens
  to store the value.
- **No field read can name it.** `p x` on a `Plane` has no meaning under the field reading, because
  `x` is not a field of `Polar` — a resolver would have to reject the send, or dispatch on the
  variant a value happens to be at runtime, which a static `Ω` cannot express. The operation is the
  only spelling that works for both representations.
- **The accessor may still be called `x`.** A fold's name and a field's name are in different
  namespaces (`Ω` keyed per carrier, `lc.md` §2.5), so `fold x` is legal and `p x` reads as it would
  have. The declaration is the price, not the call site. The arm head is a positional list of
  binders, so `Polar`'s arm is written `Polar :r :theta` and a body reads whichever names the head
  gave them — `Polar :x :theta -> x` is legal, and the binder then shadows the fold's own name
  inside that arm (`surface-grammar.md` §2.2.1, §4.1). The names are the author's, so nothing ties
  the head to the variant's spelling; what the head cannot do is change how many slots there are.

A variant that carries no coordinate at all (say an `Origin` with no fields) has no such expression
to write — its arm can only choose a stand-in value, and saying "undefined here" needs `demands:`,
which is contract elaboration (`overview.md` §12.52). The operation spelling is what gives that
condition a place to be written; a field read has none.

**The elimination form is fixed by the receiver's kind.** `fold_T` is data's elimination; the codata
dual is **observation** (`E-Obs`); a function type's elimination is **application**. The surface has
**no** selector for application: there is no `value:` form (`overview.md` §12.27c,
`design-decisions.md` §"Function values"), because no surface position can be of function type.

| Surface | Core  | Notes                                                                                       |
| ------- | ----- | ------------------------------------------------------------------------------------------- |
| `f`     | `f`   | The function value itself                                                                   |
| `f x`   | `f x` | Core application — reached by elaboration, not by a surface send (`src/surface/grammar.ts`) |

**The surface has no receiver of function type.** A surface type is `atomType`
(`src/surface/grammar.ts` §3.8) — a name, never a shape — so no declaration can state `σ -> τ` and
no expression can acquire one. An operation reference still _has_ a function type (`Ω`'s declared
`FunType` chain), and the core applies it by juxtaposition; but there is no surface position that
receives a function value, so `value:` names no surface declaration. Application is a core rule,
derived from the elimination principle, not a surface form.

**Parentheses re-open the chain.** A parenthesised expression is a `primary`, so `(f k: x) k: y` is
two sends. The core's application is single-argument (a curried `FunType` chain), so a
multi-argument function value is curried by nesting — the same shape `Observer`'s single type slot
supports.

### 2.6 Records

**Not implemented.** A record literal has no surface production, so the row below is the _intended_
translation, not one the compiler performs.

| Surface            | Core                       | Notes                                     |
| ------------------ | -------------------------- | ----------------------------------------- |
| `(k1: v1, k2: v2)` | `{k1 = ℰ(v1), k2 = ℰ(v2)}` | Record = product type (built-in or sugar) |

A record would elaborate to a built-in product type and would also need a core counterpart, which
the calculus does not have — see §9's record question (item 5). `properties:`'s value shape is the
case that forced a decision first, and it resolved without a record (`overview.md` §12.35).

There is no array or list literal: a container value is built with a declared constructor, so
`List`'s empty value is `Nil` and a non-empty one is `Cons` (§2.7).

### 2.7 Variant Construction

| Surface                       | Core                   | Notes                                                              |
| ----------------------------- | ---------------------- | ------------------------------------------------------------------ |
| `Color Red`                   | `#Color Red()`         | Nullary construction — bare `Red` is a variable, not a constructor |
| `Point Point2D x: 3 y: 4`     | `#Point Point2D(3, 4)` | Named-argument construction → positional                           |
| `Stack Push value: 3 rest: s` | `#Stack Push(3, s)`    | Named-argument → positional (fields in declaration order)          |

Variant construction is `Cᵢ(t₁, ..., tₙ)` in the core, and the **qualified** form
`#T Cᵢ(t₁, ..., tₙ)` names the carrier. The surface syntax `Type Variant field1: val1 field2: val2`
desugars to the qualified positional construction in declaration order — the qualifier is carried
into the term, not dropped, because the core's bare form resolves its carrier by **name** and a name
two types declare cannot say which of them the author meant (`lc.md` §5.1). Both the emitted
**carrier** and the emitted **field order** come from the same type: the one the qualifier names, so
`Point Point2D x: 3
y: 4` fills `Point`'s slots in `Point`'s order even when another in-scope type
declares `Point2D` with its fields in the other order (`overview.md` §12.81).

**A construction's keyword sequence _is_ its selector**, so the written order is part of the
meaning: `P2 x: … y: …` and `P2 y: … x: …` are different constructions, and only the one matching
the declared field sequence denotes a declared variant — the other is an _undeclared constructor_,
rejected, not silently reordered. A field that is omitted, duplicated, or undeclared is likewise
rejected by resolution (`surface-grammar.md` §2.8). See `overview.md` §12.34, §12.38.

A **bare** surface construction has no qualifier to carry, so the carrier comes from the declaration
whose body it is in — a fold's carrier, a map's result carrier — which is the type its variants are
destructured against and therefore the type the value belongs to. Where that type does not declare
the variant, the single declarer answers; where several types declare it and none of them is the
emitting declaration's carrier, elaboration **rejects** the construction and names the qualifier
that settles it. Emitting the bare spelling and letting the core's index decide is what made a
value's identity — and, with `out:` omitted, the operation's inferred result type — follow
declaration order (`overview.md` §12.78, §12.94).

Naming the carrier unconditionally keeps one spelling in the emitted text: a reader never has to
work out whether a given construction is the qualified or the bare case, and no construction the
surface emits depends on the core's name-keyed index (`surface-grammar.md` §2.8).

## 3. Declaration Elaboration

### 3.1 `data` → μ-type + fold/unfold declarations

A surface `data` declaration elaborates to:

1. A **μ-type definition**: `T = μ α. Σᵢ Cᵢ(Fᵢ(α))` where `Fᵢ` encodes the field types and `α` is
   the recursive self-reference (`Family`).
2. **Fold declarations**: each `fold opName <spec> { arms }` becomes a core fold:
   `fold_T e {Cᵢ(xⱼ) → ℰ(tᵢ)}`.
3. **Unfold declarations**: each `unfold ConstructorName <spec> { arms }` becomes a core unfold:
   `unfold_T s {oⱼ → ℰ(gⱼ)}`.
4. **Map declarations**: see §4.4.
5. **Merge declarations**: see §4.5.
6. **Satisfies clause**: see §3.7.

**A fold's carrier is always its first parameter; `in:` adds a second.** A `fold` declared inside
`data T` is an operation over `T`: the arms destructure `T`'s variants, so the emitted definition
always begins `λe:T.`. An `in:` does not replace that argument — it declares **one more**, which is
what makes `add <in: Self>` an operation of two arguments while `size <out: Int>` has one:

```
size <out: Int>       →  λe:T.           fold_T e {…}     : T → σ
add  <in: Self, …>    →  λe:T. λin:T.    fold_T e {…}     : T → T → σ
```

`surface-syntax.md` §2.3 bounds the count: a selector has one keyword part at most, because an
operation takes the receiver and **at most one** `in:` value. So an operation's arity is one
(carrier only) or two (carrier plus `in:`) — never three.

The extra lambda's _name_ is fixed by the machinery, and the core never sees it in a handler's
binding list: an arm head binds exactly the variant's fields, while the `in:` value is supplied as
`in` and read from the body (`surface-grammar.md` §4.1). That is why `Zero -> @in` elaborates to
`λe:T. λ<core-name>:T. fold_T e { Zero() -> <core-name>, … }` with no change to the core's `E-Fold`.
The `<core-name>` is not `in`: the core reserves that word (`LC_RESERVED_WORDS`, its `let … in`
delimiter) and admits only `[A-Za-z0-9_]` in an identifier, so elaboration picks a core-legal
spelling that also avoids the arm's own field bindings.

**Example:**

```lapis
data Stack
    Empty
    Push value: Any rest: Family
    fold size <out: Int>
        Empty -> 0
        Push _ :rest -> 1 + rest
```

Elaborates to:

```
Stack = μ α. (Empty | Push(Any, α))

size = λe:Stack. fold_Stack e {
    Empty() → 0,
    Push(value, rest) → 1 + rest
}
```

Where `rest` in the `Push` handler is the already-folded result (of type `Int`), because `Family`
positions are recursively folded.

**There is no seedless unfold, and the earlier claim that there was is withdrawn.** An unfold takes
a seed: `lc.md` §2.2's term grammar is `unfold [T] s {oⱼ → gⱼ}`, and both `T-Unfold` and
`T-Unfold-Data` premise `Γ ⊢ s : Σ`. A term with no seed therefore has no typing rule and no
evaluation step, so a surface declaration that omitted `in:` could only elaborate to something the
core cannot read — the accept-and-drop class `design-decisions.md` §"A declaration form exists only
where a specification and a semantic both do" exists to forbid.

A previous revision of this section described the shape as a **constant constructor** — "one arm, no
recursion input, total by having nothing to decide" — and offered a monoid's identity as the use
case. The description was of a construct this calculus does not have. The monoid's identity is
expressible without one: a zero-field `fold` returning the identity, or a `map`, both have rules.
Resolution reports `invalid-composition` for an unfold with no `in:`, and the surface cannot emit
the term.

### 3.2 `behavior` → ν-type + unfold/fold declarations

A surface `behavior` declaration elaborates to:

1. A **ν-type definition**: `T = ν α. Πⱼ oⱼ(Gⱼ(α))` where `Gⱼ` encodes the observer types and `α` is
   the corecursive self-reference (`Self`).
2. **Unfold declarations**: each `unfold ConstructorName <spec> { arms }` becomes a core unfold.
3. **Fold declarations**: each `fold opName <spec> { _ → body }` becomes a core cofold (codata
   elimination with a single handler for the observation product).
4. **Map/merge**: as in data.

**Example:**

```lapis
behavior Stream
    head: <out: Int>
    tail: <out: Self>
    unfold From <in: Int>
        head n -> n
        tail n -> n + 1
```

Elaborates to:

```
Stream = ν α. (head: Int, tail: α)

From = unfold_Stream s {
    head → λn. n,
    tail → λn. n + 1
}
```

Where `tail`'s generator produces the next seed (`n + 1`), and the runtime lazily constructs the
next `Stream` value from that seed.

### 3.3 `protocol` → qualified type constraints

A surface `protocol` declaration elaborates to a **qualified type constraint**: a set of operation
signatures that a type must satisfy. Conformance is checked structurally.

```lapis
protocol Eq
    fold equals <in: Self, out: Bool>
    fold notEquals <in: Self, out: Bool>
        (self equals: in) not
```

Elaborates to a constraint `Eq` requiring a fold `equals : Self → Bool` on the conforming type, and
a fold `notEquals : Self → Bool` whose **default** is the body above. The `satisfies:` clause on a
data/behavior declaration adds the constraint: `τ satisfies Eq` becomes `τ <: Eq` (intersection type
in the core, see [`lc.md`](./lc.md) §4).

**A member's `Self` is the conforming type.** A protocol declares no type, so a member cannot name
its carrier the way a fold inside a `data` body does: `<in: Self>` means the type that satisfies the
constraint, resolved per conformer. This is the one scope where `Self` is not known at the
declaration — and it is why a protocol member is a signature rather than a definition. `Family` is
**not** available here: it is the μ-bound recursive field of a variant, and a protocol has no
variants, so a signature has no μ binder for it to refer to (`prelude.md` §3). Resolution rejects a
member typed `Family`, and the signature comparison below is what checks a member's `in:` against
the conformer's.

**A member is a signature, and the signature is the whole obligation.** The kind keyword and the
spec record are both required; only `fold` and `map` are member kinds, and both take an optional
default body. A member with no body must be provided by every conforming type; a member with a body
is satisfied by that body when the conforming type does not declare the operation itself.

**Conformance compares the conformer's signature against the member's**, not just the name. Three
things must agree, and each is reported separately:

- **The kind** — a `map` does not satisfy a member that names a `fold`, because the two are
  different obligations (`kind-mismatch`).
- **The arity** — the member's record says whether the operation takes an `in:` value, so a getter
  (`<out: …>`) does not satisfy a member declaring `<in: …>` (`arity-mismatch`). This is the
  `Self → Bool` in this section's own example: it is a _binary_ fold.
- **The declared types** — a member's `in:`/`out:` bound the conformer's, which must be subtypes
  (`signature-mismatch`), so `out: A` is not satisfied by `out: B` for unrelated `A`/`B`.

A member's record is also **closed**, exactly as a `data` body's is (§2.10): a key the record does
not read is `unknown-spec-key`, so the retired `properties:` and a plain typo are the same defect
with the same diagnostic.

**A default body's scope is `self` and, when the member declares `in:`, a fixed `in`.** A default
body is not an arm — the protocol cannot see its conformers' variants — so it has no arm head and no
bindings. It may read `self` (the receiver) and, when the member declares `in:`, `in` (that input
value). Unlike an arm head, these names are **supplied by the machinery**, not chosen by the author:
a default has no head to name them in, so the same word must mean the same thing in every protocol.
A body that mentions `in` when the member declares no `in:` is an unbound-name error
(`src/surface/grammar.ts`, `specEntry`s).

**A default may carry contract clauses**, and they are enforced around it: an installed default runs
its `demands:` before the body and its `ensures:`/`rescue:` after, exactly as a declared operation
does (§5). A default is not a weaker operation.

**A default body elaborates to a core fold** over the conforming type, with the body as its handler.
Installation is an elaboration-time step: the conforming type's constraint gains the default's
operation only when the type does not declare one, so a declared operation always wins over a
default and an inherited one always wins too. Only `fold` and `map` members may be defaulted; an
`unfold` default is rejected at declaration because it would have to name a constructor the protocol
cannot see, and `merge`/`scan` are fusion directives rather than computations.

**Conformance is structural and transitive.** `protocol Ordered <: Eq` requires every `Ordered`
conformer to satisfy `Eq`'s members as well; a member re-declared in the child keeps the parent's
laws and unions the child's. There is no runtime "is this an `Ordered`?" test in the surface —
conformance is a typing fact (`τ <: Ordered`), not a value-level query. A program that wants such a
question declares its own fold for it.

**A member's law keys are axioms about the conforming type's operation, and they union with the
conformer's own.** A claim is identified by its kind and its argument — `identity: Zero` and
`identity: One` are two axioms, while two records both saying `associative` state one — so a member
restating what a conformer already claimed installs nothing twice. The union runs in **both**
directions: a protocol may require an axiom the conformer did not state, and a conformer may carry
one the protocol does not, and neither overrides the other. That is what makes re-declaring an
operation able to _add_ a property but never remove one, which is the same Liskov constraint
elaborated below. A member's claim is judged against the operation's signature exactly as a fold's
own claim is, so a `commutative` on a getter is rejected rather than installed against an arity its
schema cannot instantiate.

**An inherited operation carries the member's axioms too.** A conformer that does not redeclare the
operation still satisfies the member — an inherited implementation always wins — so the member's
claims attach to the operation the declaration inherits, and they union with **that** operation's
own record. The alternative, attaching them only where the conforming type writes the operation out
itself, would drop the axiom of every conformer that obtains it by comb inheritance, which is the
ordinary case rather than an edge.

**A claim stated by both records is judged once.** A member restating what the operation's own
record already says is one claim, and the machinery reports a rejected claim once: a claim the
source states twice must not produce two diagnostics, whichever record it came from.

**A protocol with several parents requires the union of their ancestries' members.**
`AbelianGroup <:
Group, CommutativeMonoid` is not a tree node, so a conformer must discharge
`Group`'s requirements and `CommutativeMonoid`'s, each transitively. A member two parents both
declare is one obligation when they agree — same kind, arity, written `in:`/`out:` names, and set of
clause kinds — and `diamond-mismatch` at the child's head when they do not, with re-declaring it the
remedy. A parent reachable from another parent is an order rather than a branch, so the nearer
declaration wins there by the same rule a chain uses (`surface-grammar.md` §4.6). The parent graph
must be acyclic; `parent-cycle` reports an ancestry that closes.

### 3.4 `relation` → data + span projections

A `relation` is sugar over `data` with two required fold operations:

```lapis
relation Ancestor
    Direct from: String to: String
    Transitive hop: Family rest: Family
    fold origin <out: String>
        Direct :from _ -> from
        Transitive :hop _ -> hop
    fold destination <out: String>
        Direct _ :to -> to
        Transitive _ :rest -> rest
```

Elaborates to:

1. A **data type** `Ancestor = μ α. (Direct(String, String) | Transitive(α, α))`.
2. Two **fold operations** `origin` and `destination` (the span projections).
3. An **auto-generated join invariant** on `Transitive`:
   `invariant: self | self hop destination = self rest origin`.
4. **Auto-generated operations**: `closure()` (semi-naive fixpoint), `reachableFrom()`,
   `reachingTo()` — these are library operations provided for all relations, parameterized by the
   span projections.

The `closure()` operation is a fused unfold+fold (hylomorphism): the unfold derives new proof trees
by composing facts through recursive constructors; the fold collapses each tree to its endpoint pair
for deduplication.

**Why it terminates (overview §12.43).** The measure is the endpoint product: dedup is by endpoint
pair, so the fact set is at most `|domain| × |codomain|` and iteration stops when a round derives
nothing new. That bound is also what makes cyclic input safe (`X→Y→Z→X` closes to nine pairs, not an
infinite expansion), so no safety limit is needed. The fixpoint is `R⁺ = μX. R ∪ (R;X)`; the
auto-generated join invariant is what makes `(R;X)` meaningful — without it the closure would derive
`alice→dave` across an unconnected gap. A conformer that overrides the dedup key (a custom `key`)
owns the termination argument too, since the bound is the key's codomain.

### 3.5 `query` → behavior + cospan projections

A `query` is sugar over `behavior` with three required cospan projections:

```lapis
query PathFinder
    path: List
    solved: Bool
    done: Bool
    next: Self
    unfold Search <in: SearchSeed>
        path -> {s start}
        solved -> s start = s goal
        done -> s exhausted
        next -> s advanceSearch
```

The seed is a declared type, not an inline record shape — the surface has no record type production
(`src/surface/grammar.ts`), and a multi-value seed is spelled the same way `take`'s is
(`syntax-design.md` §"Behavior"):

```lapis
data SearchSeed
    SearchSeed start: String goal: String graph: Any
```

Elaborates to:

1. A **behavior type** `PathFinder = ν α. (path: List, solved: Bool, done: Bool, next: α)`.
2. Three **cospan projections** (field references, not folds):
   - `output = path` (extracts the result)
   - `accept = solved` (which observations are successes)
   - `done = done` (when to stop stepping)
3. The `self` continuation (`next`) is auto-detected as the stepping mechanism.
4. **Auto-generated operation**: `explore(seed, options?)` — the greatest- fixpoint driver that
   steps through the behavior, collecting accepted outputs until done or limits reached. Includes
   tabling (cycle detection on outputs).

**Tabling is by output _value_, and the representation decides what "value" means (overview
§12.43).** Objects are tracked by identity (a `WeakSet`), primitives by value (a `Set`) —
deliberately not by serializing, which would fail on circular or non-serializable values. The split
fixes when a branch is cut: identity-tabled objects that are structurally equal are still distinct
branches, and structurally unequal primitives are distinct entries. A single `deepEquals` story
would either leak (no tabling for cyclic structures) or over-prune (collapsing genuinely distinct
searches). The `maxSteps` / `maxResults` options are safety valves for an _incomplete_ search, not
the termination argument: with a finite state space tabling terminates it, and with an infinite one
nothing does.

### 3.6 `io` → Mealy machine record

An `io` declaration elaborates to a **Mealy machine data value** — a pure record
`{init, request, respond}`:

```lapis
io Counter
    state: Int
    Increment :state -> (state: state + 1, output: state + 1)
    Reset _ -> (state: 0, output: 0)
```

Elaborates to:

```
Counter = {
    init = { state: 0 },
    request = λs. case s.event of
        Increment → IORequest.Write({ message: s.output })
        Reset     → IORequest.Write({ message: 0 })
        ...,
    respond = λs. λres. case s.event of
        Increment → { state: s.state + 1, output: s.state + 1 }
        Reset     → { state: 0, output: 0 }
}
```

The step handlers become the transition function. The `request` function maps state to an
`IORequest` (a data type describing the IO to perform); the `respond` function maps a state and an
`IOResponse` to the next state. The runtime (`run()`) drives the loop:
`request → execute → respond → repeat`.

**The core sees only the data record.** IO is data, not an effect. The runtime is an external
interpreter.

### 3.7 `satisfies:` → intersection type / constraint

A `satisfies: ProtocolName` clause on a data/behavior declaration adds a conformance constraint:

```lapis
data Num
    N value: Int
    satisfies: Ordered
    fold equals <in: Self, out: Bool>
        N :value -> value = in value
    fold compare <in: Self, out: Int>
        N :value -> value - in value
```

Elaborates to:

1. **A checked obligation, not a subtype.** `satisfies:` asserts that the conforming type provides
   every operation the protocol requires; it does **not** add `Num <: Ordered` to the type relation.
   A protocol has no image in `lc.md`'s type grammar (§2.1) — its formers are μ, ν, `@Token`, `Any`,
   `Nothing` and `∧`, and none of those is a set of operation signatures whose receiver is the
   conforming type. Nor could the intersection be built: `∧` relates _types_, and a member's `Self`
   is the conforming type, so `Num ∧ Ordered` would intersect a type with a protocol shape rather
   than two types. `lc.md` §4.4's S-And rules are therefore not the rule this clause uses.
   Conformance is discharged entirely at elaboration, below.
2. At conformance checking (elaboration time), the required operations are verified: each of
   `Ordered`'s members is either declared by `Num` or satisfies a default. A member with neither is
   a conformance error naming the missing operation. A same-named operation of the wrong kind is
   `kind-mismatch`, because a signature fixes the kind as well as the shape.
3. Where a member has a default and `Num` does not declare it, the default's fold is installed on
   `Num` at elaboration time — never at runtime, and never over a declared or inherited
   implementation. **No default installs yet** (it needs contract elaboration, §5), so a requirement
   met only by a default is reported as `missing-operation` rather than counted as satisfied.

Conformance is a typing fact in the narrow sense that it is checked statically and has no runtime
representation: the surface has no `instanceof`-style operation, and a program that needs one
declares a fold for it. It is **not** a subtyping fact, and nothing should read `satisfies:` as
though it introduced a subtype.

## 4. Recursion Scheme Elaboration

The surface language offers `<para>`, `<histo>`, `<aux:>`, `map`, `merge`, `scan`. These are **not
core constructs** — they elaborate to fold/unfold combinations.

### 4.1 Paramorphism (`<para>`)

A paramorphism gives the handler both the folded result _and_ the raw sub-node (`@old field`).
`lc.md` §5.2 makes a `Family` binding the **folded** result, so the raw sub-node is not reachable as
the binding itself — that is what the read is for.

**Surface:**

```lapis
fold tail <para, out: Stack>
    Empty -> Empty
    Push :value :rest @old -> @old rest
```

**Elaboration.** The fold's result type σ becomes a pair `(Result, Raw)`, and the definition is that
pair fold projected to its first component:

```lapis
fold tail <para, out: Stack>          (* elaborated *)
```

```
tail = res( fold_Stack e {
    Empty()      → MkPara(Empty, Empty),
    Push(v rest) → MkPara(raw(rest), Push(v, raw(rest)))
} )
```

where:

- **σ is a pair.** The core has no product type (`lc.md` §2.1) and no `fst`/`snd`, so the pair is a
  **declared** single-variant data type — minted at elaboration, one per fold, as
  `MkPara(res: R, raw: T)` with `R` the fold's declared `out:` and `T` its carrier.
- **Each handler returns a pair.** The author's body is the `res` component; the `raw` component is
  the raw node this arm's variant rebuilt from its children's raw components —
  `Cₖ(raw f₁, …, raw fₙ)`, with `raw fᵢ` projected out of a recursive binder (which holds the pair)
  and non-recursive fields passed through.
- **`@old f` is the raw component of `f`.** It elaborates to `raw(f)`, an inline projection of the
  pair, not an operation — the pair is an encoding, so it must not add entries to `Ω`.
- **The final result is `res(...)`.** The declared `out:` names the pair's first component, so the
  operation's signature and its definition agree.

**The worked `tail` above is runnable; the corpus's `roots` is not, and the difference is the
annotations rather than the scheme.** `surface-grammar.md`'s quadratic example carries the same
`<aux: …>` shape but annotates `Float` and calls `negate`, `sqrt` and the arithmetic operators, none
of which is declared or declarable (`overview.md` §12.18), so it is marked illustrative there. A
reader comparing the two should read the marker as "this example's names, not its rule", which is
why the note beside it lists every failure rather than saying only that it does not resolve.

**A `<para>` fold must declare `out:`.** The `res` slot is typed at the fold's result, and an
omitted `out:` is inferred from the emitted term — so the pair would have to exist before the
inference that types its own slot.

**A scheme key costs nothing until its read is used, and the read is what must be encodable.** The
three keys are options, so `<para>` without `@old`, `<histo>` without `@prev`, and `<aux: #d>`
without `@aux d` each emit the ordinary fold — acting on an unused option would change σ for
nothing. Where the read _is_ written there must be an encoding, and §4.2–§4.3 have none: a `<histo>`
fold that reads `@prev`, and an `<aux: …>` fold that reads `@aux` as an operation, are each reported
rather than silently treated as a plain fold.

**`@old f` on a non-recursive field is that field's value.** A fold substitutes σ for the recursive
positions only (`lc.md` §5.2), so a `Family` binder holds the pair while every other binder holds
its field's value — which is already what `@old f` names. Only the recursive case is a projection of
the pair's `raw` component.

### 4.2 Histomorphism (`<histo>`)

> **Not implemented (overview §12.87).** A fold that declares `<histo>` **and reads `@prev`** is
> rejected at elaboration rather than silently treated as a plain fold, because there is no encoding
> to emit: `@prev f` needs a history stream, and this section does not state the stream's base case.
> A `<histo>` fold that never writes `@prev` is an ordinary fold (§4.1).

A histomorphism gives the handler access to all prior fold results (`@prev f`).

**Surface:**

```lapis
fold fib <histo, out: Int>
    Zero -> 0
    One -> 1
    Succ :pred -> pred + prev pred
```

**Elaboration:** The fold's result type becomes a stream of results:

```
σ = HistoStream    (a declared ν-type carrying one fold result and the prior stream)
```

A histomorphism needs a result that carries the prior results, and the surface has no type
parameters with which to write `Stream<σ>` (`src/surface/grammar.ts`) — so the stream is a
**declared** codata type whose `result` observer is typed by the fold's own result, exactly the way
`Self` types a continuation:

```lapis
behavior HistoStream
    result: <out: Any>
    prior:  <out: Self>
```

Each handler produces a `HistoStream` node: the current result consed onto the stream of previous
results. `prev field` steps back one level in this stream:

```
fib = fold_Fib e {
    Zero() → HistoStream(0, Nil),
    One() → HistoStream(1, HistoStream(0, Nil)),
    Succ(pred) → HistoStream(pred_result + prev_pred, HistoStream(pred_result, pred_stream))
}
```

Where:

- `pred` is the stream of results from the predecessor (the already-folded `HistoStream`).
- `prev pred` is `pred.prior.result` — the second element of the stream, which is the result of
  folding the predecessor's predecessor (fib(n-2)).
- The final result is `fib(e).result` — the first element of the stream.

### 4.3 Zygomorphism (`<aux: name>`)

> **Implemented, reusing the paramorphism's pair.** A fold that declares `<aux: …>` **and reads
> `@aux`** elaborates through the same declared single-variant pair a `<para>` fold mints, because
> the core has no product type (`lc.md` §2.1). `@aux d` denotes `d` applied to the arm's **raw
> subterm** — which is exactly the pair's `raw` component — so the read needs no slot of its own and
> the companion's own traversal happens when that application is evaluated, the same position
> `elaboration.md` §4.5's un-fused `merge` rules are in. A `<aux: …>` fold that never writes `@aux`
> is an ordinary fold (§4.1).
>
> **An `@aux` arm has exactly one recursive field.** The read's operand names the companion, not a
> field, so nothing in the read can say which subterm the companion is taken of. An arm with two
> recursive fields is therefore `not-well-formed` naming the arm, rather than a silent choice of
> slot.

A zygomorphism fuses a primary fold with an auxiliary fold.

**Surface:** the declaration names the companion as a spec-record reference (`aux: #length`), and an
arm that reads it binds the machinery name (`surface-grammar.md` §2.9):

```lapis
fold average <aux: #length, out: Int>
    Nil -> 0
    Cons :head :tail @aux -> head + @aux length
```

**Elaboration:** The fold's result type stays the declared `out:`, and σ becomes a pair
`(PrimaryResult, RawSubterm)`; `@aux length` applies the companion to the pair's raw component.

```
average = fst (fold_List e {
    Nil()      → MkPara(0,              Nil()),           — (result, raw)
    Cons(head, tail) → MkPara(head + snd(tail), Cons(head, snd(tail)))
})
```

Where:

- `tail` is the pair `(sum_tail, raw_tail)` — the primary result and the subterm.
- `snd(tail)` is the raw subterm, rebuilt from `tail`'s own raw component.
- `@aux length` is `length` applied to that raw subterm (`length(snd(tail))`).
- The final result is `fst(…)` — the primary (sum) component, divided by the auxiliary (length)
  component.

The auxiliary fold (`length`) must be declared on the same type. The primary fold traverses the
carrier once; the companion's result comes from applying it to the pair's `raw` component, so the
companion performs its own traversal — the same position `merge`'s un-fused rules are in (§4.5).

The emitted definition is the pair fold projected to `res`, and each arm builds
`MkPara(<the author's body>, <the raw node rebuilt from its children's raw components>)` — the
paramorphism's emission with the body allowed to read `@aux d`.

The companion must be declared on the same carrier and cannot be the fold reading it: a foreign
carrier's operation, and the fold's own name, are both `unknown-operation` at the reference
(`surface-grammar.md` §2.9). A fold that declares `<aux: …>` but never reads `@aux` is an ordinary
fold.

### 4.4 Map

**Data map (eager, O(n)):**

```lapis
map double <out: Box>
    contents x -> x * 2
```

A `map` is **field-keyed**. Each transform names one field and binds that field's current value;
every field it does not name, and the variant itself, is copied unchanged. That is the whole
difference from a `fold` that happens to rebuild: a fold lists every variant and is checked for
exhaustiveness, while a map names the fields it changes and says nothing about the rest. A transform
applies at every variant that declares its field, and a variant that does not declare it is copied.

Three consequences, all of them checks resolution owes:

- **A transform's key is a field of the declaring type.** A key naming a variant, another type's
  field, or a name nothing declares is `unknown-field`, not a silent no-op. This is why the key is a
  _binding site_ (`surface-grammar.md` §4.2) rather than an arbitrary label.
- **A field may be named once.** Two transforms for one field would have the second replace the
  first rather than compose with it (`duplicate-transform`, `surface-grammar.md` §4.2).
- **A recursive field is not a transform target.** A field typed `Family` is the recursion, and a
  map always descends it; naming it is an error rather than a request to replace the subterm with a
  value. The map's whole meaning is that the descent is automatic (`lc.md` §5.2).

Elaborates to a fold whose result type is the map's `out:`:

```
double = fold_T e {
    Cᵢ(fields) → Rᵢ(fields, with each named field's value replaced by its transform applied)
}
```

`T` is the declaring type and `Rᵢ` the variant of the **result** carrier answering `Cᵢ`. A map's
`out:` names that result, and it is not always the declaring type — the two cases the form serves
are:

- **Self-map** — `map scale <out: IntList>` where `scale` multiplies each element. `Rᵢ = Cᵢ`, every
  field keeps its type, and the structure is rebuilt with new values. The result carrier is the
  declaring one.
- **Map to a different type** — `map toStr <out: StrList>`, where `42` becomes `"42"`. `Rᵢ` is the
  corresponding variant of a **different** carrier whose shape mirrors the source's, and a
  transform's body is what changes a field's type.

So a map is not the identity on its declaration: `out:` states the result carrier exactly as it does
for a fold, which is also why a map declares a signature at all.

**A map is the same-shape subset; a `fold` is what spans shapes.** A `map` is field-keyed, so it can
only copy a structure onto one with the **same variants and the same fields** — `toString` over a
list rebuilds `Cons(head: Nat, rest: Family)` as `Cons(head: Nat, rest: Family)` of a different
carrier. Flattening a `Tree` into a `List` is _not_ a map: it changes the variant set (`Leaf`/`Node`
→ `Nil`/`Cons`) and the arity (two recursive children collapse to one), and no field transform can
state that. That case is a fold, whose arms name every variant and may return any `σ`:

```lapis
fold flatten <out: List>
    Leaf -> Nil
    Node :left :right -> left
```

So `out:` naming a differently-shaped carrier is not a map, and that is checked **at elaboration**
rather than by consequence: a missing variant, or one whose fields differ in name, count, or order,
is reported against the transform that produced the mismatch. Two further premises come with the
shape:

- **A map's `out:` must name a data type.** `Any`, `Nothing`, and `Family` have no variants to
  rebuild, so there is nothing to copy the source structure onto.
- **The result variant is the authority for the argument order.** A rebuild names the result carrier
  _and_ places its arguments in the **result variant's** declaration order — the same single
  authority a construction the author wrote has (`surface-grammar.md` §2.8). Reading the order from
  the declaring variant while naming the result carrier would put each argument in the other type's
  slot whenever the two declare their fields differently.

The emitted definition names its result in every construction — `#StrList Cons(…)` rather than a
bare `Cons(…)` — because a bare construction leaves its carrier to a by-name lookup and would
otherwise produce a different type. A self-map names it too, so both cases read the same.

A transform's own parameter is rewritten to the **field's** name: the core handler binds the
variant's fields, so `head h -> Succ pred: h` emits
`Cons(head rest) -> #List Cons(#Nat Succ(head), rest)`. That rename is what lets one transform serve
every variant declaring the field.

**A construction written in a transform's body belongs to the field's declared type.** A transform
produces the value that fills one field, so `head h -> Succ pred: h` over `Cons head: Nat` builds a
`Nat` — not the declaring type (whose body the transform is written in) and not the result type
(which the surrounding rebuild produces). Naming a different carrier there would make the transform
produce a value its field cannot hold, which the definition's own type check rejects.

`Family` is never a result type. It is the μ-bound type variable — the recursive position inside a
field — and no value of a type is `<: Family`, so `out: Family` is rejected as naming no data type
at all. A self-map names its carrier (`out: IntList`) or spells `Self`, which resolves to the
declaring type: both work, and a fold may omit `out:` to infer the arms' LUB. **`Self` is the
spelling the corpus uses** — `prelude.md` §3 states the convention and why it wins over repeating
the carrier's name.

**`Family` is not a term, in either sense.** It resolves in a field's **type** position and nowhere
else. A bare `Family` in an arm body elaborates to the _carrier's name_ — `Cons(head tail) -> List`
— which is a type where the arm owes a value, so the definition fails its own type check. A
construction qualified by it has no production at all: only a declared type name qualifies a
construction, so it is a parse failure rather than a diagnostic. `Self` fares no better in a body,
for the same reason: it is a type, not a value. Naming the carrier is what qualifies a construction
(`List Nil`), and it is the only spelling (`surface-grammar.md` §2.5).

**The rejection is not only the per-arm premise.** `T-Fold` types a recursive field as σ, so with
`out: Family` an arm returning that field produces a value _of_ σ and the premise accepts: every arm
of `Wrap :x -> x` does exactly that, and the emitted `Box → Family` would install. Elaboration
therefore refuses the declaration outright, before the premise can pass it — the signature is the
defect, not any one arm (`src/surface/elaborate.ts`, `familyResultMessage`).

A `map` reaches the same conclusion by a different route and with a different message. A map
rebuilds its result carrier variant by variant, so it needs a carrier whose variants it can iterate;
a non-`DataType` `out:` is refused there by the same check that refuses `Any` and `Nothing`, which
names the slot and suggests omitting it (`src/surface/elaborate.ts`, `elaborateMap`). A fold needs
no variants to exist — it dispatches on the receiver's — so `out: Family` reaches the arms, and it
is the σ that cannot be named; that verdict is `familyResultMessage`'s. Both rest on `out:` naming a
carrier; they are two checks, not one check reached two ways.

**`in:` is the map's extra argument, and a transform reads it.** `scale` needs its factor, so a map
takes one exactly as a fold does: one more lambda around the whole fold, so

```lapis
map wrap <in: Nat, out: Box>
    contents c -> @in
```

elaborates to `λe:Box. λin_:Nat. fold_Box e { Box(contents) → #Box Box(in_) }` — a two-parameter
operation. `in` is in scope in a transform body **only** when the map declares it; reading it
otherwise is `unknown-operation`, the same rule a fold arm follows (`surface-grammar.md` §4.1).

`inverse: #f` pairs two maps. **Resolution checks the pairing's shape; the round trip itself is not
yet checked.** Two things happen today: the target must name a declared operation, and inverses pair
one-to-one — a second inverse would make the round trip unprovable while still reading as a claim
that it holds (`duplicate-inverse`). What does **not** happen is the law: `lc.md` §7.2's `inverse:f`
(`f(⊕(a)) ≡ a` and `⊕(f(a)) ≡ a`, the round trip in both directions) is implemented in the core, and
the surface installs it as an `asserted` claim — `inverse: #f` is a law key like any other
(`overview.md` §12.35). What no pass does yet is the **screen**: an `asserted` law is validated
structurally and never falsified against samples, so the round trip is recorded evidence rather than
a discharged axiom (`semantics.md` §5.4). So a program can declare a pair that is not an inverse and
see nothing reported; the claim is recorded, not checked.

When the law is installed it is what an optimizer may consume to cancel adjacent maps
(`semantics.md` §5.5). Until then `inverse:` buys its resolution checks and nothing more.

**Codata map (lazy, O(1)):**

```lapis
map doubled
    head x -> x * 2
```

Elaborates to an unfold that wraps each observation with the transform:

```
map = unfold_T s {
    oⱼ → λseed. transform(gⱼ(seed))    — for simple observers
    oₖ → λseed. gₖ(seed)               — for continuation observers (thread same seed)
}
```

The map is lazy: the transform is applied at observation time, not at map creation time. O(1) to
create; the transform is deferred.

### 4.5 Merge (Deforestation)

`merge opName <#op1, #op2, ...>` composes operations into a single fused operation. The elaboration
depends on the composition pattern:

**Unfold + Fold (Hylomorphism):** `merge(#unfold, #fold)`

```
hylo = fold_T (unfold_T s {oⱼ → gⱼ}) {Cᵢ → hᵢ}
```

The unfold generates a structure from the seed; the fold consumes it. Fusion eliminates the
intermediate structure: the generators feed directly into the handlers without materializing the
data.

**Map + Fold (Prepromorphism):** `merge(#map, #fold)`

```
prepro = fold_T (map_T e {field → transform}) {Cᵢ → hᵢ}
```

The map transforms fields; the fold consumes. Fusion pre-applies the transform to the fold's field
access: `hᵢ(transform(fields))` instead of `fold(map(e))`.

**Fold + Unfold (Metamorphism):** `merge(#fold, #unfold)`

```
meta = unfold_T (fold_T e {Cᵢ → hᵢ}) {oⱼ → gⱼ}
```

The fold reduces to an intermediate value; the unfold generates from it. The intermediate value is
essential and cannot be eliminated (this is the one case where fusion doesn't remove the
intermediate).

**Map-Map Fusion:** `merge(#map1, #map2)`

```
fused_map = map_T e {field → transform2(transform1(field))}
```

Consecutive maps compose into a single map with composed transforms.

**Inverse Elimination:** If `map2` is declared as the inverse of `map1` (`inverse: #map1`), then
`merge(#map1, #map2)` eliminates to identity (the operations cancel). The prototype narrows this to
**getter** maps — an argument-free operation's `f ∘ f = id` is not the same claim as a parameterised
one's, so a map taking `in:` is excluded as unsound.

**Involutory Cancellation:** If an operation is declared `properties: [involutory]`, consecutive
pairs in a merge pipeline cancel: `merge(#f, #f, #rest)` → `merge(#rest)`.

**Horner Fusion:** If a fold `foldInner` declares `properties: [distributive:foldOuter]` and its
result is the carrier it is declared in (`out: Self`), then `merge(#foldInner, #foldOuter)` is a
validated Horner pair. The composition is sequential: `foldInner(args)` runs first (producing an
intermediate structure), then `foldOuter()` is applied to the result. This is algebraically
equivalent to `instance.foldInner(args).foldOuter()` but grouped under a single named operation.

> **Every rule on this page is specified, not implemented (overview §12.42, #128).** Seven are
> listed above — three compositions (hylomorphism, prepromorphism, metamorphism) and the four fusion
> rules. There is no rewrite pass: `src/core/` has no component that takes a term and a law and
> yields a term, and nothing consumes `E` to rewrite anything. Three of the rules also need
> prerequisites that do not exist — `merge` has no production (#125), and a recorded law is
> `asserted`, never screened or discharged (#122). So `merge(#map1, #map2)` cannot be written, and a
> recorded `inverse:` or `distributive:` claim licenses no cancellation.
>
> Read every rule on this page as **intended**. `semantics.md` §5.5's "fuses two folds into one
> traversal" names the one consequence a reader is most likely to plan around, and the prototype
> states plainly that it does not happen ("each fold completes its own full traversal … true
> single-traversal fusion requires first-class inspectable handler expressions"). Do not cite any of
> these as a property of the current elaboration.

### 4.6 Scan (Scan Lemma)

`scan foldName` applies a fold at every recursive subterm, returning all results in an array
(root-first).

**Elaboration:** The scan elaborates to a fold whose result type is an array of the fold's result
type:

```
scanSum = fold_T e {
    Cᵢ(fields) → [fold_result_for_this_node, ...flatten(fold_results_for_children)]
}
```

The fold accumulates sub-results in an array, ordered root-first. For a list of length n, the scan
array has n+1 elements (the last is the fold of the base case).

## 5. Contract Elaboration

A clause belongs to the **operation**, not to one case of it, so everything in this section applies
to a `fold` and a `map` alike: both are operations, both declare the same three clause kinds, and
both write them as one block ahead of their arms or transforms.

**Two names, one argument.** The operation's `in:` argument is spelled `in` in a surface clause head
and `val` in the elaborated form below, so that the core-level term does not reuse a keyword. It is
the same argument in both places, and it is the last one the machinery passes (`surface-grammar.md`
§4.5).

**A clause body's scope.** A clause is not inside an arm: it is checked where the declaration is, so
the names visible to its body are

- the head's names, which bind the arguments the machinery passes — the head **is** the argument
  list, so it writes every argument the body may read and nothing is ambient (`surface-grammar.md`
  §4.5). `self` is the receiver, so a clause that reads it names it in position 1; a head that omits
  `in` cannot read the operation's extra argument even when the declaration has one;
- the declaring type's variants, so a construction in a clause body resolves like any other
  construction;
- every operation reachable **through a receiver** — `self size` — and no bare operation reference,
  exactly as in any other body (`surface-grammar.md` §3.1); and
- **not** an arm head's bindings. A clause belongs to the declaration, not to one case of it, so a
  field name an arm binds names nothing here.

**How several clauses of one kind combine.** A kind may be declared more than once, and the clauses
of one kind are **conjoined**: every `demands` must hold before the body runs and every `ensures`
after it. This is Design by Contract's rule for an assertion built from several clauses — they are
`and`-ed into one requirement — and it is what the invariant's own composition says as well. So a
second clause narrows its group rather than competing with the first, and the emitted guard is the
conjunction, not a choice among them.

**`rescue` is one handler, not a repeatable claim.** `demands` and `ensures` state a claim, and
conjoining composes several clauses of one. A rescue is a _handler_: §5.3 elaborates it as the
`Error` branch of one `case`, a single term `rescue_handler(self, err, val, retry_fn)` applied to
the failure. That elaboration has no place for a second handler — two would be two terms for one
branch with no rule selecting between them, so a conjunction has nothing to mean and one would be
discarded silently. Recovery alternatives are expressed _inside_ one handler: §5.3's `retry_fn`
re-invokes the body, and its retry counter is the budget for trying again, so N-Version strategies
are the handler's business rather than a second declaration's. So a second `rescue` is
`duplicate-rescue`, while a second `demands` is a narrowing.

**No clause elaborates yet.** §5.1–§5.5 state the firing order this section is named for, and none
of it runs: a clause body is resolved and then dropped, so the emitted definition is byte-identical
with and without the clause. Elaboration reports that rather than accepting it
(`unevaluated-contract`), because a `demands` clause reads as a check and one that nothing runs is a
comment spelled as a guard. The work is the contracts stage, `prelude.md` §5.1.

### 5.1 Demands (Precondition)

**Surface:**

```lapis
fold pop <para, out: List>
    demands @self -> self size > 0

    Empty -> Error signal: 'Cannot pop empty stack'
    Push :value :rest -> value , @old rest
```

**Elaboration:** The fold body is wrapped in a guard:

```
pop = fold_Stack e {
    Cᵢ(fields) →
        if demands_check(self) then
            handler_body
        else
            raise DemandsError
}
```

Where `demands_check(self)` is the elaborated clause body `self size > 0` applied to the current
instance with `self` bound. The `if` is a fold over `Bool` (see [`elaboration.md`](./elaboration.md)
§7). `raise` elaborates to a `Result` typed term: `VError(DemandsError)`.

**DemandsError is never caught by rescue** — it propagates directly to the caller. This is enforced
by the elaboration: the `rescue` handler wraps the body, but the demands check is _outside_ the
rescue wrapper.

### 5.2 Ensures (Postcondition)

**Surface:**

```lapis
fold append <in: Any, out: Self>
    ensures @self @old @result @in -> result size = old size + 1

    Empty -> Push value: in rest: Empty
    Push :value :rest -> Push value: value rest: rest
```

**Elaboration:** After the body runs, the ensures clause is checked:

```
append = fold_Stack e {
    Cᵢ(fields, val) →
        let old = snapshot(self) in
        let result = handler_body in
        if ensures_check(self, old, result, val) then
            result
        else
            raise EnsuresError
}
```

`snapshot(self)` captures the pre-call state. `ensures_check` is the elaborated clause body applied
to `(old, result, val)` with `self` bound, where `val` is the operation's `in:` argument when it
declares one. EnsuresError _is_ caught by rescue.

### 5.3 Rescue (Structured Recovery)

**Surface:**

```lapis
fold pop <in: Any, out: List>
    rescue @self @err @in @retry -> err

    ...
```

**Elaboration:** The body is wrapped in a `try`/`catch` (elaborated to `Result`):

```
pop = fold_Stack e {
    Cᵢ(fields) →
        let attempt = try handler_body in
        case attempt of
            Ok(result) → result
            Error(err) → rescue_handler(self, err, val, retry_fn)
}
```

Where `retry_fn` is a closure that re-invokes the body with new arguments:
`retry(newArgs) = pop_with_new_args(self, newArgs)`. A retry counter (max 100) prevents infinite
retry loops. A rescue's head keeps `retry` last because it is not an argument the machinery passes
but the closure the handler returns, so the operation's `in:` argument takes the slot before it
(`surface-grammar.md` §4.5).

The `try`/`catch` elaborates to `Result`-typed core terms: the body returns `Ok(result)` on success
or `Error(err)` on failure. The core remains effect-free.

### 5.4 Invariant

**An invariant is not an operation clause.** It describes the _instance_ — "a `Stack` never has
negative size" holds of the type however many operations it has — so it belongs at the declaration
level and is checked around **every** operation, once per declaration. Restating it on each
operation would duplicate one claim N times, and the copies would drift; the clause block is
`demands`, `ensures`, `rescue` only.

**Surface:**

```lapis
data Stack
    Empty
    Push
        invariant self -> self size >= 0

        value: Any
        rest: Family
```

**Elaboration:** The invariant is checked at construction time _and_ around every fold/unfold
operation:

- **At construction:** After the variant is constructed, `invariant_check(self)` is evaluated. If
  false, `InvariantError` is raised.
- **Around operations:** Before a fold runs, `invariant_check(self)` is verified (pre-check). After
  the fold produces a result, if the result is a value of the same type, `invariant_check(result)`
  is verified (post-check).

The invariant is AND-composed through the comb-inheritance hierarchy: if both parent and child
declare invariants, both must hold.

### 5.5 Contract Assessment Flow (Elaborated)

The full elaborated form of a contracted operation, in evaluation order:

```
1. invariant_pre = invariant_check(self)        — if false: InvariantError
2. demands_check = demands(self, val)              — if false: DemandsError (caller's fault)
3. old = snapshot(self)
4. body_result = try handler_body(self, val)
5. case body_result of
     Ok(result):
       6a. ensures_check = ensures(self, old, result, val)  — if false: EnsuresError
       6b. invariant_post = invariant_check(result)          — if false: InvariantError
       7. return result
     Error(err):
       6'. rescue_result = rescue(self, err, val, retry)
       case rescue_result of
         Ok(recovered):
           6'b. invariant_post = invariant_check(recovered)  — if false: InvariantError
           7'. return recovered
         Error(err'):
           6'c. invariant_post = invariant_check(self)       — if false: InvariantError
           7''. raise err'
```

**DemandsError bypasses rescue:** Step 2 is outside the `try` in step 4, so rescue never sees a
DemandsError.

## 6. Properties Elaboration

### 6.1 Algebraic Contracts

A law is a **claim key** in an operation's spec record — not a list inside a `properties:` entry.
Each kind is written as its own key, and its argument shape follows from the kind: a flag law
carries nothing, a term-taking law carries a term, and an operation-taking law carries a `#name`
reference.

```lapis
fold add <in: Self, out: Self, associative, commutative, identity: Zero>
fold multiply <in: Self, out: Self, distributive: #add>
```

That shape makes the claims **algebraic contract claims** — a sibling category to the execution
contracts (`demands`/`ensures`/`rescue`). Both are contracts (claims about an operation made at its
declaration), but they differ in what they constrain:

- **Execution contracts** constrain one invocation: preconditions, postconditions, recovery.
- **Algebraic contracts** relate _multiple invocations_: `associative` is a claim about
  `f(f(a,b),c)` vs `f(a,f(b,c))` — not expressible as a single-call postcondition.

This is why laws do not elaborate into `ensures:` clauses; they need their own claim category. It is
also why the claim is a record key rather than a nested list: the record is already a keyed list, so
a law's argument arrives through the same dispatch every other key uses (`design-decisions.md` §"A
law is a spec key, not a nested list").

**The provenance chain.** A law's authority comes from the contract system, not from the optimizer:

```
surface: associative, commutative, identity: e
    ↓ elaboration
algebraic contract claims (validated against the closed vocabulary)
    ↓ law-checking pass (regime-based — semantics.md §5.4)
    ├─ falsified → LawError (declaration rejected)
    ├─ discharged (exhaustion or derivation) → axioms in E, established
    └─ screened (residual regime) → axioms in E, asserted (evidence, not proof)
                      Ω carries the operation's signature + defining LC term
    ↓ optimizer (directed rewrites licensed by E, per lc.md §7)
    ↓ live observation (checked mode): continuous re-screening against
      actual usage; observed counterexample withdraws the axiom from E
```

Every law in `E` carries its **provenance tag** (`primitive` | `discharged` | `asserted`).
Provenance is evidence about the axiom, never a gate on declaring it.

The properties are validated against the closed vocabulary: `associative`, `commutative`,
`identity:e`, `idempotent`, `involutory`, `absorbing:z`, `distributive:g`, `inverse:f` — **eight**
kinds, which is the set `laws.ts`'s `LAW_KINDS` publishes. No arbitrary equations — user-declared
laws are membership claims in a fixed catalog of algebraic structures, which is what keeps rewriting
terminating and the `≡` theory well-behaved.

> **The catalog is provisional, not the language's boundary (overview §12.41).** The prototype
> settles fifteen plain names plus five namespaced forms, and the seven above are a strict subset.
> The missing ones are not exotic: `reflexive`, `symmetric`, `antisymmetric`, `transitive`, and
> `total` are exactly what a comparison protocol needs — `prelude.md` §5.2 records that `Ordered`
> "is not yet expressible" and declares `<`/`<=`/`>`/`>=` on `Int` outright, and the vocabulary is
> why — while `composition` is the functor law a `map` member needs and `lapis-vs-coal.md` already
> claims `map` is a functor. `absorption:g` and `inverse:via:E` complete the set. Read "No arbitrary
> equations" as "no user-invented equations yet", not as "this list is final".

**Intrinsic vs. relational claims.** `associative`, `commutative`, `idempotent`, `involutory` are
claims about one operation and take **no argument**; `identity:e` and `absorbing:z` are also about
one operation but take a **term**. `distributive:g` and `inverse:f` are claims about a _relation_
between two operations, so their argument is an operation — elaboration checks that it names a
declared operation on the same type and that both signatures exist in `Ω`. The three argument shapes
are the three `SpecEntry` kinds (`flag` / `expr` / `ref`), so the elaborated representation keeps
them distinct without a node of its own.

**At elaboration time:**

1. The properties are validated against the closed vocabulary.
2. The law-checking pass applies the regime-based check (finite/machineFinite/derivable →
   `discharged`; residual → `asserted`) — see [`semantics.md`](./semantics.md) §5.4.
3. If discharged, the axioms are installed in `E` **established**. If screened (residual), the
   axioms are installed in `E` **asserted** — trusted evidence, not proof (the screen falsifies; it
   never establishes).
4. If any check falsifies a claim, `LawError` is thrown with the counterexample and the declaration
   is rejected.

**At runtime (for screened axioms — each is an optimizer-chosen direction of an `≡` axiom):**

- `identity:e` axiom `f(e, a) ≡ a`: the eliminating direction short-circuits — if an argument is
  `e`, return the other argument without entering the fold. Must not skip `demands` checks.
- `absorbing:z` axiom `f(z, a) ≡ z`: same shape — if an argument is `z`, return `z`.
- `idempotent` axiom `f(a, a) ≡ a`: if both arguments are identical (by reference), return the
  argument.
- `distributive:g` axiom: unlocks Horner fusion in merge pipelines.
- `involutory` axiom `f(f(a)) ≡ a`: enables pair cancellation in merge pipelines.

### 6.2 Property Inheritance

Properties inherit through `extend` (comb inheritance). When a child redeclares an operation,
properties from the parent are **unioned** — a child cannot remove a parent's properties (preserves
the Liskov Substitution Principle).

```
parent: properties: [associative]
child:  properties: [commutative]
→ child's effective properties: [associative, commutative]
```

If the child does not redeclare the operation, the parent's properties are inherited wholesale.

The same union applies to a **protocol member's** claims (`§3.3`): a conforming type's operation
carries the union of its own claims and every ancestor protocol member's, by kind and argument, so a
restated axiom is one obligation rather than two.

## 7. Elaboration of Subtyping

### 7.1 `extend` (Comb Inheritance)

**Surface:**

```lapis
data ExtendedColor <: Color
    Yellow
    Orange
    Purple
    fold toHex
        Yellow -> '#FFFF00'
        ...
```

**Elaboration:**

1. `ExtendedColor` is a new μ-type:
   `ExtendedColor = μ α. (Red | Green | Blue | Yellow | Orange | Purple)`. The parent's variants are
   inherited.
2. Subtyping: `ExtendedColor <: Color` (μ-width subtyping — more variants = subtype). Inherited
   variants construct through the child (`ExtendedColor.Red`) and belong to both types; membership
   is asymmetric — every child value is a parent value, but a parent value is not a child value
   (μ-width subtyping adds constructors; it never widens).
3. Fold inheritance: `toHex` on `ExtendedColor` = parent's `toHex` handlers for
   `Red`/`Green`/`Blue` + child's handlers for `Yellow`/`Orange`/`Purple`. Resolution happens at
   **elaboration**, not at run time: the emitted handler list is total over the combined variant
   set, with each inherited handler re-rendered against the child so `Family` and `Self` mean the
   child (`design-decisions.md` §"Fold inheritance is resolved at elaboration, not in the core").
   The child's arm for a variant it re-declares replaces the parent's outright — one variant, one
   handler. An inherited fold must agree with the parent's `in:` presence and declared `out:`,
   because an inherited arm is typed against the parent's signature.
4. `instanceof`: `ExtendedColor.Yellow instanceof Color` is true (the delegation chain connects
   them).

### 7.2 Field Narrowing

**Surface:**

```lapis
data IntList <: List
    Cons head: Int tail: Family
```

**Elaboration:**

1. `IntList` is a subtype of `List` (μ-depth subtyping — `head: Int <: head: Any`). The narrowing
   rules at declaration time: each re-specified field's type must be a subtype of the parent's
   (covariant), no new fields may be introduced, and unmentioned fields are inherited unchanged.
2. `IntList.Cons` instances are `instanceof List.Cons` and `instanceof List` (comb inheritance:
   prototype chain + delegation chain).
3. Operations on `List` accept `IntList` instances (subsumption via `T-Sub`).

## 8. Elaboration Summary Table

| Surface Construct    | Core Elaboration                                                  | Section |
| -------------------- | ----------------------------------------------------------------- | ------- |
| `data T`             | `T = μ α. Σᵢ Cᵢ(Fᵢ(α))`                                           | §3.1    |
| `behavior T`         | `T = ν α. Πⱼ oⱼ(Gⱼ(α))`                                           | §3.2    |
| `protocol P`         | Qualified type constraint                                         | §3.3    |
| `relation R`         | `data` + span projections + join invariant + closure/reachability | §3.4    |
| `query Q`            | `behavior` + cospan projections + explore                         | §3.5    |
| `io M`               | Mealy machine record `{init, request, respond}`                   | §3.6    |
| `satisfies: P`       | Intersection type `τ <: P`                                        | §3.7    |
| `fold op <spec>`     | `fold_T e {Cᵢ → hᵢ}`                                              | §3.1    |
| `unfold Name <spec>` | `unfold_T s {cⱼ → gⱼ}` — arms keyed by the seed's variants        | §3.1    |
| `map op <spec>`      | fold (data) or unfold (codata) with transform                     | §4.4    |
| `merge op <#a, #b>`  | Composed fold/unfold (fusion rules)                               | §4.5    |
| `scan foldName`      | fold with array-accumulating result type                          | §4.6    |
| `<para>`             | fold with pair result type `(Result, Raw)`                        | §4.1    |
| `<histo>`            | fold with a declared stream result type (`HistoStream`)           | §4.2    |
| `<aux: name>`        | fold with pair result type `(Primary, Aux)`                       | §4.3    |
| `demands: <body>`    | Guard before body; DemandsError bypasses rescue                   | §5.1    |
| `ensures: <body>`    | Guard after body; EnsuresError caught by rescue                   | §5.2    |
| `rescue: <body>`     | try/catch elaborated to Result; retry counter                     | §5.3    |
| `invariant: <body>`  | Check at construction + around operations                         | §5.4    |
| `properties: (...)`  | Law constraints; verified + exploited                             | §6.1    |
| `extend` (`<:`)      | μ-width subtyping + fold inheritance                              | §7.1    |
| Field narrowing      | μ-depth subtyping                                                 | §7.2    |
| Binary operators     | Message sends → folds on the operand type                         | §2.4    |
| `double` (op ref)    | The operation's definition term (a `FunType`)                     | §2.3    |

## 9. Open Questions

1. **Fold dispatch in the core — decided.** Option (b): the elaboration resolves inherited handlers
   at compile time and emits a static handler list, so the core keeps variant-keyed dispatch
   (`lc.md` §3.1) and exhaustiveness stays a typing premise. A child fold emits a handler for every
   variant in its lineage: its own arms for the variants it declares, and the parent's arm
   re-emitted with the child's carrier for each inherited variant it does not override. See
   `design-decisions.md` §"Fold inheritance is resolved at elaboration, not in the core". The "may
   produce large code" objection in the original version of this note does not bind: growth is one
   handler per inherited variant, linear in a chain that a single-parent `<:` already bounds.

2. **`old` in paramorphism — snapshot or reference?** The paramorphism's `old
   field` gives the
   raw pre-fold sub-node. Is this a reference to the original (shared, not copied) or a snapshot?
   For immutable data (which Lapis data is), a reference is safe and efficient. The elaboration
   should use a reference, not a copy.

3. **`snapshot(self)` in ensures — what is captured?** For immutable data, the "old" state is just
   the original reference (nothing changed). For codata (which is lazy), the snapshot may need to
   force some observations to capture a meaningful "old" state. The elaboration needs to specify
   what `snapshot(self)` means for codata.

4. **Multi-sorted mutual recursion elaboration.** When two `data` types reference each other
   (cross-sort fields), the elaboration must handle simultaneous μ-bindings: `μ α₁. ..., μ α₂. ...`.
   The current core calculus handles single μ-types; the elaboration needs to extend this to mutual
   recursion. Deferred materialization (declare all, then materialize) is the strategy from
   lapis-js.

5. **Record elaboration.** Records `(k1: v1, k2: v2)` are used for specs, named-argument
   construction, and Mealy state transitions. Are records a built-in product type in the core, or do
   they elaborate to something else (e.g., a data type with one variant per record shape)? The core
   calculus doesn't currently have a record type. _Decision needed:_ add records to the core, or
   elaborate to ad-hoc data types.

   Note the standing rule this question now rests on: **a decision needing more than one value in
   scope is expressed by a declared seed type**, not by packing a product and projecting it. A
   `data` declaration is the surface's answer to "I need two things at once," and it composes with
   every recursion scheme (`syntax-design.md` §"Behavior"'s `TakeSeed`).

6. **Operator resolution.** Binary operators elaborate to folds on the operand type. But which fold?
   `a + b` where `a : Num` elaborates to `Num.add(a, b)`, but the surface syntax doesn't name the
   fold — the compiler must resolve `+` to the `add` fold on `Num` by convention. This requires a
   standard library of operator-to-fold mappings, or a way to declare operator bindings in the
   surface language.

## 10. No Conditional Construct

There is **no conditional** in LC or in the surface language — no primitive `if`, and no named
eliminator for `Bool`. `Bool = μ α. (True | False)` is an ordinary data type, and it appears in
**result position only**: a predicate eliminates a meaningful type and produces a verdict.

```lapis
fold isWarm <out: Bool>
    Red -> True
    Green -> False
    Blue -> False
```

Branching is **structural dispatch**, in exactly two forms:

- **Fold arms** dispatch on a variant. The arm keying _is_ the decision — `Red -> True` needs no
  guard, because `Red` is the condition.
- **Unfold arms** dispatch on a **seed variant**, for the same reason. The seed's shape selects the
  arm, so there is one arm per seed variant and nothing is evaluated to decide
  (`src/surface/grammar.ts`, `unfoldArm`).

Neither form admits a guard that **chooses which arm runs**. The distinction is not "no `Bool`
appears" — it is whether the value decides the _dispatch_. A `demands:` clause is a `Bool` and it is
wrapped around a fold's body (§5.5), but it does not select the handler: the arm is already chosen
by the variant, and the clause can only **abort the whole operation** with a named `DemandsError`.
So a guarded fold still has exactly one handler for each value, and a failed `demands` is a
_declared partiality_, not an undecidable dispatch.

A guard that selects among arms is what the language forbids, because then the applicable arm is a
fact about an expression's value that no checker can settle: a fold would have a value whose handler
is unknown until run time, and an unfold would have a seed with no result whenever the guard is
false. Dispatching on a variant instead makes the decision a fact about _shape_, which is decidable,
so exhaustiveness is a check over a finite declared set rather than a proof obligation nothing can
discharge. The same escape is available to an unfold — `demands:` bounds an operation rather than
steering it — and it is the mechanism this section's rule leaves intact.

A decision that is neither — a predicate computed over a value with no discriminating variants —
must be moved onto a type that has them. `take` is the case in point (`syntax-design.md`
§"Behavior"): the budget cannot be an `Int`, because `Int` has no variants, so the seed carries a
`Nat` whose `Zero` and `Succ` say when the descent stops.

Two structural reasons the conditional has no home here:

- **A `Bool`-declared eliminator inverts the declaration-site rule.** Every operation is declared
  inside the type it eliminates, and its arms match that type's variants. An operation that discards
  its eliminated structure and takes its outcomes as parameters has nothing to dispatch on.
- **Fold arms stay order-free.** Their meaning is a total function from variants, which is what
  makes exhaustiveness checkable, keeps `derivation.ts`'s per-variant induction skeleton intact, and
  lets an extending type re-declare arms for its new variants alone (#86). Guards would make arms a
  first-match chain and spend all three properties. `unfold` escapes this because generators are
  first-match _by construction_ and carry no exhaustiveness premise.

## 11. Contracts and Blame

Contract clauses (`demands`, `ensures`, `rescue`, `invariant`) are **not core constructs**. They
elaborate to core terms (see §5 above). The core remains effect-free: `raise` and `try/catch`
elaborate to `Result`-typed terms (sum of success/failure), and the runtime interprets `Result`
values.

**Connection to Wadler's blame calculus.** The current design treats contracts as pure elaboration —
they desugar to folds over `Bool` and `Result`, with no calculus-level support for blame. Wadler's
blame calculus ("Well-typed programs can't be blamed", 2009) takes a different approach: blame
labels are first-class core entities carried by casts, and the blame theorem (well-typed components
can never be blamed) is proved at the calculus level alongside Progress and Preservation.

Lapis's contracts are richer than Wadler's casts — they include `rescue` (recovery) and are tied to
the subtyping lattice (LSP subcontracting: preconditions weaken, postconditions strengthen). The
interaction of subtyping + DbC + blame is hard to formalize purely in elaboration, because
subcontracting is already in LC and the blame theorem needs to talk about which side of a subtyping
relationship is at fault. A future refinement may promote blame labels to the calculus level (see
`design-decisions.md` open question #7).
