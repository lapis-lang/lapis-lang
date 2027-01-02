# Lapis Language Syntax Design

## Overview

This document sketches the surface syntax of the Lapis programming language.

The syntax is heavily influenced by **Self** and **Smalltalk**: operation-application forms, keyword
arguments, blocks as the universal building block, uniform access, and `self` always in scope. Like
Python, significant indentation defines block scope — eliminating explicit delimiters around
declaration bodies and case tables, with newlines as statement separators. The departure from
vanilla Smalltalk is that Lapis replaces conditionals with **fold-based structural dispatch** and
adds first-class bialgebraic constructs — `data`, `behavior`, `relation`, and `query` — as the
primary declaration forms.

---

## Core Syntax Conventions

| Convention                | Description                                                                                                                                                                                                                               |
| ------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Indentation               | Defines block extent; replaces `[...]` for multi-line declaration bodies and case tables                                                                                                                                                  |
| Newline                   | Statement separator                                                                                                                                                                                                                       |
| `double` / `Int double`   | Function value — an operation reference, optionally type-qualified; there is no block literal                                                                                                                                             |
| `Variant :fields -> body` | Pattern case in fold/unfold: `->` separates the pattern from the body; single-expression bodies inline, multi-line bodies indent below                                                                                                    |
| `<key: value, ...>`       | Inline spec record — a keyword list                                                                                                                                                                                                       |
| Keyword message           | Multi-argument send: `size: 3` or `contains: 2`                                                                                                                                                                                           |
| Unary message             | Zero or single argument: `instance size`, `Color Red toHex`                                                                                                                                                                               |
| Uniform access            | No call/getter distinction — `size` and `toHex` are unary messages (declared folds), and `head` is one when it names a codata observation; a _field_ is read by a declared projection fold, never by its own name (`elaboration.md` §2.5) |
| `self`                    | Always in scope; the current object instance                                                                                                                                                                                              |
| `Family`                  | Self-referential type placeholder in `data` blocks                                                                                                                                                                                        |
| `Self`                    | Coalgebraic self-reference in `behavior` blocks                                                                                                                                                                                           |
| Last expression           | Implicit result — no explicit `return` keyword                                                                                                                                                                                            |
| PascalCase                | Variant names (used as case keys in fold/unfold tables)                                                                                                                                                                                   |
| camelCase                 | Operations, spec clauses, and field names                                                                                                                                                                                                 |

---

## Algebraic Data Types (`data`)

### Simple Enumeration

```lapis
data Color
    Red
    Green
    Blue

    fold toHex <out: String>
        Red -> "#FF0000"
        Green -> "#00FF00"
        Blue -> "#0000FF"

    fold isWarm <out: Bool>
        Red -> True
        Green -> False
        Blue -> False

Color Red toHex                       /* "#FF0000" */
Color Red isWarm                      /* True */
```

Each case arm uses `->` to separate the pattern from the body. Single-expression bodies appear on
the same line; multi-line bodies indent below.

---

### Structured Variants

```lapis
data Point
    Point2D x: Int y: Int
    Point3D x: Int y: Int z: Int

    fold distanceFromOrigin <out: Float>
        Point2D :x :y -> (x squared + y squared) sqrt
        Point3D :x :y :z -> (x squared + y squared + z squared) sqrt

    fold asString <out: String>
        Point2D :x :y -> "(" , x printString , ", " , y printString , ")"
        Point3D :x :y :z -> "(" , x printString , ", " , y printString , ", " , z printString , ")"

Point Point2D x: 3 y: 4
    distanceFromOrigin      /* 5.0 */
    asString                /* "(3, 4)" */
```

Each handler case binds the variant's fields on the left-hand side of `->`, in declaration order,
and **each binder is a name the author chose, written with the `:` marker**: `Point3D :x :y :z`
binds the three fields to those names. Position alone ties a binder to its field, so
`Point3D :p :q :r` is equally legal — the head makes no claim about the declaration's spelling. `_`
— a token, not a name — discards a field without binding it. For non-recursive fields the binder is
the raw stored value. See `surface-grammar.md` §4.1 and §2.2.1.

---

### Recursive ADT

`Family` is the implicit self-referential type. Fold results for recursive fields contain the
already-folded value.

```lapis
data Stack
    Empty
    Push value: Any rest: Family

    fold size <out: Int>
        Empty -> 0
        Push _ :rest -> 1 + rest

    fold peek
        Empty -> Empty
        Push :value -> value

    fold toArray <out: List>
        Empty -> Nil
        Push :value :rest -> {value} , rest

    fold contains <in: Any, out: Bool>
        Empty -> False
        Push :value :rest -> value = in | rest

    unfold FromArray <in: List>
        Nil -> Empty
        Cons :head :rest -> Push value: head rest: rest

Stack Push value: 3 rest: (Stack Push value: 2 rest: Stack Empty)
    /* then: size 2, peek 3, toArray [3, 2], contains: 2 */
```

---

### Paramorphism (`<para>`)

A paramorphism gives each handler both the folded result _and_ the raw original sub-node
(`old field`). This eliminates the need for `self`/`this`-based back-references in recursive
operations.

```lapis
data Stack
    Empty
    Push value: Any rest: Family

    fold pop <para>
        Empty -> Empty
        Push :value :rest -> value , @old rest

/* value    — the fold result for the "value" field (raw Any) */
/* rest     — the fold result for "rest" (already folded) */
/* old rest — the raw pre-fold "rest" sub-node (the original Push instance) */

s pop    /* [3, Push(value:2, rest:Empty)] */
```

---

### Course-of-Values Recursion — Histomorphism (`<histo>`)

```lapis
data Fib
    Zero
    One
    Succ pred: Family

    fold fib <histo, out: Int>
        Zero -> 0
        One -> 1
        Succ :pred -> pred + prev pred
```

In `<histo>` folds, fields bind the current fold result; `@prev fieldName` steps back one level in
the course of values.

---

### Zygomorphism — Auxiliary Fold (`<aux: ...>`)

```lapis
data List
    Nil
    Cons head: Any tail: Family

    fold length <out: Int>
        Nil -> 0
        Cons _ :tail -> 1 + tail

    fold average <aux: #length, out: Int>
        Nil -> 0
        Cons :head :tail -> head + tail / aux length
```

---

## ADT Extension (Subtyping)

```lapis
data ExtendedColor <: Color
    Yellow
    Orange
    Purple

    fold toHex
        Yellow -> "#FFFF00"
        Orange -> "#FFA500"
        Purple -> "#800080"

    fold isWarm
        Yellow -> True
        Orange -> True
        Purple -> False

ExtendedColor Yellow toHex            /* "#FFFF00" */
Color Red toHex                       /* "#FF0000" — inherited */
```

Inherited variants and their handlers are resolved automatically. New variants require only the new
cases.

---

## Field Transformation (`map`)

A map names the fields it changes and copies the rest; `out:` names the result carrier, which for a
self-map is the declaring type:

```lapis
data Box
    Box contents: Any

    map double <out: Box>
        contents x -> x * 2

(Box Box contents: 5) double   /* Box(contents: 10) */
```

---

## Merge / Deforestation

```lapis
data List
    Nil
    Cons head: Any tail: Family

    fold sum <out: Int>
        Nil -> 0
        Cons :head :tail -> head + tail

    fold double <out: Self, distributive: #sum>
        Nil -> Nil
        Cons :head :tail -> Cons head: head * 2 tail: tail

    /* Horner pair — pairing only; single traversal is intended, not implemented
       (overview §12.42, #128) */
    merge doubleSum <#double, #sum>
```

> **Illustrative, and the composition is refused as written.** Both stages are `fold`s, and a merge
> consumes the structure once, so resolution reports `invalid-composition` (`overview.md` §12.134).
> The Horner pair is expressible once the inner fold's `distributive:` claim can do its work, which
> is #128's subject alongside the fusion itself.

---

## Behavior (`behavior`) — Final Coalgebras

```lapis
behavior Stream
    head: <out: Any>
    tail: <out: Self>

    unfold From <in: Int>
        head -> self
        tail -> self + 1

    unfold Constant <in: Int>
        head -> self
        tail -> self

    map map
        head x -> (x * 2)

(Stream From: 0) head                      /* 0 */
(Stream From: 0) tail head                /* 1 */
((Stream From: 0) map: double) head       /* 0 */
```

`Self` in the observer spec declares a continuation (lazy self-reference). Observations are memoized
— accessing `(Stream From: 0) tail` twice returns the same instance.

There is no top-level binding form, so the stream is constructed where it is used rather than named.
`double` is an operation reference — the surface's only function value (a block literal would have
been an anonymous binder).

### Taking a prefix: what seed-keying cannot express

Bounding a stream to `n` elements is a decision no `Stream` variant can express — `Stream` is
codata, so it has no variants at all. It must therefore be made on the **seed**, and an unfold's
arms are keyed by the seed's variants. The seed has to be a type whose variants say when to stop.

**Nothing in the language currently satisfies that for a budget, and this section exists to say so
rather than to demonstrate a form that works.** The reasons compose:

1. **`Int` cannot be the seed.** It is a pattern carrier (`prelude.md` §2.4) — one token language,
   no variants — so it offers no case split. This was the numeric-seed case a `Bool` guard existed
   for, and it is why guards are gone: `slice remaining > 0` decides something no finite arm set can
   cover.
2. **A one-variant seed cannot discriminate.** Writing the budget as `Nat` and carrying it in
   `Slice` does not help, because an arm head binds a variant's fields **flat** — one binder per
   field, no nesting. `Slice remaining: (Succ pred: left)` does not parse, so the arm set for a
   one-variant `Slice` is exactly one arm, and `Zero` versus `Succ` is unreachable from the pattern.
3. **The discriminating type would have to be the seed itself.** `Take` over a bare `Nat` works —
   that is `Range` in `overview.md` §3.2 — but it leaves no room for the `Stream` the step needs,
   since `in:` names one type and the language has no product type (`elaboration.md` §3.1).

So `take` is **not expressible** under seed-keying, and the honest statement is that it is the
construct that pays for compile-time totality. What it would need is one of: a product seed type, a
nested arm pattern, or a declared-failure mechanism on the unfold (a `demands:` bound, in the shape
§5.5 already gives every operation). All three are language changes rather than spellings, and none
is proposed here.

What the rule _does_ buy is the property the language is built for: **every seed is covered by
exactly one arm, decided by shape, so exhaustiveness is a finite set comparison and no predicate is
ever evaluated to decide which arm runs.** That is why branching needs no conditional: **fold arms
dispatch on a variant, and unfold arms dispatch on the seed's variant.** A decision computed over a
value with no discriminating variants is not expressible, and this section records the cost of that
rather than claiming a workaround.

---

## Protocols

```lapis
protocol Eq
    fold equals <in: Self, out: Bool>
    fold notEquals <in: Self, out: Bool>
        (self equals: in) not

protocol Ordered <: Eq
    fold compare <in: Self, out: Int>
    fold lessThan <in: Self, out: Bool>
        (self compare: in) < 0
    fold greaterThan <in: Self, out: Bool>
        (self compare: in) > 0

/* Declare conformance */
data Num
    N value: Int

    satisfies: Ordered
    fold equals <in: Self, out: Bool>
        N :value -> value = in value
    fold compare <in: Self, out: Int>
        N :value -> value - in value

(Num N: 3) lessThan: (Num N: 5)    /* true */
```

A member is a signature — `fold`, `unfold`, `map`, `merge`, or `scan`, with its type stated (a spec
record, or the `#name` form for `merge`/`scan`) — and an indented body below it supplies a
**default** implementation. Conformance is declared with `satisfies:` and verified structurally; a
member neither declared by the type nor carrying a default is a conformance error.

The default body is an expression, not an arm list: a protocol cannot see its conformers' variants,
so a default can only compose operations over `self`. Those bodies may read `self` and, when the
member declares `in:`, `in` — the two names the machinery supplies. `notEquals` above derives from
`equals`, and `lessThan`/`greaterThan` derive from `compare`, which is the whole point of a default:
an operation a conformer gets for free from one it declared.

`Unfold` members declare a constructor each conformer must supply, so they take no default;
`merge`/`scan` are fusion directives and take none either.

Conformance is a typing fact (`Num <: Ordered`), not a value-level query, so there is no
`instanceof`-style operation in the surface. A program that wants to ask declares its own fold.

### Algebraic protocols: a monoid

A protocol can require a constructor as well as folds, which is what makes the algebraic hierarchy
expressible. `Monoid` extends `Semigroup` and adds an identity _value_ — an `unfold`, because it
produces its type rather than eliminating it:

> **Illustrative (`overview.md` §12.111).** `protocol` has no production, so this block is the shape
> the design intends rather than something a source file can write today. `identity: Identity` also
> names an **operation** — the `unfold` above it — where a law takes a term; whether a law term may
> name a value the operation computes is
> [#217](https://github.com/lapis-lang/lapis-lang/issues/217)'s question.

```lapis
protocol Semigroup
    fold combine <in: Self, out: Self, associative>

protocol Monoid <: Semigroup
    unfold Identity <in: Nat>

data Nat
    Zero
    Succ pred: Family

    satisfies: Monoid
    unfold Identity <in: Nat>
        Zero -> @in
        Succ :pred -> @in
    fold combine <in: Self, out: Self>
        Zero -> @in
        Succ :pred -> Succ pred: pred
```

Two things are load-bearing here.

**`Monoid` re-declares `combine`.** It inherits `Semigroup`'s member wholesale, so re-declaring
looks redundant — but a law is attached to an operation, and the child needs `identity` added.
Properties union through inheritance (`elaboration.md` §6.2), so the effective set is
`(associative, identity: Identity)` and the repeated `associative` is only for readability. A child
can add a property but never remove one.

**`Identity` is a seeded unfold, and it has to be.** An earlier revision described it as taking no
`in:` — a "constant constructor" with one arm and no recursion input. That shape does not exist:
`lc.md` §2.2's term grammar is `unfold [T] s {…}` and both `T-Unfold` and `T-Unfold-Data` premise a
seed, so resolution reports `invalid-composition` for an unfold with no `in:` (`elaboration.md`
§3.1). The conformance above therefore seeds from `Nat` and returns the seed unchanged, which is a
constant function over the declared seed rather than a construct with no input at all. What the
identity element needs is a **value**, and an unfold is the wrong declaration for producing one: a
zero-field `fold` has a rule and a name the law can cite.

---

## Algebraic Property Annotations

Properties are declared inside the fold spec block and enable the runtime to verify and exploit
algebraic laws automatically.

```lapis
data Num
    N value: Int

    fold add <in: Self, out: Self, commutative, associative, identity: (Num N: 0)>
        N :value -> Num N: value + in value

    fold multiply <in: Self, out: Self, commutative, associative, identity: (Num N: 1), distributive: #add>
        N :value -> Num N: value * in value
```

Declared properties trigger `LawError` at runtime when violated on random samples, and enable the
Horner-rule merge optimisation when `distributive:` is present — **intended, not implemented**: no
optimizer exists, and `merge` has no production yet (overview §12.42, #128, #125).

---

## Design by Contract

Contract clauses are keyword parts of the fold spec — a binding head and an indented body, the same
body form as a case arm, no special language forms.

> **The variant-level `invariant` below has no production.** A clause is a property of an
> _operation_, so it is written in a `fold` or a `map` body. `invariant` inside a variant
> declaration parses nothing (`overview.md` §12.20, open), and the spelling here is illustrative
> only — do not treat the fence as runnable.

```lapis
data Stack
    Empty
    Push
        invariant self -> self size >= 0

        value: Any
        rest:  Family

    fold pop <para, out: List>
        demands @self -> self size > 0
        ensures @self @old @result -> result size = 2
        rescue @self @err @retry -> err

        Empty -> (Error signal: "Cannot pop empty stack")
        Push :value :rest -> value , @old rest

    fold append <in: Any, out: Self>
        demands @self @in -> @in notNil
        ensures @self @old @result @in -> result size = old size + 1

        Empty -> Push value: in rest: Empty
        Push :value :rest -> Push value: value rest: rest
```

| Clause       | Meaning                                            |
| ------------ | -------------------------------------------------- |
| `invariant:` | Checked on every mutation; declared per-variant    |
| `demands:`   | Precondition; checked before fold executes         |
| `ensures:`   | Postcondition; `old` is the pre-call snapshot      |
| `rescue:`    | Structured recovery; `retry` re-runs with new args |

---

## Relation (`relation`) — Allegory / Span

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

    fold depth <out: Int>
        Direct -> 1
        Transitive :hop :rest -> hop + rest

base = {
    Ancestor Direct from: "alice" to: "bob"
    Ancestor Direct from: "bob"   to: "carol"
    Ancestor Direct from: "carol" to: "dave"
}

closed = Ancestor closure: base
Ancestor reachableFrom: closed from: {"alice"}    /* {"bob", "carol", "dave"} */
Ancestor reachingTo: closed to: {"dave"}          /* {"alice", "bob", "carol"} */
```

The join invariant for `Transitive` (`hop destination = rest origin`) is auto-generated from the
declared `origin` and `destination` projections.

---

## Query (`query`) — Cospan / Coalgebraic Search

```lapis
query PathFinder
    path:    List
    solved:  Bool
    done:    Bool
    next:    Self
    output:  #path
    accept:  #solved
    done:    #done

    unfold Search <in: SearchSeed>
        path -> {s start}
        solved -> s start = s goal
        done -> s exhausted
        next -> s advanceSearch

PathFinder explore: (start: "a", goal: "e", graph: myGraph)
PathFinder explore: (start: "a", goal: "e", graph: myGraph) options: (maxResults: 1)
```

The seed is a declared type, not an inline record shape — the surface has no record type production
(`src/surface/grammar.ts`), and a multi-value seed is spelled the same way `Slice` is:

```lapis
data SearchSeed
    SearchSeed start: String goal: String graph: Any
```

`[output: #path]`, `[accept: #solved]`, `[done: #done]` are cospan projection declarations — they
name the observer fields that serve each coalgebraic role. `explore:` drives the greatest-fixpoint
coinductive loop.

---

## IO — Mealy Machine

```lapis
io Counter
    state: Int

    Increment :state -> (state: state + 1, output: state + 1)
    Reset _ -> (state: 0, output: 0)
    Read :state -> (state: state, output: state)

Counter run: (Increment, Increment, Increment, Read) from: (state: 0)
/* [1, 2, 3, 3] */
```

IO programs are synchronous descriptions of state transitions; the runtime drives them
asynchronously.

---

## Syntax Summary

| Lapis construct                            | Description                                                                                                                                                                                                 |
| ------------------------------------------ | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `data` + indented body                     | Algebraic data type: variants and operations                                                                                                                                                                |
| `behavior` + indented body                 | Final coalgebra: observers, unfolds, folds, maps, merges                                                                                                                                                    |
| `fold name <spec>` + indented cases        | Structural dispatch — catamorphism; arms dispatch on variants, so the arm keying is the decision                                                                                                            |
| `unfold Name <spec>` + indented generators | Corecursion constructor — anamorphism; arms decide on a seed by `guard \| payload`                                                                                                                          |
| `merge name <#a, #b>`                      | Fold-fold fusion (single-traversal composition)                                                                                                                                                             |
| `protocol` + indented body                 | Trait / interface with optional default method bodies                                                                                                                                                       |
| `relation` + indented body                 | Data ADT with allegory / Datalog operations                                                                                                                                                                 |
| `query` + indented body                    | Behavior with cospan structure / Prolog-style search                                                                                                                                                        |
| `io` + indented body                       | Mealy machine: state fields + PascalCase step handlers                                                                                                                                                      |
| `double` / `Int double`                    | Function value — an operation reference, optionally type-qualified; no block literal                                                                                                                        |
| `<key: value, ...>`                        | Inline spec record — a keyword list                                                                                                                                                                         |
| `Variant :fields -> body`                  | Pattern case: `->` separates pattern from body; single-expression bodies inline, multi-line bodies indent below                                                                                             |
| `in: Type`                                 | Declares the fold's one extra argument (the carrier is always the first). The body reads it as the keyword `in`; no arm head names it, and the emitted parameter is a curried lambda, not a handler binding |
| `@old fieldName`                           | Raw pre-fold sub-node (paramorphism)                                                                                                                                                                        |
| `@prev fieldName`                          | Previous fold result, one step back (histomorphism)                                                                                                                                                         |
| `@aux foldName`                            | Auxiliary fold result (zygomorphism)                                                                                                                                                                        |
| `self`                                     | Current instance, always in scope                                                                                                                                                                           |
| `Family` / `Self`                          | Recursive self-reference (data / behavior)                                                                                                                                                                  |
