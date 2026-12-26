# Lapis — The Language, In One Document

> **Status:** Draft v0.1. This is the consolidated overview of Lapis's surface design: one document,
> sanity-checking the language end to end, and the seed for the marketing site. It is written
> example-first — every claim ends in a runnable block.
>
> This document is the **10,000ft view** — a gut-check on the syntax. The **normative production
> set** is the header of [`src/surface/grammar.ts`](../src/surface/grammar.ts): the executable
> grammar, whose `@rule` methods _are_ the productions. The authoritative specifications remain
> [`theory/surface-syntax.md`](./theory/surface-syntax.md) (syntax) and
> [`theory/semantics.md`](./theory/semantics.md) (meaning); each section links to its backing spec
> rather than duplicating it. Formal vocabulary (initial algebra, coalgebra, and friends) lives in
> those specs; this page keeps to plain language. Where this document and the code disagree on the
> _shape_ of the syntax, the code wins — and the findings in §12 record which questions the grammar
> still leaves open.
>
> Sources consolidated here: `surface-syntax.md`, `surface-grammar.md`, `syntax-design.md`,
> `semantics.md` §1, `users/rationale.md`, `users/why-lapis.md`, and the prototype's tests and
> examples ([lapis-js](https://github.com/lapis-lang/lapis-js)).

**Lapis is a programming language where you declare your data and its laws — and fold and unfold are
the only recursion you'll write.**

---

## 1. Why Lapis?

You declare algebraic laws — `associative`, `distributive` — and the compiler verifies them with
generated counterexamples, then _exploits_ them: fusing traversals, short-circuiting folds,
calculating the one-pass program from your two-pass specification. Horner's rule, applied by your
compiler, because it trusts your laws. That trust is earned structurally: the language has no
general recursion, so every program terminates by construction and every operation has a known
algebraic shape.

The full hook, with the Horner example worked end to end, is
[`users/why-lapis.md`](./users/why-lapis.md).

---

## 2. Starting Small: Declaring Data

### 2.1 An enumeration

Every Lapis program starts by declaring data. The smallest declaration is an enumeration — variants,
no fields:

```lapis
data Color
    Red
    Green
    Blue
```

The variants are values — singletons, ready to use:

```lapis
Color Red    /* the Red singleton */
```

That block is a **comment** — Lapis spells them `/* ... */`, one level deep: the first `*/` ends it,
so a comment spans lines or trails an expression but cannot contain another comment. The trailing
example below records what an expression produces; a comment on its own line describes the construct
beneath it. The position is the meaning (details in
[spec §1.4](./theory/surface-syntax.md#14-comments)).

If you've written a Java `enum` or a Python `Enum`, this reads the same way. The difference is
what's underneath: there is no separate `enum` mechanism. This is the same `data` declaration every
other type uses, with the fields simply left out.

One more kind of member: a variant can be a **pattern** — a shape of text, every match of which is a
value of the type. Extending the declaration:

```lapis
data Color
    Red
    Green
    Blue
    #[0-9A-F]{6}
```

`Red` is constructed by name; the pattern needs no name — its spelling is its constructor:

```lapis
#1A2B3C             /* a Color — six hex digits after a '#' */
```

That is: when you write `#1A2B3C`, it's `Color`'s pattern that matched it. Your declaration added a
literal to the language.

### 2.2 Fields

Variants carry fields by naming them:

```lapis
data Point
    Point2D x: Int y: Int
    Point3D x: Int y: Int z: Int
```

Construction is prefix — the variant name, then the fields:

```lapis
Point2D x: 1 y: 2                  /* a Point2D */
Point3D x: 1 y: 2 z: 3             /* a Point3D */
```

Reading goes through a **declared** fold. A field is not itself a selector (`elaboration.md` §2.5),
so the fold that projects it is the thing a send names — and it may carry the field's own name,
because a fold and a field are in different namespaces:

```lapis
data Point
    Point2D x: Int y: Int
    fold x <out: Int>
        Point2D :x :y -> x
    fold y <out: Int>
        Point2D :x :y -> y

data Holder
    H p: Point
    fold getX <out: Int>
        H :p -> p x              /* 1 */
```

`somePoint x` is not a read: it sends the message `x` to `somePoint`, and no operation is named `x`
until one is declared. The uniform access principle reads the _declaration's_ shape — a fold without
`in:` is a property, one with `in:` is a method — so `p x` and `xs append: 3` are both sends, and a
field is data the fold destructures (§12.76).

That the fold may carry the field's own name matters most when the variants do not store the same
thing — the case a field read cannot express at all:

```lapis
data Plane
    Cartesian x: Float y: Float
    Polar r: Float theta: Float

    fold x <out: Float>
        Cartesian :x :y -> x
        Polar :r :theta -> r * theta cos

data Holder
    H p: Plane
    fold getX <out: Float>
        H :p -> p x                  /* the same send for both representations */
```

On `Cartesian`, `x` is a stored slot; on `Polar` it is `r · cos θ`, derived from `r` and `θ`. `x` is
therefore a relation over the variant set, not a slot any one variant owns — which is why reading it
is an operation (`elaboration.md` §2.5).

Pattern constructors carry fields too — a **capture** (`<name: Type>`) names the slice of the match
that becomes a field:

```lapis
data Rational
    Ratio <p: Int>/<q: Int>
    fold p <out: Int>
        Ratio :p :q -> p

data Complex
    Cartesian <re: Float>+<im: Float>i
```

The declaration is the constructor — spell the shape, and the captures become fields:

```lapis
1/2                 /* a Rational — p is 1, q is 2 */
3.0+5.0i            /* a Complex — re is 3.0, im is 5.0 */
```

The capture's type gates its slice: `3+5i` is not a Complex, because `3` is not a `Float` under the
built-in patterns (§2.3) — the decimal point is required.

```lapis
(1/2) p            /* 1 */
```

Whether a value came from a named variant or a pattern match, a field is a field — the same declared
fold reads it, in the same places.

No `new`, no constructor-overload gymnastics.

**No ambiguity with operations — position decides.** A pattern constructor is recognized only where
the lexer expects a value, and patterns are tried first there, longest match winning: `1/2` is one
token matching `Ratio`'s shape, while `1 / 2` — the spaces break the token — is `1`, then `/` in
infix position, then `2`: the division operation. The same characters build data in prefix position
and name operations between tokens. Two further rules keep the forms disjoint. A pattern's
leftmost-matchable set must exclude letters — computed from the pattern, not its spelling
(`[0-9]?[a-z]+` is rejected: the optional digit can be absent) — so no declared pattern can swallow
an identifier, keyword, or named variant. And a match is contiguous: whitespace is consumed only
where the pattern's structure includes it, which is why `"hello world"` is one String value (the
delimiters are part of the pattern) while `1 / 2` can never be a Rational.
([spec §1.3, §2.1](./theory/surface-syntax.md#13-pattern-matched-data-types))

### 2.3 The built-ins are data too

Where did `Int` come from, and why does `42` spell a number? §2.1 showed the trick without naming
it: the "built-in" types are ordinary `data` declarations whose constructors are **patterns**
([`theory/prelude.md`](./theory/prelude.md) §2 is the single definition site):

| Type     | Pattern(s)         | Example   |
| -------- | ------------------ | --------- |
| `Char`   | `'.'`              | `'a'`     |
| `String` | `"<Char>*"`        | `"hello"` |
| `Int`    | `-?[0-9]+`         | `42`      |
| `Float`  | `-?[0-9]*\.[0-9]+` | `3.14`    |

When you write `42`, it's `Int`'s pattern `-?[0-9]+` that matched it — the same move as `Color`'s
`#[0-9A-F]{6}`, just declared for you. The literal shapes a program recognizes are chosen by the
program, not the language. And the value spellings — `'a'` one character, `"hello"` a string — are
the same spellings every user declaration's literals take (§1.4's reservation rules keep the forms
disjoint from comments and from declared patterns). For the two quoted built-ins the delimiters are
part of the pattern — `'.'`, `"<Char>*"` — which is why the `'` and `"` heads are reserved: Char and
String own them, and no user pattern may match a string beginning with either.

`Bool` and `Nat` are the two built-ins declared with **named variants** instead of patterns; §3.1
has `Bool`'s, and `Nat` is the Peano carrier (`Zero`, `Succ pred: Family`) the law section's `add`
is declared over. A named carrier can be destructured by a fold's arms, which a pattern carrier
cannot — that is the whole reason both kinds exist.

### 2.4 Subtyping: extending a declared data

A data type can be declared as an **extension** of another, with `<:` ("is a"):

```lapis
data Point2
    Cartesian2 x: Int y: Int
    Polar2     r: Int theta: Int

data Point3 <: Point2
    Cartesian3 x: Int y: Int z: Int
    Polar3     r: Int theta: Int phi: Int
```

`Point3` is a new type whose variants are **the parent's variants plus its own**. The parent's
constructors work on the child — inherited variants construct through the child and belong to both
types:

```lapis
Point2 Cartesian2 x: 1 y: 2       /* a Point2 — as before */
Point3 Cartesian2 x: 1 y: 2       /* the same variant, built through the child — a Point3 AND a Point2 */
Point3 Cartesian3 x: 1 y: 2 z: 3  /* a new variant — and also a Point2 */
```

And the membership direction is asymmetric: every `Point3` is a `Point2` — wherever a `Point2` is
expected, any `Point3` may appear — but a plain `Point2` value is _not_ a `Point3`. Subtypes add;
they never widen.

Note what the subtyping is between: **types, not variants**. `Cartesian3` is a new variant of
`Point3` — it is not a subtype of `Cartesian2`, and no variant-to-variant subtype relation exists.
The two Cartesian variants simply share fields, the way siblings share a surname; what makes
`Point3 Cartesian3 x: 1 y: 2 z: 3` acceptable where a `Point2` is expected is `Point3 <: Point2`,
the whole declaration. (The reference model agrees: its `Point2D`/`Point3D` variants have no subtype
link between them either — new fields live in new variants.)

This is **comb inheritance** (NewtonScript-style): the child's variant set combines with the
parent's, down the whole chain. The name comes from the shape the two lookup paths make in the
reference model — a prototype chain (shared behavior, the comb's spine) plus a _parent_ chain
(instance-level delegation, the comb's teeth); in Lapis the teeth are the delegation links between a
child type's variants and their same-name parents down the chain. When anything is looked up on a
`Point3` value — a variant's fields, later an operation — the lookup first checks what `Point3`
declares, then delegates to `Point2` and repeats. Two consequences matter in practice:

**Variant narrowing.** A child may re-declare an inherited variant to sharpen what its fields _hold_
— provided every re-specified field type is a **subtype** of the parent's (covariant), and no new
fields appear:

```lapis
data List
    Nil
    Cons head: Any rest: Family

data IntList <: List
    Cons head: Int rest: Family
```

`IntList` re-declares `Cons` with `head: Int` — a narrowing of `List`'s `head: Any` (every `Int` is
an `Any`'s inhabitant, so the substitution holds). Unmentioned fields — `rest` here — are inherited
unchanged; introducing a field the parent doesn't have is rejected.

And `Family` — "the rest of the type being declared" (introduced properly in §2.5) — is what makes
these extensions possible at all. A `Family`-typed field means "any future subtype's rest" — that's
**open recursion**. The by-name spelling (`rest: IntList`) closes it — exactly `IntList`, no subtype
welcome. Same text, two recursion disciplines, chosen per field:

| Spelling        | Recursion | Subtypes                           |
| --------------- | --------- | ---------------------------------- |
| `rest: Family`  | open      | welcome — richer variants extend   |
| `rest: IntList` | closed    | none — the value is one fixed type |

`<:` is the whole subtyping story for data: more variants, narrower fields. No interfaces, no
abstract classes, no cast operators — a declaration that names a parent, and the chain does the
rest. ([spec §4.1](./theory/surface-syntax.md#4-declaration-formats))

**Subtyping is between one family.** `<:` relates a declaration to its parent — and nothing else
relates two data types. Two declarations with identical shape are still two types: a `Point2` is not
a `Point3`, and two unrelated types that both happen to declare `x` and `y` are not interchangeable
just because they match. The name is the type; a value carries which one it inhabits. (A `module`
instance is a separate question — whether `Lists Num`'s `List` and `Lists String`'s `List` are one
family or two is module scope, §5.3, deliberately left open.)

Everything a `Point2` can be asked, a `Point3` can answer — that's the promise `<:` makes, and §3
shows how the language keeps it.

### 2.5 Recursion

A field's type is any type in scope — including the one being declared. Two spellings for the
self-reference, same meaning:

```lapis
data IntList
    Nil
    Cons head: Int rest: IntList    /* by name — if IntList is in scope */
```

And a field can reference "the rest of the type being declared" positionally with `Family`:

```lapis
data IntList
    Nil
    Cons head: Int rest: Family      /* same meaning, no name needed */
```

`Family` is the **open** spelling and the type's own name is the **closed** one. By-name does not
need `Family` to resolve — `rest: IntList` inside `data IntList` is legal on its own — so the choice
is not about naming. `Family` keeps the recursion **open**: the field holds `α` of
`IntList = μ α. …`, so any subtype's rest may fill it, and a fold's arm receives the already-folded
result. By-name closes it: `rest: IntList` means exactly that finite value, no more, no less (the
whole value is always one fixed type). §12.12 records the distinction; the cost of the closed
spelling is that a fold cannot recurse over the field at all — it is a sub-value, so folding it
again is a self-reference `Ω` rejects.

`Nil` is the empty list; `Cons` carries a head and the rest. Values are built by chaining:

```lapis
IntList Cons head: 1 rest: (IntList Cons head: 2 rest: IntList Nil)
```

```lapis
Cons head: 1 rest: (Cons head: 2 rest: Nil)
```

The `IntList` qualifiers are optional — both spellings are legal, bare by default; the qualifier
earns its keep only when `Cons` or `Nil` would be ambiguous in scope (another in-scope type
declaring the same variant name).

That's an algebraic data type — the thing behind sealed-interface hierarchies and dataclass unions —
— in seven lines, with recursion spelled either `rest: IntList` or `rest: Family`.
([spec §4.1](./theory/surface-syntax.md#4-declaration-formats))

### 2.6 The lattice's bounds: `Any` and `Nothing`

Every type so far has been a `data` you declared. Two more complete the type universe — its bounds:

- **`Any`** — the top. Every value is an `Any`, with no declaration needed. A field typed `Any`
  accepts anything:

  ```lapis
  data Box
      Wrap value: Any     /* accepts strings, numbers, any declared type's values */
  ```

- **`Nothing`** — the bottom. It has **no values** — no constructor can produce one, no pattern can
  match one. Its use is at elimination: a fold whose `out` is `Nothing` can never return, so
  declaring one is a compile-time-checked way of saying "this case is impossible". And the compiler
  trusts it: code after a `Nothing` result is unreachable by construction.

The pair does for the whole language what it does in any lattice: `Nothing <: X <: Any` for every
type `X` — implicitly, with no `[<: Any]` ceremony (every type is already a subtype; writing it
would be redundant and is rejected). Subtyping's rules from §2.4 stay put: extension adds variants,
narrowing sharpens fields — the bounds just anchor the ends.

That the spellings are available in every module is a separate claim, and it depends on the module
design (§5.3): under the ban on imports there is no global namespace, so the primordials — these
bounds, and §2.3's built-ins — are placed by decision, not assumed ambient. The bounds argue for a
small language-fixed set (a namespace without `Any`/`Nothing` breaks the lattice every type
participates in); the spec must pin it (§12.24).

### 2.7 Many types at once

Real domains have several types that reference each other. Two moves cover it:

**Mutual recursion.** Two types can reference each other — the compiler resolves the whole
declaration set together, so declaration order doesn't matter:

```lapis
data Expr
    Lit value: Int
    BlockExpr stmt: Stmt body: Family  /* references Stmt — not yet declared */

data Stmt
    Assign name: String value: Int
    Seq first: Family second: Family   /* Family = this type's rest — no name needed */
```

**Sorts.** A field's type can be _another_ declared type, and construction enforces it — values of
the wrong sort are rejected at construction:

```lapis
Point2D x: 1 y: 2                 /* a Point — fine */
Expr Lit value: Point2D x: 1 y: 2 /* rejected — a Point is not an Int */
```

That's the whole mechanism: each type is its own declaration, cross-references are ordinary field
types, and construction-time checks keep the sorts straight. No shared namespace, no coordination
between declarations — the same `data` form throughout.
([spec §4.1](./theory/surface-syntax.md#4-declaration-formats))

---

## 3. Doing Things With Data

### 3.1 Fold: reading a data value

Operations are declared **inside** the data declaration. A `fold` has one case arm per variant, and
each arm replaces the constructor with an operation:

```lapis
data IntList
    Nil
    Cons head: Int rest: Family

    fold sum <out: Int>
        Nil -> 0
        Cons :head :rest -> head + rest
```

Using it is the same shape — name the operation, pass the value:

```lapis
xs sum              /* 3 */
```

This is the _only_ way to consume an `IntList` — and that's the point. Every consumer of a data type
has the same shape, so the compiler knows the shape of every operation you write.
([spec §5.1](./theory/surface-syntax.md#5-foldunfoldmapmerge-declarations))

**One shape, several options.** The plain fold above is the base member of a small family — every
option changes exactly one thing about the traversal, and the whole family stays bottom-up and
total:

| Option         | What it adds                                                       | Classic name  |
| -------------- | ------------------------------------------------------------------ | ------------- |
| plain fold     | one arm per variant; recursive fields arrive **already folded**    | catamorphism  |
| parameterized  | `<in: …>` — one input threaded through the whole traversal         | —             |
| `old`          | the arm also sees the original sub-value, **before** folding       | paramorphism  |
| `prev`         | look **deeper** than the immediate sub-result                      | histomorphism |
| `aux`          | a companion fold's results ride the same traversal                 | zygomorphism  |
| `scan`         | the fold's result at _every_ subterm, root-first                   | scan lemma    |
| `_` (wildcard) | one arm that catches whatever the others don't — open variant sets | —             |

A **parameterized fold** carries one input — here, an element to append. The spec carries only the
type (`in: Any`); the body reads the value as the keyword `in`, which no arm head names:

```lapis
fold append <in: Any, out: Self>
    Nil -> Cons head: in rest: Nil
    Cons :head :rest -> Cons head: head rest: rest
```

Both arms build a constructor, and neither names `append`: the recursion is the fold's own
induction. A `Family` field arrives at its arm **already folded** — `rest` is the fold's result, a
`List`, not a list to fold again — so the arm rebuilds around it and the input lands at the end (a
`Cons(1, Nil)` appended to `9` is `Cons(1, Cons(9, Nil))`). Writing `rest append: in` instead would
be a self-call, which `Ω`'s acyclicity rule rejects (`lc.md` §2.5; `semantics.md` §5).

**The carrier is not that binding.** `append` is declared inside `data List`, so its first argument
is the list; `in` names the _second_ argument, the `in:` value. The elaborated definition is
therefore `λe:List. λ<n>:Any. fold_List e {…}`, and that binding is a lambda binding, not a handler
binding — the handler's positional list holds `Cons`'s two fields and nothing else. A fold without
`in:` (`fold size <out: Int>`) has the carrier alone, so its arms bind only fields.

**A binder is the author's name, and `:` marks it.** `Cons :head :rest` binds the first field to
`head` and the second to `rest`; the names are the author's choice, and position alone ties each one
to its field (`surface-grammar.md` §4.1). A head that wants other names says so — `Cons :h :r -> h`
— and `_` discards a field it does not read. `in` is not a binder at all: it is a keyword the body
reads, so writing it in a head would name a slot the emitted handler does not have.

At most one `in:` is legal: an operation takes the receiver and one `in:` value, so the arity is one
or two and a second `in:` is rejected rather than silently dropped. The type gates the call site,
and a send must supply every argument: `xs append: 3` is the whole application, while `xs append` is
one argument short and fails to type against `append`'s declared signature — there are no partially
applied operations in a body.

An **auxiliary fold** fuses a companion computation into the traversal — checking balance needs each
node's depth, but that's a second pass unless `aux` rides along:

```lapis
fold depth <out: Int>
    Leaf -> 0
    Node :left :right -> 1 + (left max right)

fold balanced <aux: #depth, out: Bool>
    Leaf -> True
    Node :left :right -> (left and right) and (1 = (abs (depth left - depth right)))
```

`old` shows up with contracts in §6.2; `prev` is how `fib` reaches two levels back — the result one
level below the immediate child; `scan` turns one fold into _all_ the partial results
(`[6, 5, 3,
0]` for `[1, 2, 3]` under `sum`). And the wildcard `_` arm keeps the fold total over
open variant sets — the piece that lets §2.4's subtypes extend a parent's operation with arms for
only their new variants: inherited variants keep the parent's arms, new variants supply theirs, and
the fold stays exhaustive over the combined member set. That is how the language keeps §2.4's
promise — everything a `Point2` can be asked, a `Point3` can answer.

### 3.2 Unfold: generating data

The dual. Where `fold` consumes a finished value, `unfold` builds one up from a seed. Like every
operation, it is declared **inside** the data declaration — one arm per variant, each arm deciding
whether the seed produces that variant, and what the next seed is:

```lapis
data IntList
    Nil
    Cons head: Int rest: Family

    unfold Range <in: Int>
        Nil :n -> n = 0
        Cons :n -> n > 0 | head: n rest: n - 1

IntList Range: 3      /* Cons 3 (Cons 2 (Cons 1 Nil)) — a list, built from a number */
```

A generator arm is a **guard | payload**: the guard decides whether the arm applies; when it holds,
the arm produces the variant named in the arm head, with the fields the payload supplies. Otherwise
it declines and the next arm is tried — the first arm whose guard holds wins (the prototype's shape:
a handler returns either a fields object or `null`, and the first non-null one decides).

The payload is a **target-typed construction**: the variant is not repeated, because the arm head
already names it. (C#'s target-typed `new` is the same move — the target comes from context, so the
name is omitted.) The payload spells only the fields, as a keyword message — `head: n rest: n - 1` —
the Smalltalk shape; the field names are _labels_ there, not bindings, so `n` is still the seed. The
payload is required exactly when the arm's variant has fields: the base arm carries none, because
`Nil` has no fields and there is nothing to say.

One wrinkle: in a recursive field, the value is not a built value but the **next seed** —
`rest: n - 1` says "the rest of this list is whatever unfolding the seed `n - 1` produces", not "the
rest is the number `n - 1`". (The prototype draws the same line: for a recursive field, the returned
value becomes the seed for the recursive unfolding.)

So the arms read as a decision table over the seed: `n = 0` produces `Nil` (the base — generation
stops); `n > 0` produces a `Cons` carrying `n`, with the rest seeded by `n - 1`. The recursion is
the seed shrinking — the same totality argument §2.5's fold runs, in reverse. This is the DSL's
`List.Range` — the workhorse that turns a number into a list — and it is an ordinary member of the
`data` declaration, exactly where `sum` sat in §3.1.

The same declaration shape serves the other extreme: a `behavior`, the type you observe rather than
construct, generates potentially endless structure:

```lapis
behavior Stream
    head: <out: Int>
    tail: <out: Self>

    unfold From <in: Int>
        head n -> n
        next n -> n + 1

Stream From: 0
        /* observe: head 0, tail head 1 */
```

Same declaration shape as `data`, arrows reversed. A stream is observed one step at a time and never
stored — potentially endless, always productive.

Observers can take input too, and one behavior can offer several generators:

```lapis
behavior Stream
    head: <out: Int>
    tail: <out: Self>
    nth:  <in: Int, out: Int>       /* the i-th observation */

    unfold From <in: Int>
        head n -> n
        next n -> n + 1
        nth n i -> (n + i)

    unfold Fibonacci <in: (a: Int, b: Int)>
        head pair -> pair a
        next pair -> (a: pair b, b: (pair a + pair b))

Stream Fibonacci: (a: 0, b: 1)      /* 0, 1, 1, 2, 3, 5, ... */
```

Lazy by construction: each observation is computed on demand — `head` when you read it, the next
instance when you step to it (and it's the _same_ instance each time — a continuation is memoized).
Nothing is computed until observed, so an infinite tree is as cheap to name as a finite one: the two
children of an infinite tree are two more unfolds. Potentially endless, always productive.
([spec §4.2, §5.2](./theory/surface-syntax.md#4-declaration-formats))

### 3.3 Merge — one pass instead of two

Unfold builds the structure; fold tears it down. `merge` fuses them into **one traversal** — the
intermediate structure is never built:

```lapis
data IntList
    Nil
    Cons head: Int rest: Family

    fold sum <out: Int>
        Nil -> 0
        Cons :head :rest -> head + rest

    unfold From <in: Int>
        Nil :n -> n = 0
        Cons :n -> n > 0 | head: n rest: n - 1

    merge Total <#From, #sum>

IntList Total: 5    /* 15 — one pass, no list materialized */
```

You wrote the two-pass specification (generate a list of descending numbers, then sum it). The
language calculated the one-pass program. Factorial is the classic: generate-and-count fused is
factorial, with no list ever allocated.
([spec §5.4](./theory/surface-syntax.md#54-merge-declaration))

### 3.4 Map

A map names the fields it changes; every other field, and the variant itself, is copied. That is the
whole difference from a fold that happens to rebuild — a fold lists every variant and is checked for
exhaustiveness, a map says only what it touches:

```lapis
map inc
    head h -> Succ pred: h
```

A map's `out:` names the result. A **self-map** names its own type — `scale` on an integer list
rebuilds the same shape with new values — while a **`toString`** names a different carrier whose
shape mirrors the source's, so a transform's body may change a field's type. Naming `Family` is
`not-well-formed`: it is the μ-bound type variable, not the carrier. A transform applies at every
variant declaring its field; naming a field the type does not declare is `unknown-field`, and naming
a `Family` field is an error — a map always descends the recursion, which is what makes one
transform reach every element. See [`elaboration.md` §4.4](./theory/elaboration.md) and
[spec §4.3](./theory/surface-grammar.md).

**`in:` and `inverse:` are both implemented, to different depths.** A map's `in:` is one extra
curried argument (`scale` needs its factor), read from a transform body as `in`. `inverse: #f` is
checked for **shape** — `f` must name a declared operation, and inverses pair one-to-one
(`duplicate-inverse`). The round trip itself is the core's `inverse` law (`lc.md` §7.2); no surface
pass installs it yet, because the surface installs no laws at all — `properties:` has no production
(`overview.md` §12.35, [#122](https://github.com/lapis-lang/lapis-lang/issues/122)).

### 3.5 Scan: all the partial results at once

Sometimes one final answer isn't enough — you want the fold's answer at every stopping point. A
`scan` applies an existing fold to the whole value _and_ to every subterm, all in one pass:

```lapis
scan cumulative <#sum>

xs sum                 /* 6 */
xs cumulative          /* [6, 5, 3, 0] — the total, then each tail's sum */
```

The last element is always the fold of the empty base (`0` here); the first is the whole structure's
fold. It works on trees too — every subtree's sum, root first. This is the datatype-generic version
of what Haskell calls `scanr`, and it falls out of the fold discipline for free: the traversal was
already there; scan just keeps the intermediate results instead of discarding them.

**Aliases.** Any operation can carry extra names — same operation, spelled differently where the
domain says so:

```lapis
fold meet <in: Self, out: Self>
    ... aliases (and)
```

`xs meet ys` and `xs and ys` are the same operation. Aliases keep the algebraic name (`meet`,
`join`) and the programmer's shorthand (`and`, `or`) from fighting over spelling.

---

## 4. The Idea Underneath: Duality

Read §2–§3 again and you'll see it: every concept came in a pair, the second member the first seen
in reverse. Build ↔ observe. Consume ↔ generate. That's **duality** — and its payoff is practical:
learn one side and you already know the other, and a fact about one side is a fact about the other
for free. Lapis doesn't just borrow the idea — it makes it the syntax. The keywords themselves come
in dual pairs.

### 4.1 Fold is universal

`fold` being the only way to consume data isn't a limitation — it's a theorem. Every total function
on a data type that respects its structure _is_ a fold: `sum`, `length`, `map`, `filter`, `reverse`
are all the same shape with different constructors replaced.

> _Formally:_ a data type is the initial algebra of its shape functor, and fold is the unique
> homomorphism out of it ([`theory/semantics.md`](./theory/semantics.md)).

### 4.2 Unfold is its dual

Where fold is the universal _consumer_, unfold is the universal _producer_: from a seed, a step
function either stops or produces a value and a new seed. Fold consumes finite structure bottom-up;
unfold generates potentially infinite structure top-down. Together they are the two fundamental
activities — **consuming** and **generating**.

### 4.3 The duality of semantics

The pair does real work at the level of the language itself: **what a program _means_ is a fold over
its syntax; how it _runs_ is an unfold from its state.** For most languages that's a description in
a graduate textbook. Lapis takes it as a syntax decision:

> _Formally:_ denotational semantics is structured by fold, operational semantics by unfold — see
> [`theory/semantics.md`](./theory/semantics.md) §1.

| Build                                     | Observe                                                  |
| ----------------------------------------- | -------------------------------------------------------- |
| `data` — declare how things are built     | `behavior` — declare how things are observed             |
| `fold` — consume, finite, always finishes | `unfold` — generate, possibly endless, always productive |
| `relation` — compute everything reachable | `query` — explore outward from a seed                    |
| `Family` — "the rest of this data"        | `Self` — "the rest of this behavior"                     |
| reason from how things are built          | reason from what you can observe                         |

```mermaid
flowchart LR
    subgraph mu["build — data"]
        f["fold — consume, bottom-up"]
    end
    subgraph nu["observe — behavior"]
        u["unfold — generate, top-down"]
    end
    f <-- "duality" --> u
```

### 4.4 Four payoffs, one idea

The duality earns its keep four ways, each landing on a concrete Lapis feature:

| Payoff             | In Lapis                                                                                                                       |
| ------------------ | ------------------------------------------------------------------------------------------------------------------------------ |
| **Transfer**       | Declare a law once; it holds however the structure is traversed.                                                               |
| **Simplification** | `merge` — fusion by construction, the intermediate structure never exists.                                                     |
| **Certification**  | Every program finishes — totality by construction; laws are checked before the program runs, with a counterexample on failure. |
| **Discovery**      | `query` is just `relation` seen from the other side.                                                                           |

---

## 5. The Other Declaration Pairs

### 5.1 Relation ↔ Query

A `relation` is a data type with two distinguished folds — `origin` and `destination` — that project
each variant to its endpoints. Its dual, `query`, is a behavior type whose observers split into
three roles: what to output, when you're done, and whether the result is accepted. Where
`relation`'s closure computes everything reachable, `query`'s `explore` walks outward from a seed.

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

```lapis
Ancestor closure: base                       /* everything reachable from the base facts */
Ancestor reachableFrom: closed from: "alice"
```

That's Datalog's reachability, as an ordinary declaration. And `query` is the same idea reversed:
closing over facts computes everything reachable; exploring from a seed walks the paths themselves.
([spec §4.4–4.5](./theory/surface-syntax.md#4-declaration-formats))

Two things come free with the pair, because they're derived from the declarations:

- **The join invariant is auto-generated.** For recursive variants with two endpoint-typed fields,
  the compiler derives `first destination = second origin` — composition — and enforces it at
  construction. You never write it; you couldn't get it wrong if you tried.
- **Cycles are handled.** The closure deduplicates by endpoint pair (Datalog's flat-tuple
  semantics), so cyclic graphs terminate — the derivation may be infinite, the reachable set isn't.

And each operation means something specific on proofs: a relation instance _is_ a proof witness —
`Direct` is an axiom, `Transitive` is a derivation step — so `fold` reads a proof, `unfold` writes
one, `map` re-labels it, `merge` fuses reading and writing. When to use which side: enumerate
_everything_ reachable, use `relation` (bottom-up, complete); answer one query lazily or control the
search, use `query` (top-down, stops when it has enough).

### 5.2 IO — a state machine

Side effects are declared the way you'd draw one: state fields, plus steps that return the next
state and an output — in the same declaration language as everything else:

```lapis
io Prompt
    count: Int
    Tick :n -> (state: (n + 1), output: n)
```

([spec §4.6](./theory/surface-syntax.md#4-declaration-formats))

### 5.3 Modules — dependencies as values

Types compose into programs through modules — and a module is a _value_: a function from its
dependencies to its exports. Nothing is resolved through global imports; dependencies arrive
explicitly at instantiation:

```lapis
module Lists (T: Type)
    List:  data Nil / Cons head: T rest: Family
    IntList: data Nil / Cons head: Int rest: Family

Lists Num:    /* an instance — its own fresh types */
Lists String: /* another instance — independent */
```

A module can **extend** another: the child's exports layer on top of the parent's (child keys
override parent keys), and the chain resolves root-first:

```lapis
module Collections extends Lists
    Stack: data Empty / Push value: T rest: Family
```

Contracts work on modules like everything else — `demands` on dependencies, `ensures` on exports,
checked at instantiation. And a program is one module wiring others together: `system` composes
module instances and hands the result to the runtime — the IO machine of §5.2 runs it.

---

## 6. Systematic Consequences

These aren't bolted-on features — they fall out of the fold/unfold discipline.

### 6.1 Laws: declared, verified, exploited

Properties live in the fold's spec record. The compiler verifies them against generated samples
(`LawError` with a counterexample, before the program runs) and exploits them two ways: at `merge`
time (fusion) and at **call time** (short-circuit guards):

```lapis
data Num
    N value: Int

    fold add <in: Self, out: Self, properties: (commutative, associative, identity: (Num N: 0))>
        N :value -> Num N: value + in value

    fold multiply <in: Self, out: Self, properties: (distributive: #add)>
        N :value -> Num N: value * in value
```

Declare `distributive`, and fusion — Horner's rule — is the compiler's job, not yours. Declare
`identity`, and `x add (Num N: 0)` never even enters the fold — the guard returns `x` itself, by
reference, after a single equality check. `absorbing` and `idempotent` get the same treatment: the
laws aren't just checked, they're _used_. ([details](./users/why-lapis.md),
[law testing](./theory/law-testing.md))

### 6.2 Contracts: demands, ensures, invariant, rescue

Contract clauses are keyword parts of the fold spec — preconditions checked before the fold runs,
postconditions with `old` snapshots, structured recovery:

```lapis
fold pop <para, out: List>
    demands self -> self size > 0
    ensures self old result -> result size = old size - 1

    Empty -> Error signal: "Cannot pop empty stack"
    Push :value :rest -> value , old rest
```

([spec §5.1](./theory/surface-syntax.md#5-foldunfoldmapmerge-declarations))

### 6.3 Protocols: operations a type must provide

A `protocol` declares operations that conforming types must provide; `satisfies:` asserts
conformance, verified structurally. A member is a kind-marked signature, and an indented body
supplies a default that conforming types inherit when they don't declare the operation themselves:

```lapis
protocol Ordered
    fold compare <in: Self, out: Int>
    fold lessThan <in: Self, out: Bool>
        (self compare: in) < 0

data Num
    N value: Int

    satisfies: Ordered
    fold compare <in: Self, out: Int>
        N :value -> value - in value
```

A default body composes operations over `self` and may read the `in:` value as `in` — it can't
dispatch on a variant, because a protocol never sees its conformers' variants. Only `fold` and `map`
members take a default.

([spec §4.3](./theory/surface-syntax.md#43-protocol---qualified-type))

### 6.4 Invariants on variants

Contracts live on folds (§6.2) — and on variants, where they constrain _relationships between
fields_, beyond what individual field types can say:

```lapis
data Range
    CharRange invariant: (start <= end)
        start: Char
        end: Char
```

Checked at construction — `CharRange start: 'z' end: 'a'` is rejected before any fold sees it.

---

## 7. The Syntax Itself

### 7.1 Your declarations are your lexer

§2.3 showed the trick without naming it: the "built-in" types are ordinary `data` declarations, and
their pattern constructors are **lexical rules** — the lexer is driven by the `data` declarations in
scope, so the set of literal shapes in a program is chosen by the program.

The pattern language is a flat regular fragment (no alternation, no groups — decompose with variants
instead), compiled to a fast table-driven matcher, capped at 80 source characters and 80 consumed
characters — hygiene bounds, stated loudly at the edges.
([spec §1.3](./theory/surface-syntax.md#13-pattern-matched-data-types))

### 7.2 Three precedence levels — no ladder

Three levels, strictly ordered (unary > binary > keyword); **no precedence ladder within binary
operators**. All binary operators name folds, evaluated left-to-right:

```lapis
1 + 2 * 3           /* 9 — parses as (1 + 2) * 3 */
1 + (2 * 3)         /* 7 — explicit parentheses for mathematical grouping */
xs append: 3        /* keyword form: multi-argument */
Color Red toHex     /* unary chains: left to right */
```

No table of seventeen precedence levels to memorize. If grouping matters, say so.
([spec §2](./theory/surface-syntax.md#2-expression-precedence))

**Reads follow the uniform access principle.** An operation without input is read as a property;
with input, it's called:

```lapis
Color Red toHex       /* property — parameterless fold */
xs append: 3          /* method — the fold carries an input */
```

No `()` vs property distinction to remember per operation: the declaration's shape decides, and it
reads the same everywhere.

### 7.3 Layout

Significant indentation, fixed 4-space unit, declaration bodies and case tables shaped by columns.
Newlines separate body lines; case arms may be inline or indented:

```lapis
data Color
    Red
    Green
    Blue
    #[0-9A-F]{6}
```

Comments follow the same layout logic: a comment on its own line describes the construct beneath it
(forward association); a comment trailing an expression records that expression's result. Blank
lines separate the groups — a reader-facing style rule, never a grammar rule: reformatting blank
lines can never change which construct a comment describes.
([spec §6](./theory/surface-syntax.md#6-indentation-strategy))

### 7.4 Naming conventions — the position tells you the case

Names carry their role in their case, checked at declaration:

| Role                          | Convention         | Example           |
| ----------------------------- | ------------------ | ----------------- |
| Type, variant, unfold         | PascalCase         | `NatList`, `Cons` |
| Field, fold, map, alias       | camelCase          | `head`, `sum`     |
| Keyword-part references (`#`) | the name it quotes | `#sum`            |

No `I`-prefixes, no `_` prefixes, no Hungarian — the case _is_ the convention, and the compiler
enforces it. (`scan` names follow folds; `merge` names follow their composition — PascalCase when
the pipeline starts with an unfold, camelCase otherwise.)

---

## 8. The Whole Thing At Once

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

    fold pop <para>
        Empty -> Empty
        Push :value :rest -> value , old rest

    unfold FromArray <in: List>
        Empty :arr -> arr isEmpty
        Push :arr -> arr notEmpty | value: arr first rest: arr tail
```

Note `pop`'s `<para>`: it is meant to make `old` available — the original sub-value _before_
folding, for handlers that need both the transformed and the untouched piece. `prev` and `aux`
similarly expose two other common shapes (previous results, auxiliary results) as keywords, not
libraries. ([spec §7](./theory/surface-syntax.md#7-special-references-in-expressions))

> **Not implemented (overview §12.87).** This `pop` is the shape the spec prescribes, and it cannot
> elaborate today: `old`, `prev`, and `aux` are emitted verbatim into core text that has no such
> form, and `<para>`/`<histo>` parse into a spec-record flag nothing reads
> ([#173](https://github.com/lapis-lang/lapis-lang/issues/173)). A fold arm's `Family` binding is
> the _folded_ result (`lc.md` §5.2), so the untouched sub-value has no spelling yet.

---

## 9. The Language in 23 Keywords

| Keyword     | Purpose                                             |
| ----------- | --------------------------------------------------- |
| `data`      | Declare a type by how its values are built          |
| `behavior`  | Declare a type by how its values are observed       |
| `protocol`  | Declare operations a type must provide              |
| `relation`  | Declare linked data with two endpoints              |
| `query`     | Declare a search over generated states              |
| `io`        | Declare a state machine for side effects            |
| `fold`      | Consume a data value                                |
| `unfold`    | Generate values from a seed                         |
| `map`       | Transform fields, structure preserved               |
| `merge`     | Fuse generate + consume into one pass               |
| `scan`      | Every partial result of a fold                      |
| `satisfies` | Assert a type meets a protocol                      |
| `demands`   | Precondition — checked before the operation runs    |
| `ensures`   | Postcondition — checked after, with `old` available |
| `invariant` | A claim that holds before and after                 |
| `rescue`    | Structured recovery when the body fails             |
| `self`      | The current instance (always in scope)              |
| `in`        | A fold's `in:` value (always in scope in an arm)    |
| `Family`    | "The rest of this data" — recursion in data         |
| `Self`      | "The rest of this behavior" — recursion in behavior |
| `old`       | The original sub-value, before folding              |
| `prev`      | The previous fold's result                          |
| `aux`       | An auxiliary fold's result                          |

There is no special-value spelling: `true`/`false` are `Bool`'s `True`/`False` variants, and a null
value would be a declared variant like `Nil`. That is the entire reserved-word list.

There is no binding former — no `let`, no `in`, no definition keyword. `let x:σ = t in u` exists in
the core calculus as a term, but it is not surface syntax; the surface introduces names only by
declaration (§12.6). One subtlety: `#` is not a keyword and `#name` is not a value — it is a
keyword-part _reference_ (§7.4), resolved against declared names at declaration time (`aux: #depth`,
`merge Total <#From, #sum>`).

---

## 10. What We Left Out, On Purpose

- **No base types.** `Int`, `String`, `Bool` are ordinary `data` types you could have declared
  yourself. Uniformity is what makes laws checkable over _all_ types.
- **No general recursion.** No `fix`, no `while`, no self-call. Totality by construction — no
  termination checker, no fuel monad.
- **No operator precedence ladder.** Uniform binary precedence; parentheses when grouping matters.
- **No alternation inside patterns.** Multiple variants are the decomposition tool — and keep
  patterns compilable to fast table-driven matchers.
- **No `let`-generalization, no polymorphic recursion.** The grammar-native typing is what lets the
  compiler trust the fold shape it is given.

Each restriction _enables_ the payoffs in §4.4. The restriction is the feature.

---

## 11. Where to Read More

| Want…                                      | Read                                                     |
| ------------------------------------------ | -------------------------------------------------------- |
| The hook, in five minutes                  | [`users/why-lapis.md`](./users/why-lapis.md)             |
| The full narrative journey                 | [`users/rationale.md`](./users/rationale.md)             |
| The complete syntax specification          | [`theory/surface-syntax.md`](./theory/surface-syntax.md) |
| The formal semantics (the duality at work) | [`theory/semantics.md`](./theory/semantics.md)           |
| The living prototype                       | [lapis-js](https://github.com/lapis-lang/lapis-js)       |

---

## 12. Findings: the defect vocabulary and the index

Two things live here: the **classes of defect this language actually produces**, and a **one-row
index** from each recorded finding to wherever its record now lives.

The classes are the reason this section exists. A generic reviewer misses every one of them; they
are what `spec-review` (`.github/skills/spec-review/`) checks deliberately. Their common shape:
**the language says one thing in one place and something else everywhere else, and nothing detects
the disagreement.**

### 12.1 The classes

| Class                                  | The question                                                               | Recorded cases                                                                         |
| -------------------------------------- | -------------------------------------------------------------------------- | -------------------------------------------------------------------------------------- |
| **Undeclared name taught by the docs** | Does every type name in the corpus resolve to a built-in or a declaration? | `Number` (§12.18), `Boolean` (§12.31), `Object` (§12.29)                               |
| **Unspellable construct**              | Is every form the spec _teaches_ actually a production?                    | `Block<σ,τ>` (§12.27), `typeParam:` (§12.29), `behavior`/`protocol` (§12.15)           |
| **Two spellings for one concept**      | Does one reference form have one spelling?                                 | `aux d` vs `aux #d` (§12.26)                                                           |
| **Same spelling, two meanings**        | Does one token resolve one way?                                            | `Family` open vs. closed recursion (§12.13); arm-head vs. body juxtaposition (§12.105) |
| **Rule stated, never enforced**        | Is a decided rule enforced at its site, or only recorded in prose?         | `Family` reserved, unenforced (§12.16)                                                 |
| **Grammar vs. corpus drift**           | Do the productions match their own examples?                               | `protocolItem` had no signature form (#113)                                            |
| **Missing arm in a relation**          | Does every constructor of a judgment have a rule?                          | `isSubtype` had no `FamilyType` arm (§12.14)                                           |
| **Silent permissiveness**              | Does the checker accept what it should reject?                             | unknown type names minted a `TypeVar` (§12.29)                                         |
| **Stale evidence**                     | Does the issue's claimed failing case still fail?                          | `Cons(Nil())` became legal; #102's premise expired                                     |

**The last row is the one that bites.** Verify the failing case before reporting it. An issue whose
premise has silently expired is itself a finding — against the tracker, not the code.

### 12.2 The index

Each number is permanent: other documents cite it, so entries are never renumbered or removed. A row
says **what the finding was**, **where its record now lives**, and **what is left to do**.

**Owned — the issue is the record.** Verify against the code before acting on the one-line summary.

| #       | Finding                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                | Owner                                                                                                                                                                                                                                                                                                                                                                                                                                          |
| ------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| §12.18  | `Number` used throughout but declared nowhere; every site is `Int` or `Float`                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          | [#119](https://github.com/lapis-lang/lapis-lang/issues/119) open                                                                                                                                                                                                                                                                                                                                                                               |
| §12.21  | Comments and result annotations: the trailing position is a fragment convention, not a source pairing                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  | [#83](https://github.com/lapis-lang/lapis-lang/issues/83) closed                                                                                                                                                                                                                                                                                                                                                                               |
| §12.27  | Function values: no block literal, no apply production; partial application underived                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  | [#109](https://github.com/lapis-lang/lapis-lang/issues/109) open                                                                                                                                                                                                                                                                                                                                                                               |
| §12.29  | No type variables and no type parameters, permanently — and an unknown name mints a `TypeVar`                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          | [#116](https://github.com/lapis-lang/lapis-lang/issues/116) open                                                                                                                                                                                                                                                                                                                                                                               |
| §12.31  | `Boolean` written throughout; the declared type is `Bool`                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              | [#116](https://github.com/lapis-lang/lapis-lang/issues/116) open                                                                                                                                                                                                                                                                                                                                                                               |
| §12.32  | `identity:` wants a value but `#name` is a reference                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   | [#122](https://github.com/lapis-lang/lapis-lang/issues/122) open                                                                                                                                                                                                                                                                                                                                                                               |
| §12.35  | `properties:` cannot be written: no record-literal production, no law-set node                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         | [#122](https://github.com/lapis-lang/lapis-lang/issues/122) open                                                                                                                                                                                                                                                                                                                                                                               |
| §12.39  | `OpRef.qualifier` has no grammar path and no core spelling                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             | [#84](https://github.com/lapis-lang/lapis-lang/issues/84) closed — item deferred                                                                                                                                                                                                                                                                                                                                                               |
| §12.40  | A `map` declaration parsed and no pass produced anything from it. **Closed by fix:** a map is field-keyed (`surface-grammar.md` §4.3) and elaborates to a fold that rebuilds every variant with its named fields transformed and the rest copied, currying a hygienic lambda per `in:` and naming its result carrier in each construction (`elaboration.md` §4.4). Resolution checks that a transform's key names a declared field (`unknown-field`), that `in` is read only where declared, that `inverse:` is a map-only key (`unknown-spec-key`), and that `inverse: #f` names a declared operation with no second claimant (`duplicate-inverse`). A map is an operation a body may send to. **Deferred:** installing the `inverse` law — the core kind exists and is screened (`lc.md` §7.2), but the surface installs no laws until `properties:` parses (§12.35)                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 | [#124](https://github.com/lapis-lang/lapis-lang/issues/124) closed                                                                                                                                                                                                                                                                                                                                                                             |
| §12.41  | The law vocabulary is a provisional subset of the prototype's                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          | [#122](https://github.com/lapis-lang/lapis-lang/issues/122) open                                                                                                                                                                                                                                                                                                                                                                               |
| §12.42  | `elaboration.md` §4.5 specifies seven `merge` rules — three compositions (hylomorphism, prepromorphism, metamorphism) and four fusion rules (map-map, inverse elimination, involutory cancellation, Horner) — and **none** is implemented: `src/core/` has no rewrite pass, no pass consumes `E` to produce a term, and the only executed exploit is a test-local helper. Three need prerequisites that do not exist: `merge` has no production (#125), and no law installs from source (#122). The prototype states the position for Horner: each fold completes its own traversal                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    | [#128](https://github.com/lapis-lang/lapis-lang/issues/128) open                                                                                                                                                                                                                                                                                                                                                                               |
| §12.43  | `closure()`'s and `explore()`'s termination measures unstated                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          | [#127](https://github.com/lapis-lang/lapis-lang/issues/127) open                                                                                                                                                                                                                                                                                                                                                                               |
| §12.44  | Protocol `<:` admits one parent, so a multi-parent protocol has no spelling                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            | [#126](https://github.com/lapis-lang/lapis-lang/issues/126) open                                                                                                                                                                                                                                                                                                                                                                               |
| §12.45  | `merge`, `scan`, `satisfies:` and a data-body `unfold` have no production                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              | [#125](https://github.com/lapis-lang/lapis-lang/issues/125) open                                                                                                                                                                                                                                                                                                                                                                               |
| §12.46  | A fold's arm-key set is unvalidated in both implementations                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            | [#84](https://github.com/lapis-lang/lapis-lang/issues/84) closed                                                                                                                                                                                                                                                                                                                                                                               |
| §12.47  | `elaborateProgram` had no error channel                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                | [#133](https://github.com/lapis-lang/lapis-lang/issues/133) closed                                                                                                                                                                                                                                                                                                                                                                             |
| §12.48  | A fold's `in:` value was bound by no rule                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              | [#130](https://github.com/lapis-lang/lapis-lang/issues/130) closed                                                                                                                                                                                                                                                                                                                                                                             |
| §12.49  | Binary operators have no core counterpart                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              | [#129](https://github.com/lapis-lang/lapis-lang/issues/129) — closed by the `#` application sigil (below)                                                                                                                                                                                                                                                                                                                                      |
| §12.50  | A fold re-sending its own name cannot enter `Ω`; keying is open, so two types cannot share one                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         | [#131](https://github.com/lapis-lang/lapis-lang/issues/131) closed; keying is [#152](https://github.com/lapis-lang/lapis-lang/issues/152) — `Ω` is `(owner, name)` (`lc.md` §2.5)                                                                                                                                                                                                                                                              |
| §12.51  | Duplicate binding sites accepted everywhere a name is introduced                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       | [#136](https://github.com/lapis-lang/lapis-lang/issues/136) closed by fix — one name, one introduction per site                                                                                                                                                                                                                                                                                                                                |
| §12.52  | A contract clause's body is walked by resolution but no clause elaborates: a clause-bearing operation reports `unevaluated-contract`, its definition is byte-identical to the same fold without the clause, and the body is never typed as a predicate. The clause head may be empty because it is a parameter list (§4.5) — `demands _` discards the slot it does not use — and a map takes the same clause set                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       | [#187](https://github.com/lapis-lang/lapis-lang/issues/187) open — the surface half closed with [#135](https://github.com/lapis-lang/lapis-lang/issues/135) and [#186](https://github.com/lapis-lang/lapis-lang/issues/186)                                                                                                                                                                                                                    |
| §12.53  | Repetition was quadratic upstream: any lexeme run overflowed near 1,000 items — [lang-forma#47](https://github.com/lapis-lang/lang-forma/issues/47) closed by 1.3.0; the remaining nesting cost is §12.80                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              | [lang-forma#47](https://github.com/lapis-lang/lang-forma/issues/47) closed, [#134](https://github.com/lapis-lang/lapis-lang/issues/134) closed as §12.80's duplicate                                                                                                                                                                                                                                                                           |
| §12.54  | No prefix operation form — the suffix send is the language's                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           | [#103](https://github.com/lapis-lang/lapis-lang/issues/103) open                                                                                                                                                                                                                                                                                                                                                                               |
| §12.55  | An empty forest means both "no parse" and "rejected"                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   | [#99](https://github.com/lapis-lang/lapis-lang/issues/99) open                                                                                                                                                                                                                                                                                                                                                                                 |
| §12.56  | A spec record accepts a repeated key and keeps the first. **Closed by fix:** resolution reports `duplicate-spec-key` for a repeated `in:`, `out:`, `properties:`, `aux:`, `para` or `histo`, naming the key and the fold, so the silent first-match read in `declaredSpecType`'s `find` is unreachable for a duplicate. Key _order_ is observationally insignificant — each key is looked up by name rather than by position — which the spec should state rather than leave to luck                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   | [#138](https://github.com/lapis-lang/lapis-lang/issues/138) open — the check landed with [#130](https://github.com/lapis-lang/lapis-lang/issues/130); docs residual only                                                                                                                                                                                                                                                                       |
| §12.57  | `opWellFormedness` never compared a parameter's type                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   | [#133](https://github.com/lapis-lang/lapis-lang/issues/133) closed                                                                                                                                                                                                                                                                                                                                                                             |
| §12.58  | A fold's `in:` never reached its own definition                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        | [#133](https://github.com/lapis-lang/lapis-lang/issues/133) closed                                                                                                                                                                                                                                                                                                                                                                             |
| §12.59  | `prelude.md` §3.2 contradicted its own declaration and the resolver                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    | [#130](https://github.com/lapis-lang/lapis-lang/issues/130) closed                                                                                                                                                                                                                                                                                                                                                                             |
| §12.60  | An arm head's binding count and names were unvalidated against the variant                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             | [#130](https://github.com/lapis-lang/lapis-lang/issues/130) closed the count; [#143](https://github.com/lapis-lang/lapis-lang/issues/143) closed the names                                                                                                                                                                                                                                                                                     |
| §12.61  | A fold whose result type differs from its carrier typed as `Any`                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       | [#140](https://github.com/lapis-lang/lapis-lang/issues/140) closed                                                                                                                                                                                                                                                                                                                                                                             |
| §12.62  | An arm binding can shadow the fold's `in:` parameter                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   | [#141](https://github.com/lapis-lang/lapis-lang/issues/141) closed                                                                                                                                                                                                                                                                                                                                                                             |
| §12.63  | The surface could name a binder `in`; the core cannot spell it                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         | [#141](https://github.com/lapis-lang/lapis-lang/issues/141) closed                                                                                                                                                                                                                                                                                                                                                                             |
| §12.65  | Every literal is emitted verbatim; the core has no production for any                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  | [#145](https://github.com/lapis-lang/lapis-lang/issues/145) closed                                                                                                                                                                                                                                                                                                                                                                             |
| §12.66  | Four documents taught the retired `in:`-as-arm-binding spelling. **Partly closed:** the sites the issue listed are fixed, but six remain — `overview.md` §3.1's `append` and `syntax-design.md`'s `contains`/`append` still write `Nil :in ->`, which the `in` keyword retired and which no longer parses                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              | [#146](https://github.com/lapis-lang/lapis-lang/issues/146) closed — residual six sites swept with [#180](https://github.com/lapis-lang/lapis-lang/issues/180)                                                                                                                                                                                                                                                                                 |
| §12.67  | A recursive operation does not terminate at evaluation, even on a base-case input                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      | [#148](https://github.com/lapis-lang/lapis-lang/issues/148) closed                                                                                                                                                                                                                                                                                                                                                                             |
| §12.68  | A fold's capture scan bound a recursive field to the carrier, so a non-carrier result could not type                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   | [#150](https://github.com/lapis-lang/lapis-lang/issues/150) closed                                                                                                                                                                                                                                                                                                                                                                             |
| §12.69  | `nil`/`true`/`false` were reserved value spellings with no declaration and no denotation                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               | [#145](https://github.com/lapis-lang/lapis-lang/issues/145) closed by decision — a value spelling is a declared constructor                                                                                                                                                                                                                                                                                                                    |
| §12.70  | An operation reference is never resolved, so an undeclared operation name or an out-of-scope binding is reported as a whole-definition type error. Every operation position — reference, operator, and postfix message — now resolves against the enclosing body's bindings and the whole-program operation set                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        | `src/surface/resolve.ts` (the `unknown-operation` reason, `requireOperationName`, and a scope threaded through the expression walk) — closed by fix                                                                                                                                                                                                                                                                                            |
| §12.72  | A `fold` could not be named with a symbol, so no operation could have a symbolic identity                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              | [#129](https://github.com/lapis-lang/lapis-lang/issues/129) closed by the declaration form (`surface-grammar.md` §2.3)                                                                                                                                                                                                                                                                                                                         |
| §12.73  | `surface-syntax.md` §2.1 claimed six grouping characters are operator characters; no production admitted any                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           | `surface-grammar.md` §2.3 — the set is pinned, with the delimiter argument                                                                                                                                                                                                                                                                                                                                                                     |
| §12.74  | The op-reference scanner was quote-blind, so a pattern's text reported a phantom dependency                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            | `src/core/ops.ts` `scanOpReferences` — quoted spans are stripped before the sigil-anchored match                                                                                                                                                                                                                                                                                                                                               |
| §12.76  | A field read (`somePoint x`) resolves clean and cannot elaborate: the selector is emitted as an operation reference. **Decided:** a field is not a selector — uniform access is stated in terms of parameterless folds, and a field is read by a declared projection fold. The representative case is a type whose variants present one value differently (`Cartesian x:` / `Polar r: theta:`), where `x` is a computation on one variant and a slot on another, so no field read can denote it; the accessor may still carry the field's name. Resolution names the field and the readable form. **Left:** the diagnostic carries no span, which is #99's                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             | [#157](https://github.com/lapis-lang/lapis-lang/issues/157) open — the decision landed, the span is [#99](https://github.com/lapis-lang/lapis-lang/issues/99)'s                                                                                                                                                                                                                                                                                |
| §12.75  | `not` was a surface keyword while `prelude.md` §3.3 declares it an operator on `Bool`, so the prelude's own Boolean negation could be neither declared nor sent. `not` is not a keyword: the keyword list is 19, and `fold not` / `b not` parse, install and compute                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   | `src/surface/lexemes.ts` (`SURFACE_KEYWORDS`), `surface-grammar.md` §2.5 — closed by fix                                                                                                                                                                                                                                                                                                                                                       |
| §12.77  | `_` is documented as a discard but was an ordinary `ident`, so an arm bound and read it and a field or operation could be named `_`; `_` is now a token — the arm-head discard, reserved and unspellable elsewhere                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     | [#159](https://github.com/lapis-lang/lapis-lang/issues/159) closed                                                                                                                                                                                                                                                                                                                                                                             |
| §12.78  | `TypeRegistry`'s variant index is keyed by variant name alone, so a second carrier declaring one variant name REPLACES the first — `Map.set`, last writer wins. It is reachable from source through a parent/child pair, which resolution treats as one lineage: the emitter left the carrier to that index whenever the author wrote no qualifier, so a value's type identity — and for an omitted `out:`, the inferred result type itself — depended on declaration order. **The surface no longer consults it:** elaboration names the carrier in every construction it emits                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       | [#161](https://github.com/lapis-lang/lapis-lang/issues/161) closed by fix for the emitter half — `design-decisions.md` §"Operation identity is the carrier and the name"; the registration policy and the keying model stay in [#161](https://github.com/lapis-lang/lapis-lang/issues/161)/[#86](https://github.com/lapis-lang/lapis-lang/issues/86)                                                                                           |
| §12.79  | Data subtyping is structural (`S-Data-Width` has no name condition), so unrelated same-shaped types are mutual subtypes while `equals` says they differ                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                | [#162](https://github.com/lapis-lang/lapis-lang/issues/162) — **decided:** the relation is family-scoped (the same declaration, or a declared `<:` descendant), so unrelated same-shaped carriers are unrelated and `equals`'s declaration test is the verdict the relation agrees with. `lc.md` §4.2–§4.3, `design-decisions.md` §"Data and codata subtyping are family-scoped". Whether a module instance is a declaration is left to §12.24 |
| §12.80  | The comment scanner's content alternation overlapped its opener, so a run of `/` and `*` cost 2^n derivations. **Closed by fix:** a comment is one level (the first close delimiter ends it), so the content arms are lexically disjoint and the scan is linear — §2.6 now states the flat rule and the trade it buys                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  | [#163](https://github.com/lapis-lang/lapis-lang/issues/163) closed                                                                                                                                                                                                                                                                                                                                                                             |
| §12.81  | A qualified construction's qualifier was validated at resolution, then dropped by the emitter, so the core constructed whichever carrier its name-keyed index held and the arguments could land in the wrong slots                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     | [#165](https://github.com/lapis-lang/lapis-lang/issues/165) closed — the core spells a qualified construction `#T Cₖ(…)` (`lc.md` §2.2)                                                                                                                                                                                                                                                                                                        |
| §12.82  | The derivation fragment's construction node kept only the variant name, so a rendered term re-parsed to whichever type the index held — a different carrier from the one the source named                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              | `src/core/derivation.ts` — the node carries its carrier and `renderTerm` restores `#T`; `termEquals` compares it                                                                                                                                                                                                                                                                                                                               |
| §12.83  | An arm's variant was looked up by scanning every published type, so when two carriers declare one variant name the emitter could bind the other carrier's fields — a handler whose arity nothing checked. The lookup is now scoped to the fold's own carrier, the same type the body's typing reads                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    | `src/surface/elaborate.ts` (`declaringVariant`) — closed by fix; `surface-grammar.md` §4.1 states the variant is the carrier's                                                                                                                                                                                                                                                                                                                 |
| §12.84  | A fold's `in:`/`out:` resolve through a name-keyed handle map, so two types sharing a name would resolve to whichever registered last. Today `buildAll` throws on a duplicate declaration name and resolution reports `duplicate-declaration`, so the map is total; under modules two instances legitimately share a name and the map is not                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           | `src/surface/elaborate.ts` (`publishedHandles`); a type identity is the module system's call (`design-decisions.md` §"Operation identity is the carrier and the name")                                                                                                                                                                                                                                                                         |
| §12.85  | A `_` in message position (`Z _`, a keyword slot) has no production and no stated meaning — the one token position neither decided nor reserved by name. Whether the selector slot admits a discard at all is open                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     | [#170](https://github.com/lapis-lang/lapis-lang/issues/170) open                                                                                                                                                                                                                                                                                                                                                                               |
| §12.86  | A fold arm's `self` names nothing. The core binds `self` only for an unfold generator, and a fold handler's context is built from the variant's field bindings alone, so a body reading it emitted an unbound identifier and the whole definition reported `not-well-formed`. Resolution now rejects it at the reference with a reason naming the remedy; `elaboration.md` §2.1's gloss is corrected                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   | [#172](https://github.com/lapis-lang/lapis-lang/issues/172) closed — rejected at resolution; `protocol`/`unfold` have no production, so their `self` is decided but unreachable                                                                                                                                                                                                                                                                |
| §12.87  | `old`, `prev` and `aux` are emitted verbatim into core text that has none of them, so every paramorphism/histomorphism/zygomorphism read fails as one whole-definition type error, and `<para>`/`<histo>` parse to a spec-record flag nothing reads. The corpus's `pop` (`overview.md` §8, `elaboration.md` §4.1) cannot elaborate                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     | [#173](https://github.com/lapis-lang/lapis-lang/issues/173) open                                                                                                                                                                                                                                                                                                                                                                               |
| §12.88  | A line's trailing spaces could be split between `lineEnd`'s two space productions in `n + 1` ways, so the forest was `(n + 1)^k` for `k` lines — 32 spaces on two lines exceeded the engine's value budget, with no comment involved. **Closed by fix:** the production's two alternatives are disjoint on whether a comment is present, and §2.7 states the rule; a long run of spaces is still superlinear from `many()`, which is §12.53's shape                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    | [#175](https://github.com/lapis-lang/lapis-lang/issues/175) closed                                                                                                                                                                                                                                                                                                                                                                             |
| §12.89  | A construction's `key: value` pairs could not continue onto a following line, so `examples/quadratic.lapis`'s `roots` fold had no spelling that parsed. `surface-grammar.md` §1 and §4 L1 already said "continuation lines are indented further", so the rule was stated and the production absent. **Closed by fix:** every pair may begin a line at the column of the body the construction sits in (12) — not a fourth tier, but that body's own column. A keyword part's value does not continue, so `x a: E` then `b: E` is still a parse error, and the separator carries no space production of its own (§12.88's rule) so a trailing space cannot double the forest                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            | [#176](https://github.com/lapis-lang/lapis-lang/issues/176) closed by fix — `src/surface/grammar.ts` (`namedFields`), `surface-grammar.md` §4                                                                                                                                                                                                                                                                                                  |
| §12.91  | Seven worked examples across five documents declare a fold's result as `out: Family`. `Family` is the μ-bound type variable — the recursive position inside a field — not the carrier, so the declaration says the operation returns the type's own variable and every one is `not-well-formed` (`returns List, which is not <: the declared out: Family`). A self-map names its carrier or spells `Self`; omitting `out:` infers the arms' LUB. Several of the same examples also prefix a construction with `Family` (`Nil -> Family Nil`), which has no production                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  | [#180](https://github.com/lapis-lang/lapis-lang/issues/180) open                                                                                                                                                                                                                                                                                                                                                                               |
| §12.92  | A declared `out:` that differs from the carrier rejected an arm returning a folded subterm. `T-Fold` types a variant arm as `Fᵢ(σ)[α := σ]`, so a recursive field is the fold's _result_; the per-arm `out:` diagnostic bound it to the **carrier** instead. **Closed by fix:** `FoldContext.substitution` carries σ — the declared `out:` when checking an arm against it, the carrier only as the seed for asking whether the arms agree, a seed cannot move a fixpoint's limit. `fold flatten <out: List>` over `Tree` now installs as `Tree → List`                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                | `src/surface/elaborate.ts` (`armBodyType`); [#181](https://github.com/lapis-lang/lapis-lang/issues/181) closed                                                                                                                                                                                                                                                                                                                                 |
| §12.93  | The law machinery sampled a carrier's inhabitants by evaluating a BARE constructor source (`Wrap(f0)`), so with two carriers declaring one variant name `samplesFor(A)` returned a `B` value. The exhaustion sweep validates the sample's carrier and refuses a mismatch, so a legitimate law over the colliding name was rejected as unprovable rather than answered wrongly — a false rejection, not a wrong result                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  | `src/core/law_checking.ts` — the sample names the carrier it samples; closed by fix                                                                                                                                                                                                                                                                                                                                                            |
| §12.94  | A construction whose variant NO type in the emitting declaration's reach declares — a fold over `Tree` with `out: List`, constructing `Nil` where `Tree` declares no `Nil` — has no carrier the emitter can derive. Emitting it bare hands the choice to declaration order; picking the result carrier is a guess that fits one example. Rejected at elaboration, naming the declaring types and the remedy (`List Nil`)                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               | `src/surface/elaborate.ts` (`constructionOwner`) — closed by fix; the remedy is the qualified construction [#165](https://github.com/lapis-lang/lapis-lang/issues/165) made spellable                                                                                                                                                                                                                                                          |
| §12.95  | A `map`'s `out:` was not required to be a data type: a non-`DataType` result (`Any`, `Nothing`, `Family`) substituted the declaring type for the carrier, so the rebuild succeeded, the emitted term typed as the declaring type, and `Ω` accepted the result because `T <: Any`. **Closed by fix:** `out:` must name a data type, and the map is rejected otherwise                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   | [#161](https://github.com/lapis-lang/lapis-lang/issues/161) closed by fix — `src/surface/elaborate.ts` (`elaborateMap`)                                                                                                                                                                                                                                                                                                                        |
| §12.96  | A `map`'s rebuild named the result carrier but took its argument order from the **declaring** variant, so when the two types declare the same fields in different orders each argument landed in the other type's slot — silently whenever the swapped fields share a type, and as a type error otherwise. **Closed by fix:** the result variant is the single authority for the carrier and the order, as it is for a construction the author wrote                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   | [#161](https://github.com/lapis-lang/lapis-lang/issues/161) closed by fix — `src/surface/elaborate.ts` (`elaborateMap`)                                                                                                                                                                                                                                                                                                                        |
| §12.97  | A `map` had no contract-clause production, so writing a `map`'s `demands` made the whole program unparseable while the same `map` without one elaborated and ran. **Closed by fix:** both operations share one contract form — a clause is case-arm shaped (`kind names -> body`), precedes its items as one block separated by a gap, and the three kinds are keywords because a `map` transform and a clause otherwise accept the same token sequence                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                | `src/surface/grammar.ts` (`contractClauseProd`); [#186](https://github.com/lapis-lang/lapis-lang/issues/186) closed                                                                                                                                                                                                                                                                                                                            |
| §12.98  | All three contract clauses are fully specified and implemented nowhere: a fold with and without a `demands:` emits byte-identical core source, the body is never typed as a predicate, and the core has no `Result`/`Error` to raise against — so the missing work is the whole contracts stage, not one construct                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     | [#187](https://github.com/lapis-lang/lapis-lang/issues/187) open                                                                                                                                                                                                                                                                                                                                                                               |
| §12.99  | A contract clause was written `kind: names                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             | expr`, so`                                                                                                                                                                                                                                                                                                                                                                                                                                     |
| §12.100 | `self` resolved in a `map` transform and was emitted verbatim, so `x v -> self` produced `#T C(self)` and failed as one whole-definition type error with no span. A transform receives one field's value, never the instance, so the name denotes nothing there                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        | `surface-grammar.md` §4.2                                                                                                                                                                                                                                                                                                                                                                                                                      |
| §12.101 | A contract clause's head carried no rule: any number of any names bound anything, so `demands a b c d e`, `demands err`, `ensures retry` and `rescue self err args retry` all resolved. The head is now the argument list its body is applied to — `demands self`, `ensures self old result`, `rescue self err retry`, with the operation's `in:` last where it declares one — and nothing in a clause is ambient, so `self` is readable only where the head binds it, a wrong count is `clause-arity`, a wrong name `clause-name`, and `_` discards a slot (`surface-grammar.md` §4.5)                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                | [#110](https://github.com/lapis-lang/lapis-lang/issues/110) closed                                                                                                                                                                                                                                                                                                                                                                             |
| §12.102 | A prefix read's operand is never resolved. `old f`, `prev f` and `aux f` take a bare `ident`, and resolution never checks that it names a field of the carrier or an operation, so `old missingField` and `aux noSuchFold` resolve clean and are reported only as one whole-definition `not-well-formed` at elaboration. A bare undeclared name in the same position IS caught (`unknown-operation`), so this is the prefix form's operand, not the expression walk. The core half — the reads have no core counterpart at all — is [#173](https://github.com/lapis-lang/lapis-lang/issues/173)                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        | [#190](https://github.com/lapis-lang/lapis-lang/issues/190) open                                                                                                                                                                                                                                                                                                                                                                               |
| §12.103 | A send's name is never checked when the receiver is not a variant. `pred bogus: Zero` and `pred pred` over an arm binding resolve clean, while the same send to a constructor is `selector-mismatch`; the check lived in `validateConstruction`, so only a construction receiver reached it. A selector names an operation in EVERY send position — the receiver is the one place a binding may stand — so a message, operator, or keyword-part key must be a declared operation, and a `pascalIdent` receiver is a different node (a `construction`) the parser builds. The two reasons stay distinct because the judgments do: a construction's parts name a variant's FIELDS, so a wrong one is `selector-mismatch`, while a send's key names an OPERATION, so a wrong one is `unknown-operation`; more than one keyword part is `selector-arity`, since a selector has one part at most (an operation takes the receiver and at most one `in:` value). A field's remedy matches the send form it is offered for — a bare send is satisfied by a parameterless fold, a keyword send needs one declaring an argument — which is also why the retired `value:` spelling cannot be an application form in any position. Closed by fix in all three send positions (`surface-grammar.md` §2's selector paragraph)                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       | [#191](https://github.com/lapis-lang/lapis-lang/issues/191) closed                                                                                                                                                                                                                                                                                                                                                                             |
| §12.104 | A `rescue` handler cannot retry. `retry` is a closure the machinery builds over the operation's new arguments (`elaboration.md` §5.3, `semantics.md` §6.1), not the operation itself, so calling it needs a function-typed value and an application form — and the surface has neither: `typeExpr` is `atomType`, so no declaration states a function type, and `retry 0`, `(retry 0)`, `f(0)` and `#retry(0)` are all no-parse. The corpus's four rescue examples wrote `retry value: 0`, which is a keyword send naming the operation `value:0`, not an application. The core applies a function-typed binder correctly (`\f:(Any -> Any). \x:Any. f x` types), so the gap is the surface's                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          | [#193](https://github.com/lapis-lang/lapis-lang/issues/193) open                                                                                                                                                                                                                                                                                                                                                                               |
| §12.105 | A head's binders are written with a `:` marker — `M :a :b`, `contents :x` (and `Empty :arr` for an unfold arm, once `unfold` has a production) — and are the author's names, not the declaration's. Two heads spelled one juxtaposition with two meanings: a fold arm's `M a b` was a pattern over the declaration (each binder being the field's own name) while `a b` in a body is a send, so the head read like an order-insensitive construction selector while behaving positionally. `field-name-mismatch` existed only to enforce that resemblance, which made `M x y` an error while `M b a` could not be told from a rename. The marker says who chose the name, which is the only question a head has to answer: `:` for an author's name (arm binders, an unfold seed, a `map` transform's parameter), bare for one the declaration or the machinery supplies (a clause head's `self`/`old`/`result`, and `_` everywhere). **A second defect surfaced in the same code and is fixed with it:** a discarded slot is spelled with the field's _declared_ name, and that fallback was never checked against the binders beside it, so `X :b _` emitted `X(b b)` — one handler binding one name twice, where the second wins and the body silently reads the discarded field. Every emitted binder now comes from one hygiene rule (`freeBinderName`), which also closes a pre-existing case where a field named `in_` could shadow the `in:` lambda through a discard. Consequences: `field-name-mismatch` retires and an arm's binders become a real `duplicate-binding` site; `reserved-binding-name` now reaches an arm head, which the old spelling kept unreachable; and a clause head is compared as a **set** against its kind's slots, so `ensures self result old` is the same clause as `ensures self old result` — the construction rule (§12.38) read at a clause head, since `old` identifies the snapshot wherever it is written | `_docs/theory/surface-grammar.md` §2.2.1, §4.1, §4.2, §4.3, §4.4, §4.5; `src/surface/grammar.ts`, `resolve.ts` — closed by fix                                                                                                                                                                                                                                                                                                                 |
| §12.106 | A recursion-scheme argument names something, and nothing checked it — at either end. At the read site `old f`, `prev f` and `aux d` take a bare `ident` that resolution walked past, so `old missingField` and `aux noSuchFold` resolved clean and surfaced only as one whole-definition `not-well-formed`; a bare undeclared name in the same position IS caught, so the hole is the prefix form's operand. **`old`/`prev` take an arm binder, not a field** — an arm head makes no claim about the declaration's names, so "a field of the carrier" is not the rule. **Closed by fix:** an operand is resolved at the read site (`old`/`prev` against the body's scope, `aux` against the **declaring type's own** operations, since `elaboration.md` §4.3 puts the companion on the same carrier), `aux:`'s spec-record operand is resolved the same way its sibling `inverse:` already was, and a read whose fold declares no `<para>`/`<histo>`/`<aux: …>` is `unknown-operation` naming the scheme                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               | `surface-grammar.md` §2.9 — [#190](https://github.com/lapis-lang/lapis-lang/issues/190) closed by fix                                                                                                                                                                                                                                                                                                                                          |
| §12.107 | **Partially closed:** `result`, `err` and `retry` are now readable (the clause head is name-keyed). What survives is narrower and worse: `old` as a **slot** is unreachable (a bare `old` and `(old)` are no parse), and `old <anything>` in a clause body is exempted from **both** premises a paramorphism read requires — it resolves `ok` with no `<para>` declared and with an operand that is not in scope, while the same spelling in an arm body is `unknown-operation`. `rejectUnintroducedReference` skips `requireSchemeRead` entirely for this one case. Original report: a contract clause body cannot read three of its own slots. `CLAUSE_SLOTS` binds `self old result` for `ensures` and `self err retry` for `rescue`, and the head is supposed to be the body's whole scope — but `result`, `err` and `retry` parse as bare operation references and are `unknown-operation`, while `old` is a keyword in the reference production, so it shadows the slot: `old size` parses as the _paramorphism read_ rather than the slot sent a message, and a bare `old` or `(old)` is no parse at all. Only `self` works. So the corpus's `result size = old size - 1` cannot denote the postcondition. It resolves `ok` anyway, because `size` is a name the clause HEAD binds (the slot set is the body's scope), not because it names a field — a clean verdict for a body that reads a name bound to a different argument                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                | `surface-grammar.md` §4.5; `src/surface/resolve.ts` `CLAUSE_SLOTS` — [#197](https://github.com/lapis-lang/lapis-lang/issues/197) open                                                                                                                                                                                                                                                                                                          |
| §12.108 | (`T ~ T'`) has two candidate readings and only one is observable. A declared chain is a relation between _instances_ (`descendsFrom`, object identity: `parent` links are published types); the reflexive case — `T` and `T'` are the same type — is `S-Refl`'s, and `isSubtype` runs `S-Refl` (on `equals`) **before** dispatching on kind. **Resolved:** `~` is the declared chain alone (`inSameFamily`), and it deliberately does not restate the reflexive case, because a second definition of a judgement that already has one is unreachable by construction. Consequence: whether the reflexive case reads as _name_ (`equals`) or _instance identity_ is **unobservable through `isSubtype`**, since the two agree on every pair that reaches the premise. `CodataType.equals` therefore needs no separate predicate. The only caller that can see the difference is the registry's pattern re-claim, which needs the strict directional form                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                | `lc.md` §4.2–§4.3; `src/core/types.ts` `inSameFamily`/`descendsFrom` — [#162](https://github.com/lapis-lang/lapis-lang/issues/162); instance identity for module instantiations left to §12.24                                                                                                                                                                                                                                                 |
| §12.109 | `Family` reads as family polymorphism but is not. Both frameworks that define the term — Ernst (ECOOP 2001) and Oliveira & Cook's object algebras (ECOOP 2012) — give an operation a second type for the family it is _installed in_, so an inherited operation reaches an override in a subtype. Lapis spells one type in a signature (`Self`) and has no type parameters, so that capability is out of scope by decision, not by omission. Meanwhile `Family` is the μ-bound recursive FIELD: legal in a variant's field type and nowhere else. A bare `Family` in an arm body emits the carrier's name (`Cons(head tail) -> List`), which is not a value, so the definition fails its own type check instead of being refused at resolution where the author could be told; a `Family Cₖ(…)` construction has no production, so it is a parse failure with no span. Nothing detects the name collision — the corpus taught `out: Family` for years against this ledger entry's own subject.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         | `design-decisions.md` §"Design rationale narrative" 1; `prelude.md` §3 — [#201](https://github.com/lapis-lang/lapis-lang/issues/201) open                                                                                                                                                                                                                                                                                                      |
| §12.110 | A `data` field typed with the declaration's own name closes the recursion silently. `Family` is open recursion (`α` of the μ-term) and by-name is closed (§12.12), and both parse, so nothing warns: `Cons head: Any tail: List` inside `data List` is well formed and builds the same values as `tail: Family`. The difference appears only under a fold whose result is another type. With `fold count <out: Nat>`, `tail: Family` makes the arm's `tail` a σ (`Nat`) and `Nat Succ pred: tail` installs; with `tail: List` the same arm is `not-well-formed`, and recursing over the field (`tail length`) is a `self-reference` because a closed field is a sub-value rather than the fold's induction. So the carrier-name spelling cannot express a recursive fold at all — it is a legitimate but strictly weaker declaration with no diagnostic marking the loss.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              | `prelude.md` §3.2; `lc.md` §5.2 — [#200](https://github.com/lapis-lang/lapis-lang/issues/200) open                                                                                                                                                                                                                                                                                                                                             |
| §12.111 | Five of the surface's six declaration forms have **no production at all**: `declarationProd()` is `dataDeclProd()` alone, so `protocol`, `behavior`, `relation`, `query` and `io` are parse failures rather than rejections, and a source writing one gets an empty forest with no span (§12.55). The grammar's own header records the gap, but no issue owned it, and its consequences are not contained: #126 is scoped as edits to a `protocolDecl` production that does not exist, and #127's acceptance (`closure()` over a cyclic relation) cannot be exercised because neither `relation` nor `query` parses. The distinction from §12.45 is the layer — this is the `declaration` arm, that is a `dataBodyItem` arm — and the two need different prerequisites: a `protocol` needs protocols to exist before its arity can be pinned.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          | `surface-grammar.md` §4.3, §5, §9; `src/surface/grammar.ts` `declarationProd` — [#204](https://github.com/lapis-lang/lapis-lang/issues/204) open                                                                                                                                                                                                                                                                                               |

**Decided, instructive, no issue — the class they illustrate is the record.** These closed by a
decision, so there is nothing left to do; they stay because each is the clearest instance of a class
in §12.1, and the review skill cites them by number.

| #      | Finding                                                                                                                                                                              | Where the rule now lives                                                |
| ------ | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ | ----------------------------------------------------------------------- |
| §12.6  | There is no definition form: names are declared, never bound                                                                                                                         | `design-decisions.md` §"Program shape and name introduction"            |
| §12.12 | `Family` is open recursion (α); by-name is closed                                                                                                                                    | `design-decisions.md` §"Core calculus"; `lc.md` §4.2                    |
| §12.13 | A type named `Family` resolves to the user's type, silently flipping the discipline                                                                                                  | Resolved by §12.16                                                      |
| §12.16 | `Family` is reserved in type position, not shadowable                                                                                                                                | `design-decisions.md` §"Core calculus"                                  |
| §12.22 | `Char`'s pattern is `'.'` — the quoted spelling is the pattern                                                                                                                       | `prelude.md` §2                                                         |
| §12.23 | `Symbol` retired; `#name` is a reference, never a value                                                                                                                              | `prelude.md` §2; `elaboration.md` §2.1                                  |
| §12.25 | Surface application is derived from the message chain, not a production                                                                                                              | `design-decisions.md` §"Function values"; `elaboration.md` §2.5         |
| §12.28 | No conditional; `Bool` is a predicate carrier in result position only                                                                                                                | `design-decisions.md` §"No primitive conditional"; `elaboration.md` §10 |
| §12.30 | A protocol member is a kind-marked signature with an optional default                                                                                                                | `elaboration.md` §3.3, §3.7                                             |
| §12.34 | The surface has no function type: `typeExpr` is `atomType`                                                                                                                           | `design-decisions.md` §"Function values"                                |
| §12.36 | Branching over the `Type` universe is opt-in; the case protocol defaults                                                                                                             | `lc.md` §2.1 (the protocol is implementation, not calculus)             |
| §12.37 | Constructor position is resolved for names, selectors, and the constructing type: `unknown-`/`ambiguous-`/`bad-qualifier`/`selector-mismatch`, and a qualifier now reaches the value | `surface-grammar.md` §2.8; `lc.md` §2.2, §5.1                           |
| §12.38 | A construction's keyword sequence **is** its selector; a reorder is an undeclared constructor                                                                                        | `surface-grammar.md` §2.8, §4.1                                         |
| §12.64 | `aux` reads its operand as syntax, so a colliding binding is unreachable through it                                                                                                  | `surface-grammar.md` §4.1; the operand form is #107's                   |
| §12.71 | There is no list or array literal: a container value is a declared constructor                                                                                                       | `surface-syntax.md` §3; `elaboration.md` §2.6; `prelude.md` §2.6        |

**Open, unowned — the spec must pin these, and nothing tracks them yet.** Each is a form this
document teaches that no document decides. The owner is the relevant spec section, so the gap is
visible where it matters even before an issue exists.

| #      | What the document teaches, undecided                                                                                                                                                                                                                                   | Spec section it must land in                            |
| ------ | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------- |
| §12.1  | Unfold use-site syntax (`From: 3` at a call site)                                                                                                                                                                                                                      | `surface-syntax.md` §8                                  |
| §12.2  | The generator arm: `guard \| payload`, the target-typed payload, the seed reading of a recursive field, and `\|`'s role as separator rather than operator                                                                                                              | `surface-syntax.md` §2.1, §2.3, §5.2                    |
| §12.3  | Whether `map` is canonical for "transform each element", and whether it can carry laws                                                                                                                                                                                 | `surface-syntax.md` §5.3                                |
| §12.4  | Mixed named/pattern members in one `data` declaration                                                                                                                                                                                                                  | `surface-syntax.md` §4.1                                |
| §12.5  | Whether `io` has an observe-side dual                                                                                                                                                                                                                                  | `surface-syntax.md` §4.6                                |
| §12.7  | Qualification at construction: bare by default, qualified for ambiguity, and what a bare inherited variant constructs                                                                                                                                                  | `surface-syntax.md` §4.1                                |
| §12.8  | Pattern captures: capture vs type reference, the counted-region reading, `\|` inside patterns, and slice gating                                                                                                                                                        | `surface-syntax.md` §1.3, §9.7                          |
| §12.9  | A pattern constructor is named iff it carries captures or needs disambiguation                                                                                                                                                                                         | `surface-syntax.md` §1.3                                |
| §12.10 | A fold arm over a pattern keys on the type name (one pattern) or the declared constructor name (several)                                                                                                                                                               | `surface-syntax.md` §1.3, §5.1                          |
| §12.11 | A pattern's leftmost-matchable set must exclude `[A-Za-z]`                                                                                                                                                                                                             | `surface-syntax.md` §1.3; enforced in `pattern_lang.ts` |
| §12.14 | A `Family`-typed field must relate to its carrier in `isSubtype`                                                                                                                                                                                                       | `lc.md` §4.2; `subtyping.ts` S-Data-Family arm          |
| §12.15 | Five of the six declaration forms are unimplemented in `src/` — `data` is not one of them                                                                                                                                                                              | `surface-syntax.md` §4.1; `language-design.md` staging  |
| §12.17 | Variant-level subtyping is not a pinned form (and is unstatable without record types)                                                                                                                                                                                  | `surface-syntax.md` §4.1                                |
| §12.19 | The fold option family (`in:`, `old`, `prev`, `aux`, `scan`, wildcard arms, aliases) has no pinned spelling; the elaboration half is [#173](https://github.com/lapis-lang/lapis-lang/issues/173)                                                                       | `surface-syntax.md` §5.1, §5.2                          |
| §12.20 | Lattice bounds, mutual recursion, multiple unfolds, parametric observers, `inverse:` maps, modules, variant invariants, naming — every new section is spec-unpinned                                                                                                    | `surface-syntax.md` §1.3, §4.1, §5.1, §5.3, §6          |
| §12.24 | Whether the primordials are language-ambient, namespace-carried, or explicit dependencies                                                                                                                                                                              | `surface-syntax.md` §1.3; the module section            |
| §12.26 | `aux`'s read spelling: `aux d` vs `aux #d`                                                                                                                                                                                                                             | #107                                                    |
| §12.33 | Operation aliasing has no surface spelling                                                                                                                                                                                                                             | `surface-syntax.md` §5.1; `Ω`'s declaration rules       |
| §12.90 | A variant's field names must be distinct, and `lc.md` states no such premise. The core's `Variant` is positional and keeps a repeat, while a constructed value's fields are a name-keyed map, so the second slot is dropped — the surface rule is the only guard today |                                                         |
