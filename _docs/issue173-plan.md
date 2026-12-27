# PBI #173 — `old` / `prev` / `aux` have no core form: Implementation Plan

> **Status:** `<para>` **implemented** (uncommitted, on branch `mlhaufe/issue173`): **992 passed / 0
> failed / 2 ignored**, fmt + lint + check clean, corpus sweep with no regression (138 → 140 fences,
> the two additions being this work's own illustrative prose; parse 27 / resolve 7 / elaborate 7 /
> multi 0 unchanged). `<histo>` and `<aux:>` are **not implemented**: each is reported when its read
> is written, and is an ordinary fold when it is not (§8.3). §5's stages 0–2 and 3–5 landed; §3.4's
> `re-run` recommendation was **not** taken. See §8 for what the implementation changed versus this
> plan.
>
> **Superseded by the implementation:** the plan below assumed the projections would be **declared
> `Ω` operations**, because a nested fold could not type (§2.4). That was a core defect and it is
> fixed (§8.1), so the projections are **inline lambdas** — no `Ω` growth, no collision rule, and no
> `f$_raw`/`f$_res` names to invent.
>
> Gate at plan time: branch cut from `master` at `980b98c` — 979 passed / 0 failed / 2 ignored.
>
> **The PBI's premise holds, but its scope was wrong in three places and the syntax it quotes
> predates #194 and #211.** §2.3 lists the three corrections.

## 1. Summary

`old`/`prev`/`aux` parse, resolve and elaborate, and are then **emitted verbatim** as the two words
the author wrote — `old rest`, `prev pred`, `aux d`. The core has no such form, no product type, and
no `fst`/`snd`, so the emitted text fails as one whole-definition
`not-well-formed: definition does not type-check` that names neither the read nor the arm.

Reproduced on this branch (`data Stack / Empty / Push value: Any rest: Family`):

```
fold pop <para, out: Stack>
    Empty -> Empty
    Push :value :rest @old -> Push value: value rest: @old rest

resolveProgram   :: ok
elaborateProgram :: not-well-formed — "\e:Stack. fold [Stack] e { Empty() -> #Stack Empty(),
                    Push(value rest) -> #Stack Push(value, old rest) }"
```

The defect is **not** the emitter. `elaboration.md` §4.1 prescribes a σ that is a _pair_
`(Result, Raw)`, each arm returning a pair, and `@old f → snd(f)`. That is a change to the fold's
result shape, so the fix is an elaboration strategy plus a core encoding — which is what makes this
issue large.

## 2. Review of the PBI against the current tree

### 2.1 Verified — every reproduction in the body still fails, for the stated reason

| Source (current spelling)                      | Verdict                                                      |
| ---------------------------------------------- | ------------------------------------------------------------ |
| `@old rest` in an arm declaring `@old`         | `not-well-formed`; emitted text contains `old rest`          |
| `@prev rest` under `<histo>`                   | same                                                         |
| `@aux d` under `<aux: #d>`                     | same                                                         |
| `@old rest` with **no** `@old` in the arm head | `unknown-operation` at the read — #190's gate, correct       |
| `@old` with the fold declaring no `<para>`     | `unknown-operation` naming the scheme — #190's gate, correct |

`<para>` / `<histo>` still parse to `{key, kind: "flag"}` and **nothing reads the flag** at
elaboration (`declaredSchemes` exists only in `resolve.ts`). So `fold f` and `fold f <para>` differ
only in whether the source _resolves_, never in what elaborates — #173's scope item 2, unmet.

### 2.2 Verified — the three premises that make the fix harder than a spelling change

1. **The core has no product type, no pair term, no `fst`/`snd`.** `lc.md` §2.1/§2.2 list one type
   former (μ/ν over named variants/observers) and one term former per elimination. `(a, b)`,
   `⟨a, b⟩`, `Zero() , Zero()`, `#pair(a, b)` all give **0 core parses**. So a product must be
   _declared_, which is what §3 does.
2. **`Family` binds the folded result, not the subterm** (`lc.md` §5.2, bottom-up). `@old rest`
   cannot be `rest`; `rest` is already σ. This is why the pair encoding is needed and why the
   prototype's `this.rest` is not an analogue.
3. **`@old`, `@prev`, `@aux` are the ONLY spelling** — the reads are `@`-marked machine values since
   #211, a bare `old f` is a unary send (`surface-grammar.md` §2.9), and a clause body's `@old` is
   the _slot_.

### 2.3 Three corrections to the PBI's scope

- **The PBI's worked example is spelled with the pre-#211 syntax.** It writes
  `Push value rest -> value , old rest` (bare binders, bare `old`). The current spelling is
  `Push :value :rest @old -> … @old rest` — reads are `@`-marked and declared in the arm head,
  binders are `:`-marked. Any acceptance test written from the body will not parse.
- **Scope item 1 ("decide the core encoding for a product") is smaller than it looks and is not a
  calculus change.** Verified: a _declared_ one-variant data type `MkPara(res: R, raw: T)`
  type-checks, evaluates, and the projection `\q:P. fold [P] q { MkPara(r s) -> s }` types as
  `P → T`. Nothing in `lc.md` changes.
- **Scope item 5's "the spec record is unowned" half is stale.** `validateSpec` now resolves
  `<aux: #d>` against `table.operationsByCarrier` and rejects a foreign-carrier companion, a
  self-companion, and an undeclared name (#190 landed this). What remains unowned there is only
  `aux`'s operand _spelling_ (`@aux d` vs `@aux #d`) — #107's.

### 2.4 A NEW blocking finding the PBI does not mention

**A `fold` may not appear inside a fold handler or a cofold handler.** Measured:

| Term                                         | Verdict     |
| -------------------------------------------- | ----------- |
| `fold` at a λ's top level                    | types       |
| `fold` in a **fold handler**                 | **NO TYPE** |
| `fold` in a **cofold handler**               | **NO TYPE** |
| `fold` in an **unfold generator**            | types       |
| `fold` in an application argument            | types       |
| `fold` in a construction argument            | types       |
| `fold` in a `let`'s bound expression         | types       |
| `fold` in a λ body / a type abstraction body | types       |

So the obvious emission — project the pair with a _nested_ `fold` inside the outer arm — does not
type. The working emission projects through a **declared projection operation** instead
(`#paraRaw(rest)`), because an operation application IS admitted in a handler. Verified end to end
(§3.3). The cause is not yet diagnosed; it is recorded as a finding rather than fixed here (§5, item
0).

## 3. Design

### 3.1 The encoding: one declared pair type per `<para>`/`<aux>` fold

For a fold `f` declared on `T` with declared `out: R`:

```lapis
data f$para            (* not surface-spellable — minted at elaboration *)
```

concretely, in the core type registry, a data type whose single variant is `MkPara(res: R, raw: T)`.
Two declared operations project it:

| Operation | Signature | Definition                              |
| --------- | --------- | --------------------------------------- |
| `f$res`   | `P → R`   | `\q:P. fold [P] q { MkPara(r s) -> r }` |
| `f$raw`   | `P → T`   | `\q:P. fold [P] q { MkPara(r s) -> s }` |

and the fold's definition becomes the pair fold projected to `res`:

```
\e:T. #f$res((fold [T] e {
    Empty() -> #P MkPara(<body with each @old φ → #f$raw(φ)>, <raw node>),
    Push(value rest) -> #P MkPara(<body …>, <raw node>)
}))
```

where the **raw node** for arm `Cₖ(f₁ … fₙ)` is `#T Cₖ(raw f₁, …, raw fₙ)` — recursively the value
the subterm had before folding — and each `raw fᵢ` is `#f$raw(fᵢ)` for a `Family` field, or the
field itself for a non-recursive one.

The outer `#f$res(…)` is what makes the operation's _declared_ signature and its definition agree: σ
is the pair, and `out:` names the pair's first component.

### 3.2 Why the pair must be a declared type, not a calculus addition

- `lc.md` §2.1/§2.2 have no product; adding one is a calculus change with its own
  progress/preservation obligations, and the PBI's §1 correctly says so. A declared single-variant
  data type is the calculus's own sum, so **no rule changes**.
- The projection must be a _declared operation_, not an inline `fold`, because of §2.4.
- A **declared** carrier is also the only way the field types can be `R` and `T` rather than `Any`:
  the pair's `res` field must be typed at the fold's `out:`, and its `raw` field at the carrier, or
  the projections lose the type information the operation's signature needs. Probed: with
  `res: Any`, `#paraRes(q)` types as `Any`, and `declare` rejects the fold's definition
  (`returns Any, which is not <: Stack`) — a correct rejection, but it means the projection has to
  be typed at `R`, which is knowable only from a declared `out:` (or from a two-pass inference,
  which §5 stage 3 must decide).

### 3.3 Verified: the encoding installs, type-checks and computes

Probe on this branch, using the **real** `LCTypeCheck.opWellFormedness` gate and
`OpRegistry.declare` (not a permissive stub), with `Stack = Empty | Push value: Any rest: Family`:

```
declare paraRes: OK     declare paraRaw: OK     declare pop: OK     declare peek: OK

#pop Empty    types=1 Stack = Empty()
#pop one      types=1 Stack = Push(Zero(), Empty())
#pop two      types=1 Stack = Push(Zero(), Push(Succ(Zero()), Empty()))
#peek Empty   types=1 Any   = Empty()
#peek one     types=1 Any   = Push(Zero(), Empty())
```

`#pop` is `\e:Stack. #paraRaw((pairFold))` and `#peek` is `\e:Stack. #paraRes((pairFold))`; the body
`@old rest` alone produces `Empty()` on a one-element stack (the raw tail), so the two slots are
genuinely different values. A **zygo**-shaped pair (`Mk(sum: Nat, len: Nat)` with
`#sumPart`/`#lenPart` projections) also installs and computes
`Zero()/Succ(Zero())/Succ(Succ(Zero()))` for a `size` — it proves the pair shape carries two
components, not the `re-run` reading of `aux` (§3.4).

Two emission subtleties the probe pinned:

- The operation application's argument **must be parenthesized**: `#f$res(<fold>)` is 0 parses;
  `#f$res((<fold>))` is 1.
- The synthetic type's name must be a legal core `typeName` (`[A-Z][A-Za-z0-9_]*`). `$` is **not**
  legal — `MkPara$pop` silently produced 0 parses for every term mentioning it. Use `_`
  (`Para_pop_Stack`). The same holds for the synthetic _operation_ names: `pop$raw` is not an
  operation name (`isOperationName` = false); `pop_raw` / `paraRaw` are.

One more measured fact the emission depends on: with σ = the pair, a `Family` field holds **the
pair**, so `rest` can never be used where the carrier is wanted. `#T Cons(head, rest)` is 0 types,
and `(\q:T. q) rest` is 0 types too. Every use of a recursive field must go through a projection —
which is exactly what the raw-slot rule in §3.1 says, and it means the emission cannot "pass the
field through" even when the arm body does not mention `@old`.

### 3.4 `prev` (histo) and `aux` (zygo): same shape, different pair

- **`aux`/zygo** shares `<para>`'s shape: σ = `MkPara(primary, aux)` and `@aux d` is the second
  component. Only the second component's _per-arm value_ differs. Two candidate readings, and the
  second is the one to ship:

  | Reading | Second component                                                   | Cost           | Sound?                                                                                                         |
  | ------- | ------------------------------------------------------------------ | -------------- | -------------------------------------------------------------------------------------------------------------- |
  | fused   | the companion's arm bodies inlined into this fold's arms           | one traversal  | needs the companion's AST, which the emitter has (`table.operationsByCarrier`) but `#d` may live on a _parent_ |
  | re-run  | `#d(<raw node>)` — apply the declared companion to the raw subterm | two traversals | yes, and it needs nothing new                                                                                  |

  **NOT TAKEN — see §8.3.** Fused single-traversal zygomorphism is the same claim `semantics.md`
  §5.5 and `elaboration.md` §4.5 already record as _asserted, never implemented_ for `merge`/Horner
  (§12.42), which is why `re-run` was recommended: it is correct, needs no new machinery, and
  `@aux d` reads the second component. Implementing it was still the wrong call, because the
  reading's _subject_ is undefined — `@aux d` names a companion operation where every other read
  names a field, so with two recursive fields "the companion's result at `f`" has no meaning and
  `re-run` cannot be applied per arm. The measurement below is real, and what it proves is that the
  pair shape carries two components: a `Mk(sum: Nat, len: Nat)` pair with `#sumPart`/`#lenPart`
  projections computes `Zero()/Succ(Zero())/Succ(Succ(Zero()))` for a `size`. It does not prove the
  `re-run` reading, which is per-arm and therefore blocked on the operand question.
- **`prev`/histo** is NOT the same shape: σ must carry a _history_, and `elaboration.md` §4.2
  prescribes a declared codata type whose `prior` observer is the recursive position. Verified that
  a `unfold`-built codata value types and can be observed (`.result`, `.prior.result`), and that a
  `unfold` in a fold handler **does** type — so histo is buildable, but it needs its own synthetic
  codata type and its own projection operations. **Recommendation: ship `<para>` and `<aux:>` in
  this PBI and defer `<histo>` to a named follow-up**, because:
  - `elaboration.md` §4.2's stream has no base case spelled out (the `Nil` in its example is
    undefined), so `prev`'s semantics at a leaf are an open design question, not an encoding one;
  - the corpus has one `prev` worked example (`elaboration.md` §4.2's `fib`) and no executable one.

### 3.5 Where the flag is read

`declaredSchemes(spec)` already maps `para`→`old`, `histo`→`prev`, `aux`→`aux` in `resolve.ts`.
Elaboration needs the same mapping (a `FoldDecl`'s `spec.entries`), so the helper should move to a
shared module rather than be copied — `resolve.ts` and `elaborate.ts` must not disagree about which
scheme a fold declares. `elaborateFold` reads it once and branches:

| Schemes declared | What changes                                                            |
| ---------------- | ----------------------------------------------------------------------- |
| none             | today's path — byte-identical output                                    |
| `<para>`         | σ = the pair; `@old f` → `#f$raw(f)`; result projected through `#f$res` |
| `<aux: #d>`      | σ = the pair; `@aux d` → the aux component                              |
| `<histo>`        | **deferred** — reported as its own `not-well-formed` reason (§5 item 4) |

The **`out:` check and the σ-fixpoint must both see the pair.** `armBodyType`'s `substitution`
becomes the pair type, and `firstArmNotProducing` compares the _arm body_ against the pair's `res`
component rather than against σ. `inferResultType` (an omitted `out:`) reads the `res` component.
This is the one place the change is not local, and the reason §5 sequences the work.

## 4. Scope

### In

1. A synthetic pair type per `<para>`/`<aux>` fold, minted at elaboration, plus its two declared
   projection operations — installed in `Ω` **before** the fold's own operation, because `declare`'s
   acyclicity is declaration order.
2. The pair-shaped emission: σ = the pair, arms return pairs, `@old f` / `@aux d` read a component,
   the definition is the pair fold projected through `#f$res`.
3. `out:` checking and `out:` inference read the `res` component (so a declared `out:` is compared
   with the arm bodies, and an omitted one is inferred from them).
4. `<para>`/`<histo>` stop being a flag nothing reads: `<para>` and `<aux:>` change the emission;
   `<histo>` is rejected with a reason naming it (see 3.4).
5. `elaboration.md` §4.1–§4.3 and `overview.md` §8's `pop` agree with what the implementation does,
   in the current (`@`-marked, `:`-binder) spelling.

### Out

- **A core product type.** No `lc.md` change; the pair is a declared sum.
- **`<histo>` / `prev`.** Deferred with its own PBI (3.4); the flag is rejected, not ignored.
- **`aux`'s operand spelling** (`@aux d` vs `@aux #d`) — #107.
- **`old`/`prev`/`aux` operand _resolution_** — #190 closed by fix.
- **Contract-clause elaboration** — #187. `@old` in a clause is the head's _slot_ and already
  resolves; this PBI does not touch clause bodies.
- **The corpus's `,` operator.** `overview.md` §8's `pop` writes `value , @old rest`, and `,` is
  `cons` on `List` (`prelude.md` §3.5). But an operation's carrier is its **first** parameter
  (`lc.md` §2.5), so `,`'s receiver is the _list_ — `#,(list, elem)` types and `#,(elem, list)` does
  not (both verified). The corpus writes the element first, so `pop`'s body needs a `Cons`-building
  spelling or a decision about `,`'s receiver; **neither is #173's**. The acceptance example uses an
  explicit construction instead: `Push value: @old rest rest: rest`.

## 5. Implementation order

Each stage lands green. A stage that cannot be green alone says so.

0. **Diagnose and record §2.4** (`fold` in a handler does not type; `unfold` does). This is a
   pre-existing core limitation, not something #173 introduces, and it is what forces the
   declared-projection emission. If a small fix exists it belongs in its own PBI; do not fold it
   into this one. Verify the diagnosis by stubbing `fold` in a handler with a declared operation
   projection (works) vs a nested fold (fails).
1. **Shared scheme mapping.** Move `declaredSchemes`/`SCHEME_SPEC_KEYS` out of `resolve.ts` so
   `elaborate.ts` reads the same table. Pure refactor; suite unchanged.
2. **The synthetic pair + projections, for a fold that declares no scheme.** Mint the pair type and
   the two projection operations unconditionally, install them _before_ the fold, but emit the
   fold's definition exactly as today. Suite must be byte-identical; the only new artifacts are two
   unused `Ω` entries. **Gate:** a test asserting the extra entries exist and that the fold's own
   definition string is unchanged.
3. **`<para>`.** σ = the pair; arms return pairs; `@old f` → `#f$raw(f)`; the definition is
   `\e:T. #f$res((…))`. `out:` checking/inference read the `res` component. **The one open question
   this stage must settle:** the pair's `res` field needs a type before the fold's definition can be
   emitted, and an omitted `out:` is supposed to be _inferred from_ that definition — a cycle. Two
   candidate resolutions, to be decided by probe rather than assertion: (a) build the pair with
   `res: Any` for the typing pass, infer `out:` from the arm bodies as today, then re-mint the pair
   at the inferred type and re-emit; or (b) require `<para>` to declare `out:`, which is a spec
   statement and needs writing down either way. Probe first.
4. **`<aux: #d>`.** The second component is `#d` applied to the raw subterm. `<histo>` reports a
   `not-well-formed` naming it as deferred.
5. **Docs + corpus**, in the current spelling: `elaboration.md` §4.1–§4.3 (remove the three "Not
   implemented (§12.87)" blockquotes, replace the pair prose with the declared-pair rule and its
   `#f$res`/`#f$raw` names), `overview.md` §8's `pop` (drop its blockquote, fix the `,`),
   `surface-grammar.md` §2.9's scheme paragraph, `design-decisions.md`, ledger §12.87.

## 6. Acceptance

- [x] `fold tail <para, out: Stack> / Empty -> Empty / Push :value :rest @old -> @old rest`
      elaborates to a term **`LCTypeCheck` accepts** and **`LCEval` evaluates**, and the value's
      second field is the _raw_ tail — asserted on the value, not on a non-empty forest.
- [x] `fold f <para>` (reading `@old`) and `fold f` differ observably in the emitted term: the
      former's σ is the pair and its definition projects it; the latter is unchanged.
- [x] An arm whose body **types** but does not produce the declared `out:` is rejected at that arm,
      with the arm and type named. An arm body that does not type at all is still one
      whole-definition `not-well-formed`, which is `T-Fold`'s premise reported at the only place the
      core's checker can report it — and is identical for a plain fold.
- [~] `<aux: #d>` is **not** implemented: `@aux d` names a companion operation where every other
  read names a field, so "the companion's result at `f`" is undefined for an arm with several
  recursive fields. `<histo>` is likewise unimplemented. Both are **reported** when their read is
  written, and are ordinary folds when it is not (§4.1).
- [x] `elaboration.md` §4.1–§4.3 and `overview.md` §8 teach the emitted form, in the `@`/`:`
      spelling the grammar accepts.
- [x] Every new test is verified load-bearing by reverting the one mechanism it exercises.

## 7. Risks

- **The minted pair's name lands in the author's namespace.** The name is derived
  (`Para_<fold>_<carrier>`), so a program declaring it collides — and registration is final, so the
  collision must be **reported** rather than allowed to throw. Implemented: the name is checked
  against the published types before the pair is built, and a collision names both the fold and the
  declaration. No `Ω` entry is involved, so the operation-namespace risk this section originally
  described does not arise.
- **The σ-fixpoint and the pair.** `parseToFixpoint` joins arm types; the arms now return the pair,
  so the join is over pair types. Two arms that disagree about `res` no longer make σ `Any` — they
  make the _pair_ `Any`-free but the `#f$res` projection fail. Confirm the declared-`out:` check is
  what catches it, not a laundered `Any`.
- **`res` is not `Any`-hospitable the way `raw` is.** A fold over a carrier whose field is `Any`
  (`Stack`'s `value`) can put a `Nat` into that field — but the _pair's_ two slots must be typed
  exactly, because the projection's signature is the operation's signature. A `res: Any` pair types
  the projection as `Any` and `declare` then correctly rejects it. Do not "simplify" the pair to
  `Any` slots.
- **`elaborateProgram` already reports `unevaluated-contract`**; a `<para>` fold with a `demands:`
  will now report both. That is correct, but a fixture asserting one reason will break.

## 8. What the implementation changed versus this plan

### 8.1 The nested-fold defect was real, and fixing it determined the encoding

§2.4 recorded that a `fold` could not appear inside a fold handler. The cause was a **span bug**,
not a rule: the σ fixpoint re-parses each handler body from `_input` at the captured span, and
`_forward` slices `_input` with it — but a span captured during a _re-parse_ is relative to the
re-parsed **substring**. An inner fold therefore spliced the outer source at its own relative
offsets: `\e:W. fold [W] e { MkW(v) -> fold [Bool] True() { … } }` handed `_forward` the six
characters `ld [Bo`. The re-parse produced nothing, the fixpoint flagged `reparseFailed`, and the
whole fold was rejected — so a nested fold was unspellable in **any** handler.

`LCTypeCheck` now threads `_inputOffset` (which `LCEval` already had), stores every captured span
absolute, and sets the offset for the duration of a re-parse. Recorded as **§12.116**.

**Two design consequences:**

1. **The projections are inline lambdas, not `Ω` entries.** A nested fold of the pair type now
   types, so the projection needs no declared operation: `Ω` grows by nothing and §7's collision
   risk (`f_raw` vs a user operation) does not arise.
2. **The projection needs no special call syntax.** `(lambda)((fold))` is ordinary application
   grouping.

### 8.2 A `<para>` fold that reads `@old` must declare `out:`

§5 stage 3 listed this as the open question (option (a) build with `res: Any` and re-mint, or (b)
require the declaration). Option (a) does not work: a `res: Any` pair types the projection as `Any`,
and `declare` correctly rejects the definition (`returns Any, which is not <: Stack`). So (b)
shipped: the pair's `res` slot is typed at the declared `out:`, and an omitted `out:` is inferred
from the very term the pair wraps, so requiring the declaration is what breaks the cycle. The corpus
already declares it everywhere.

A `<para>` fold that **never** writes `@old` emits the ordinary fold unchanged — the key buys an
option, and using it would change σ for nothing. That is a test.

### 8.3 `<histo>` and `<aux:>` are reported at the read, not at the key

§3.4 recommended the `re-run` reading for `aux` (apply the declared companion to the raw subterm).
That is not implementable: `@aux d` names a **companion operation** where every other read names a
**field**, so `re-run` has to be applied per arm and "the companion's result at `f`" has no meaning
once an arm has more than one recursive field. The subject of the reading is undefined, which is a
design question the plan's own rule says not to answer by inventing one.

`<histo>` is refused on the same grounds: `elaboration.md` §4.2 does not state a history stream's
base case, so there is no encoding to emit.

**Both are keyed on the read, not on the key.** A `<histo>` fold whose arms never write `@prev`, and
an `<aux: #d>` fold whose arms never write `@aux d`, emit the ordinary fold — the same rule `<para>`
follows for `@old` (§8.5). Gating a sibling key on its _declaration_ while gating `<para>` on its
_read_ made the three keys mean different kinds of thing, and made the refusal's stated remedy
("drop the key") satisfiable by a program that then elaborated. Resolution still rejects an
undeclared companion (#190), so the two halves agree about which folds are legal; elaboration
reports the ones that resolve but whose read cannot be encoded.

### 8.5 Two narrower defects the review found in the first cut

**`@old` on a non-recursive field.** A fold substitutes σ for the recursive positions only (`lc.md`
§5.2), so a `Family` binder holds the pair and every other binder holds its field's value — which is
what `@old f` already names. The first cut projected the pair's `raw` component out of every binder,
so `@old val` over `MkBox val: Nat …` emitted a pair projection applied to a `Nat` and `T-Fold`
rejected it. The render context now carries which binders hold a pair.

**The minted pair's name could crash elaboration.** The name is derived (`Para_<fold>_<carrier>`)
and registration is final, so a program declaring that name made `TypeRegistryError` throw out of a
pass whose contract is to report. The name is now checked against the published types before the
pair is built, and a collision names both the fold and the declaration.

**A wrong arm was not named when the fold read `@old`.** `firstArmNotProducing` types each arm over
σ, and a paramorphism's σ is the pair — so annotating a recursive binder with the result made
`@old rest` a projection of a non-pair, the arm could not be typed, the check declined, and the
disagreement surfaced as one whole-definition `not-well-formed`. `armBodyType` now annotates a
recursive binder with the pair under a paramorphism. The residual — an arm body that does not type
_at all_ — is still one whole-definition report, identically for a plain fold, because the core's
checker has no diagnostic channel for it.

### 8.4 Verified end to end

`fold tail <para, out: Stack>` over a `Stack` whose `Push` carries a `Nat`:

| Call                                       | Value                       |
| ------------------------------------------ | --------------------------- |
| `tail(Empty())`                            | `Empty()`                   |
| `tail(Push(1, Empty()))`                   | `Empty()`                   |
| `tail(Push(1, Push(2, Empty())))`          | `Push(2, Empty())`          |
| `tail(Push(1, Push(2, Push(3, Empty()))))` | `Push(2, Push(3, Empty()))` |

`@old rest` returns the **raw tail**, not the fold of it — the assertion that distinguishes a
working paramorphism from a definition that merely installed. Reverting the `@old` rewrite fails
both paramorphism tests.
