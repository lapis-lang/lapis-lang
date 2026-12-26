# PBI #201 — `Self` in a variant field: Implementation Plan

> **Status:** Planned. Plans [issue #201](https://github.com/lapis-lang/lapis-lang/issues/201), and
> absorbs [#200](https://github.com/lapis-lang/lapis-lang/issues/200), which is the same defect read
> from the other side. Gate at plan time: branch `mlhaufe/issue201`, even with `master` at `51868fd`
> — `deno check src/index.ts` green, **955 passed / 0 failed / 2 ignored**, lint/fmt clean.
>
> No dependency is open: `#86` (comb inheritance) and `#162` (nominal subtyping) are **CLOSED**, and
> `DataType.parent` exists. `#101` (`Family`/`Self` reserved as _declaration_ names) closed earlier
> and is the sibling rule — this is the remaining position it does not cover.

## 1. Summary

**One rule, one diagnostic, two spellings it rejects.** A variant field's type resolves in a third
sense neither existing check covers:

| Field type                                   | Meaning today                            | Verdict                                     |
| -------------------------------------------- | ---------------------------------------- | ------------------------------------------- |
| `rest: Family`                               | the μ-bound position, `α` of the carrier | correct — open recursion                    |
| `rest: List` (the declaring type's own name) | the carrier itself                       | **silent** closed recursion (§12.110, #200) |
| `rest: Self`                                 | the carrier itself                       | **silent** closed recursion (§12.109, #201) |

Both rejecting spellings resolve `ok` and elaborate `ok`. The declaration is _strictly weaker_ than
it looks: no fold over the type can recurse, because a closed field holds a sub-_value_ rather than
the fold's induction. The loss surfaces only later, in an operation over the type, as a
whole-definition `not-well-formed`/`self-reference` that names neither the field nor the
declaration.

The fix is a premise at one site: **`Self` is the carrier in a signature and the conforming type in
a `protocol` member; no scope makes it the recursive field, so a field may not spell it. A field's
own carrier is the by-name closed spelling, which likewise cannot express recursion — so it may not
spell that either.** Both errors name `Family` as the remedy.

## 2. Review of the PBI against the current tree

### 2.1 Verified claims

| PBI claim                                                         | Current tree (verified on `master` @ `51868fd`)                                                                                                                                    |
| ----------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `Self` in a field parses, resolves, elaborates, means the carrier | `data List / Nil / Cons head: Any tail: Self` → resolve `ok`, elaborate `ok`; an arm reading `tail` as σ is `not-well-formed`                                                      |
| The same for the declaration's own name                           | `tail: List` — identical verdict                                                                                                                                                   |
| `Family` is the working spelling                                  | same fold with `tail: Family` installs and computes                                                                                                                                |
| `Self` in a _signature_ is correct and must stay                  | `elaborate.ts:356` maps `Self` → `handleFor(owner)`; `prelude.md:178-186` makes it the spelling every prelude signature uses                                                       |
| The docs already state the rule                                   | `surface-grammar.md:453` — "a field parses but is rejected"; `prelude.md:198` — "No scope makes it the recursive field"; `elaboration.md:142` — "never the recursive field (§3.3)" |
| The two spellings are indistinguishable _in meaning_              | `elaborateType` (`elaborate.ts:344-366`) sends `Family` → `Family` and `Self`/by-name → `handleFor(owner)`, which are the same `DataType` for `Self` and for the name              |

### 2.2 Where the premises drifted

**The by-name half is not a pure defect.** `elaborateType` gives `Self` and the declaration's own
name the _same_ handle, so they are one behaviour — which is why the two issues are one fix. But
rejecting by-name _outright_ would be wrong: it is the only spelling **mutual** recursion has.

```lapis
data A
    AX b: B      /* no `Family` spelling exists: `Family` is A's own μ-bound */
data B
    BX a: A
```

Verified: mutual recursion elaborates `ok` today and must keep doing so. So the rule is narrower
than "a declared name is not a field type" — it is **"a field may not name the type it is declared
in"**.

**The blast radius is one line.** Scanning every `data` block in `test/`, `examples/` and `src/` for
a variant field typed `Self` or its enclosing declaration's name returns exactly one site, and it is
a `map` _target_, not a recursive declaration:

```
test/surface_elaborate.test.ts:1105   data StrList :: Cons head: Nat rest: StrList
```

`StrList` is never folded and is only constructed, so the closed spelling is not observably weaker
here — but under the new rule it is rejected, and the remedy was verified to produce a
**byte-identical emitted operation**:

```
\e:IntList. fold [IntList] e { Nil() -> #StrList Nil(),
                               Cons(head rest) -> #StrList Cons(#Nat Succ(head), rest) }
```

Every other field-typed-by-name hit from a naive scan (37 lines) is a `fold`'s `out:`/`in:`, which
is `Self`'s correct position and is untouched.

### 2.3 The rule that is _not_ being implemented

`overview.md` §12.110 offers an alternative acceptance — "or the resolution section states that the
closed spelling is intentional and non-recursive". **Rejected**, because #200's own framing is that
nobody can use the closed spelling productively: a fold over such a type cannot recurse, so the
declaration is a trap rather than a choice. The remaining by-name use — mutual recursion, `data A`
with a `B` field — names a _different_ type and stays legal.

## 3. The change

### 3.1 One predicate, two contexts

New reason `invalid-field-type`, added to the `ResolutionError["reason"]` union (`resolve.ts:57-87`)
next to `invalid-parent`/`invalid-narrowing`, which are the same shape — a decision recorded in
prose and never enforced where an author can reach it.

The check belongs in `validateBodyItem`'s `variantDecl` arm (`resolve.ts:730-738`), which already
receives the enclosing `decl: DataDecl` and builds a context string per field:

```ts
case "variantDecl":
    for (const field of item.fields) {
        const context = `field "${field.name}" of "${item.name}"`
        requireNotClosedRecursive(field.type, decl.name, context, errors)
        validateType(field.type, context, table, errors)
    }
    return
```

`requireNotClosedRecursive` reports when `field.type.name` is `Self` **or** `decl.name`. It runs
_before_ `validateType` so the message is the specific one rather than `unknown-type` — although in
practice both names are always resolvable (`Self` is a builtin; `decl.name` is in the table), so the
two never both fire.

### 3.2 The diagnostic

The message must name the field, the declaration, and the remedy — the repo's convention
(`requireClauseHead`, `validateParent`) is one message that tells the author what to write instead.

- **`Self`:**
  `` `Self` is the carrier of the enclosing scope — the declaring type in a `data`/`behavior`, the conforming type in a `protocol` member — and never the recursive field; write `Family` for a recursive position, or name the field's own type for a closed one ``
- **Own name:**
  `` `"List"` is the type being declared, so a field typed `List` closes the recursion and no fold over the type can recurse; write `Family` for the recursive position ``

Both are **one reason** (`invalid-field-type`) so a test can assert a stable verdict while the
wording stays unpinned, matching this pass's stated policy (`resolve.ts:47-53`).

### 3.3 Non-goals

- **By-name from a _different_ declaration** (`data A` with a `b: B` field, `B` declared below).
  Legal and load-bearing — this is mutual recursion. Not touched.
- **`Family` in a signature** (`out: Family`) — already rejected at elaboration
  (`elaborate.ts:1080`), §12.91 closed.
- **A `Family` in a `protocol` member** — stated at `surface-grammar.md:460-462` and unenforced, but
  `protocol` has no production at all (#204). Out of scope and cannot be reached.
- **#200's second half** — inferring/warning instead of rejecting. Closed by this plan's decision
  (§2.3).
- **Any change to `elaborate.ts`.** The `Self` → `handleFor(owner)` mapping stays; it is the
  signature behaviour and the field case can no longer reach it.

## 4. Documentation obligations

A language change is not done until the description matches. Each item below is _required by_ this
change, not merely adjacent to it.

| Where                                  | What must change                                                                                                                                                                                                                                                                    |
| -------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `_docs/theory/surface-grammar.md:453`  | The status table's `Self` row says "a field parses but is **rejected**" — true after this, but the note beneath it (line 456-459) says "elaborate rejects nothing, so `tail: Self` silently means the carrier" and must be rewritten to state the rule and drop the `#201` citation |
| `_docs/theory/surface-grammar.md` §2.5 | State the field-position premise for both spellings: `Family` is the recursive position, a field may not name its own carrier, and a field naming a _different_ type is mutual recursion                                                                                            |
| `_docs/theory/prelude.md:198-201`      | Already correct ("No scope makes it the recursive field"); add the by-name half so §12.110's subject is answered where the rule lives                                                                                                                                               |
| `_docs/theory/elaboration.md:142`      | `Self`'s row says "never the recursive field (§3.3)"; add that resolution now enforces it at the field                                                                                                                                                                              |
| `_docs/overview.md` §12.109            | Record **Closed by fix**, naming the reason and where the premise sits                                                                                                                                                                                                              |
| `_docs/overview.md` §12.110            | Same — this row currently cites #200 as _open_, and #200's ledger line must say it was closed by #201's fix                                                                                                                                                                         |
| `_docs/overview.md` §12.2 index        | Both rows' status change; no new row is added, because the finding is already recorded twice                                                                                                                                                                                        |
| `_docs/design-decisions.md`            | A short entry: _why_ the closed spelling is rejected rather than warned about, and why mutual recursion's by-name survives — the decision this plan makes in §2.3 is not otherwise on the record                                                                                    |

## 5. Tests

All in `test/surface_elaborate.test.ts`, in the existing resolution-failure group (`reasonsOf`,
line 879) and the recursive-declaration group (~line 2378) — no new file.

| Test                                                              | Asserts                                                                                                                                                                                                             |
| ----------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `resolve: a field cannot spell Self`                              | `data List / Nil / Cons head: Any tail: Self` → `["invalid-field-type"]`; and the message names `Family`                                                                                                            |
| `resolve: a field cannot name its own declaration`                | same with `tail: List` → `["invalid-field-type"]`                                                                                                                                                                   |
| `resolve: a field naming another declaration is mutual recursion` | `data A / AX b: B` + `data B / BX a: A` → `[]` (the control; this is why the rule is not "no declared names")                                                                                                       |
| `resolve: \`Family\` remains the recursive field spelling`        | `tail: Family` → `[]` (the control on the other side)                                                                                                                                                               |
| `resolve: \`Self\` in a signature still resolves`                 | `fold f <in: Self, out: Self>` → `[]` (guards against over-reach into `elaborateType`'s position)                                                                                                                   |
| `elaborate: the closed spelling's fold cannot recurse`            | pins #200's claim at the _type_ level, so if the rejection ever regresses the weaker behaviour is also pinned — asserts the arm reading `tail` as σ is `not-well-formed` with `tail: List`, matching §12.110's text |

The existing `StrList` fixture at line 1105 becomes `rest: Family`, with a comment stating why the
closed spelling is not available. **The emitted operation must not change** — that is the assertion
that proves the fixture edit is semantics-preserving rather than a papering-over.

## 6. Acceptance

- [x] `tail: Self` and `tail: List` (own declaration) are both rejected at resolution with
      `invalid-field-type`, naming `Family` as the remedy
- [x] A field naming a _different_ declaration still resolves — mutual recursion is unbroken
- [x] `Self` in `in:`/`out:` and in a `protocol` member is untouched
- [x] The pre-existing `StrList` fixture moves to `Family` and its emitted operation is
      byte-identical
- [x] §12.109 and §12.110 both read **Closed by fix**; `design-decisions.md` records why rejection
      beat a warning and why by-name mutual recursion survives
- [x] `surface-grammar.md`'s "records intent, not current behaviour" note is gone because the
      behaviour now matches the intent
- [x] `deno task test` green, `deno task check`/`lint`/`fmt` clean — 962 passed / 0 failed / 2
      ignored

### Outcome: the blast radius was three sites, not one

§2.2's scan missed two because it only looked for `Self` and the enclosing name as a _variant field_
in hand-formatted fixtures. The suite found them:

| Site                                | What it was                                                                                                                 | What it became                                                                                         |
| ----------------------------------- | --------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------ |
| `StrList`'s `rest: StrList`         | the case §2.2 predicted                                                                                                     | `rest: Family`; emission byte-identical                                                                |
| the map-key test's `Succ pred: Nat` | a closed self-reference in a fixture, unnoticed                                                                             | `pred: Family`, plus a new assertion that the field verdict and the key verdict both fire              |
| the narrowing test's `Box v: …`     | **the by-name spelling was being used to express narrowing**, so the fixture was asserting a behaviour the new rule forbids | restated over an unrelated `Leaf`, which keeps the covariance assertion and drops the closed recursion |

The third is the one that mattered: rejecting by-name removed a spelling the corpus was using as
shorthand for "the child's type". That fixture was testing `invalid-narrowing`, not recursion, so
`Leaf` restores its subject exactly — but it is worth noting that the by-name spelling had already
leaked into tests as an idiom, which is the kind of thing §2.2's textual scan cannot see.

### Review corrections

The `spec-review` pass found four things this plan got wrong, all now fixed:

- **The rule was stated universally and is not.** `Self` in a **`behavior` observer** _is_ the
  recursive position — `surface-syntax.md` §7 calls it the "corecursive self-reference", and four
  documents write `next: Self`. Scoping the check to `data` is correct (§3.1 already ran only in the
  `data` variant arm); the _prose_ had overclaimed. §2.5, §2.9, `prelude.md`, `elaboration.md` and
  the diagnostic message now all name the codata carve-out.
- **The identity claim was backwards.** §3's "the same carrier" holds for the two _rejected_
  spellings (`Self` and the carrier's name both resolve to the carrier handle), not for `Family`,
  which stays the symbolic μ-bound. Corrected in §2.5.
- **The fold test asserted nothing.** The shipped version compared two carrier names and re-pinned
  #102's `isSubtype(Family, …)` arm — which is OPEN — so it passed regardless of the field rule. It
  now types a real core fold term and asserts the discriminating outcome: `Family` ⇒
  `(List → Bool)`, a closed field ⇒ `(List → Any)`. Mutation-verified (flipping the expectation
  fails).
- **§12.110 contradicted itself.** The row still called the spelling "a legitimate but strictly
  weaker declaration" immediately before closing it as a defect. That framing is now named as the
  wrong call, citing the decision.

Also moved `invalid-field-type` out of §2.8's constructor-resolution table into §4.2's
declaration-site table, beside `duplicate-field`.

### Refactoring pass

- **The predicate's two branches shared a tail.** Both messages ended
  `…so it closes the recursion
  and no fold over "T" can recurse; write \`Family\`…`, with only the offending-type phrase
  differing. Collapsed to one`errors.push`that chooses that phrase. The collapse initially dropped
  the guard, which made *every* field report — caught by the suite, restored, and re-verified (one
  error for`tail:
  Self`, not two).
- **`reasonsOf` and the new `diagnosisOf` duplicated the parse-resolve-verdict path.** `reasonsOf`
  is now `diagnosisOf(source).reasons`; the verdict-only and wording-sensitive cases share one
  implementation.
- **Three copies of the same `List` fixture** in the new tests became one parameterised
  `listWith(fieldType)`, which is what makes the four spellings visibly one variable.
- **A hand-built `Bool`** in the elaborate test now comes from `createBoolType()` in
  `test/fixtures.ts`, which every other test file already uses.
