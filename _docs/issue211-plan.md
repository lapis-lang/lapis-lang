# PBI #211 — staged implementation plan

> **Status:** `stash@{0}` holds a single-pass attempt (909 pass / 62 fail, abandoned). It is
> superseded by this staged plan. Nothing in it is wrong in _design_ — it is wrong in _sequencing_:
> it changed parsing, resolution, elaboration and semantics in one unstaged diff, so a failure could
> not be attributed to a change.
>
> Design rulings are on the issue (comment "Design rulings (2026-12-26)"). Read those first; this
> file is only about how to land them.

## 1. The root cause this refactor removes

Every name in the surface travels as a **bare `string`**, and its meaning is encoded in the string:

```ts
{ kind: "ref", name: "in" }    // "in" = the machine's in: argument
{ kind: "ref", name: "old x" } // "old x" = a read, packed into one string
{ kind: "opRef", name: "in" }  // "in" = an author reference
ctx.inBinding                  // the core spelling of "in"
ctx.alias                      // a map transform's rename
```

That is why `@in` broke: `ref`'s emitter arm knows the `in → in_` rename, `opRef`'s arm does not, so
when `in` stopped being a keyword the rename was silently skipped. **The defect class is "a name's
origin is carried in its spelling instead of its type"**, and every instance hit today is a symptom:

- `@old` and `:old` parse to the same string, so the namespace was not representable.
- `old x` is one string, so no rule could ask "which field?" without splitting it.
- the emitter has two name paths, so a rename exists in one and not the other.

## 2. The refactor: one `Name` type, one spelling function

```ts
/** Who supplied a name. This IS the `@` / `:` distinction. */
export type NameSpace = "machine" | "author"

export interface Name {
    readonly text: string
    readonly space: NameSpace
}

export const authorName = (text: string): Name => ({ text, space: "author" })
export const machineName = (text: string): Name => ({ text, space: "machine" })
```

and **one** function that turns a surface name into a core spelling:

```ts
/** The only place a surface name becomes emitted text. */
function coreSpelling(name: Name, ctx: RenderCtx): string
```

`in` → `in_`, a map transform's parameter → its field, `Family`/`Self` → the carrier, everything
else → itself. Because there is one function, a caller **cannot** forget a rename: there is no
second path. That is the same reasoning as `bindings()` sharing one production, applied to names.

## 3. Where the implementation landed

Two commits, both green (973 pass / 0 fail / 2 ignored, check + lint + fmt clean):

| Commit    | Contents                                                                                                                                                                                                                                                                              |
| --------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `72fcb2e` | Stage 1 — `Name { text, space }` through the AST; `coreSpelling` is the only place a surface name becomes emitted text. A pure refactor: no string changed.                                                                                                                           |
| `104803e` | Stages 2, 3 and 6 — label-keyed arm heads, `@name` machine parameters extra to field arity, and the five names un-reserved. These cannot be separate green commits: label-keying forces `:p` → `:pred`, and the reservation assertion that dies is the same one un-reserving removes. |

**Stage 3's `label: name` / `label: _` syntax is not implemented.** `:name` (label = the name) and
bare `_` (positional discard) are; the labelled-rename form is still open, and the plan below is
where it goes.

All eight stages landed, across six commits. The one design correction the `spec-review` pass
forced: a shorthand `:name` **is** a claim that the named field exists, so `unknown-field` covers
every binding (a bare `_` exempt, since it names no field). Renaming is `label: name` and nothing
else.

## 3b. The stages as originally planned

Each stage is one commit with the suite green. A stage that cannot be green by construction says so.

### Stage 1 — `Name` type through the AST (mechanical, no behaviour change)

- `Ref`, `OpRef`, `Binding`, `FieldDecl`, `KeyArg`, `VariantRef` carry `Name` where they carry
  strings.
- `referenceProd` / `ident.map(opRef)` build `authorName`; `keyword("in")` etc. build `machineName`.
- `renderPrimary` / `renderCall` route **every** name through `coreSpelling`.
- Suite: **green with zero test edits** — the strings are unchanged, only the shape is typed.

### Stage 2 — Arm heads become label-keyed

- `bindings()` returns `Binding { name: Name, label?: string }`; `:name` sets `label = name.text`.
- `armBinderNames` matches `label ?? name.text` against the field's name.
- **Intentional semantic change**: `Cons :rest :value` now means what it reads. One test asserts the
  old positional rule (`elaborate: a reordered head binds by position`, line 466) and is
  **rewritten** in this commit to assert order-freedom with byte-identical emission.
- Suite: green after that one rewrite.

### Stage 3 — `label: name` and `label: _` in arm heads

- New `bindings()` alternatives. `:name` stays as the shorthand.
- `validateArmBindings` learns `unknown-field` (a label the variant does not declare).
- Suite: green; new tests for rename and discard.

### Stage 4 — `@name` in clause heads, `:name` still accepted

- `@` parses as `machineName`; `requireClauseHead` compares only machine names against
  `CLAUSE_SLOTS`.
- `:self` remains accepted for one commit as a deprecated alias, so the corpus migrates in a diff
  that touches only spelling.
- Suite: green (both spellings legal).

### Stage 5 — Reads become `@old f` / `@prev f` / `@aux d`

- `prefixedReadProd` requires the marker; the operand is a `Name` too.
- Unmarked `old f` becomes a send. Because `old` is still a keyword here the old reading is not
  reachable, so the forest stays 1 either way.
- Suite: green after fixture migration (spelling only).

### Stage 6 — Un-reserve the five names

- `SURFACE_KEYWORDS` / `HEAD_KEYWORDS` / `MACHINERY_BINDING_NAMES` lose
  `in`/`self`/`old`/`prev`/`aux`.
- `rejectReservedBinding` keeps `Family`/`Self` only.
- Now `Cons old: Any` and `fold old` parse. This closes the issue's headline defect, last, so every
  earlier stage was verifiable without it.
- Suite: green after migrating fixtures that relied on the words being unspellable — the negatives
  at lines 253/236 assert `parse-failure`/`reserved-binding-name` and become **positive** tests of
  the new rule.

### Stage 7 — `@in` / `@self` / `@old` as arm-head declarations, non-ambient

- `ARM_PARAMETERS`, `requireArmMachineParameters`, `context.declared`, and the "@old required where
  read" rule.
- Suite: green after fixture migration.

### Stage 8 — delete the deprecated spellings and rewrite the docs

- Drop `:slot` in clause heads and the last compatibility branch; rewrite the spec sections.

## 4. Why this order

- Stages 1–3 are **pure shape** changes: they make the namespace representable before anything
  depends on it.
- Stages 4–5 change **spelling** while both spellings work, so the corpus migrates in diffs that
  cannot change meaning.
- Stage 6 is the **semantic** unlock and goes last, because it is the one that invalidates existing
  negative tests.
- Every stage's failure is attributable to that stage.

## 5. Tests that must change meaning (not just spelling)

| Test                                                        | Old assertion                          | New assertion                                                          |
| ----------------------------------------------------------- | -------------------------------------- | ---------------------------------------------------------------------- |
| `elaborate: a reordered head binds by position` (:466)      | `:rest :value` binds field 0 to `rest` | the same head emits the declaration's order                            |
| `resolve: an arm head may not bind a machinery name` (:236) | `Fill :in` → `reserved-binding-name`   | `Fill @in` is a machine parameter; `Fill :in` binds a field named `in` |
| `resolve: \`in\` cannot name a variant field` (:253)        | `Bar in: Any` → `parse-failure`        | parses; `@in` still means the argument                                 |
| `resolve: \`Family\` and \`Self\` cannot name a binding`    | unchanged                              | unchanged (still reserved, as _types_)                                 |

Each is a genuine rule change and must be **replaced**, not deleted, so the new rule is pinned.
