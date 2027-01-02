# Lapis Language Design Decisions

> **Source:** Copilot repo memory (`/memories/repo/lapis-design-decisions.md`). Copied here on
> 2026-07-25 because repo memories don't survive devcontainer rebuilds. This file is the
> authoritative copy; the memory file is a convenience cache. Update both when decisions change, or
> just this file and re-import.

Pinned in `_docs/theory/language-design.md`, `_docs/theory/lc.md`, and `_docs/theory/why-lapis.md`.

## Original motivation (rediscovered, see why-lapis.md)

- The Bird-Meertens Formalism (Squiggol) should be a programming language, not a theory.
- The unique property: enforced structural recursion (fold/unfold only) COMBINED with first-class,
  verifiable, AND exploitable algebraic laws.
- Enforcement without exploitation = Charity (a cage). Exploitation without enforcement =
  Haskell+rewrite rules (a library, unreliable). Lapis = both together.
- The three ESSENTIALS (irreducible): (1) fold/unfold as only recursion, (2) first-class exploitable
  law declarations (properties), (3) μ/ν bialgebraic duality.
- NOT essential (could be library/sugar): surface syntax, relation/query/io sugar, contracts, module
  system, subtyping. These make the cage habitable but aren't why the language exists.
- Enforcement is a language-level decision — cannot be a library. This is the answer to "why a
  language, not a library."
- Asymptotic argument: algebraic correctness goes from O(program size) global composition analysis
  to O(1) local law declarations. Enforcement reduces compiler's reasoning from "analyze arbitrary
  recursion" to "trust the structure" — same complexity reduction types provide.

## Core calculus

- **F<: + μ/ν + guarded fold/unfold + qualified types.** NOT Fω — no higher-kinded polymorphism.
- **No generics, no type parameters — permanently.** Subtyping is the _sole_ abstraction mechanism,
  not a substitute waiting to be swapped back (Meyer OOSC, Bracha). Comb inheritance + field
  narrowing is the mechanism, and the surface has **no type-variable production and no parameter
  list on any declaration** (`src/surface/grammar.ts`). There is no `data List<a>`, no `t[τ]` in
  type position, and no `typeParam:` spec key. This is a closed decision: the calculus stays F<:,
  and no future proposal reopens it. Where a generic type would appear, one of three existing forms
  does the work instead — a **subtype** with narrowed fields, the declaring type itself (`Self`), or
  the lattice top **`Any`**.
- Cost: loss of parametricity. Recovered _by declaration_ via `properties` annotations (associative,
  idempotent, etc.). `properties` is the price paid for subtyping-over-generics.
- No general fixpoint. Recursion only via fold (terminating, data finite) and unfold (productive,
  guarded). Sized-types story specialized to bialgebraic setting.
- **Neither TAPL's `iso-recursive` nor its `equi-recursive` labels this calculus, and using either
  unqualified is a mistake.** The two labels name _whole_ disciplines; this language takes one part
  of each, so three separate facts have to be stated instead of one name:

  1. **The recursive position unfolds silently.** `FamilyType.resolveFamily(carrier)` returns the
     carrier (`types.ts`: "THE μ-bound occurrence: resolved against the analyzing carrier"), so a
     `Family` position _is_ its carrier at the point of comparison. That is the equi-recursive
     _treatment of one position_.
  2. **Type identity is nominal and family-scoped.** §4.2's `T ~ T'` admits only the same
     declaration or a declared `<` descendant, so two structurally identical unrelated carriers are
     **unrelated** (verified: `Alpha <: Beta` and `Beta <: Alpha` are both false). TAPL's
     equi-recursive relation would relate them by regular-tree comparison; ours does not.
  3. **The recursion operations are computational.** The catamorphism and the anamorphism carry
     `properties`, contracts and scheme modifiers. TAPL's `fold`/`unfold` are type _coercions_
     (`[α↦T]T → T` and back) carrying none of that, so neither half of the language is that pair.

- **Why the combination is decidable where TAPL says equi-recursive subtyping is not.** TAPL §21.1's
  objection is that a checker cannot work with infinite structures. Here the recursive position is a
  **syntactic marker** — `Family`, never a type variable to infer — so a comparison always has a
  carrier in hand; and because `~` is the declared chain there is no cross-declaration tree
  comparison to run. Nothing is inferred and nothing is guessed, which is the whole of why the
  undecidability does not arise.
- **No coercion pair is added.** A `[α↦T]T → T` primitive would carry no `properties`, no contracts,
  no scheme modifier, so it would add a term form the declaration surface cannot use — and item 1
  above makes it unnecessary, since the one position it would serve already unwraps. Its `fix`
  derivation (TAPL §20's exercise solution) does not transfer either: it needs `μA. A→T`, whose
  field type is a _function of_ the recursive position, and `Family` always means the carrier
  (`#D Mk(g)` accepts `g : D`, rejects `g : D→D`). **The cost that remains:** the type system cannot
  express "one layer of a `Stack`".

- **Data folds are bottom-up; codata unfolds are top-down.** A variant arm runs _after_ its
  recursive children have been folded, so a `Family` binding holds the **already-computed result**
  of the subterm, never the subterm itself — `Succ pred: Family` is bound to a value of the fold's
  result type σ (`lc.md` §5.2, `tᵢ : Fᵢ(σ)[α := σ] → σ`). `unfold` is the dual: a generator runs at
  the observation that demands it, so a recursive observer position is the seed's own type. The
  consequence that matters for source shape is that **recursion needs no self-reference**: the
  fold's induction _is_ the recursion, so `add` on `Nat` is `Succ pred -> Succ pred: pred` and a
  `size` on `List` is `Cons head rest -> Succ pred: rest`. The prototype's std reads the same way
  (`List.length` is `Cons({ tail }) { return 1 + tail; }`), and it is what makes `Ω`'s acyclicity
  rule (`lc.md` §2.5) sound rather than restrictive: a fold body never names its own operation.
  Reading one orientation into the other is the defect this records — a top-down reading of data
  makes recursive fields subterms (so `Succ(pred)` would rebuild a list), and a bottom-up reading of
  codata makes a generator's `self` an already-observed value rather than the seed.
- **The two `unfold`s are different constructs, and their evaluation orders differ.** A `data`
  body's `unfold` _builds_ a value from a seed and is **eager**: its arms are keyed by variant, each
  is a `guard | payload`, and the first guard that holds produces that variant together with the
  next seed, so the `Family` field is recursively unfolded before the value exists. A `behavior`'s
  `unfold` _observes_ on demand and is **lazy**: its arms are keyed by observation, and a generator
  returns one observation's value together with the next seed. `lc.md` §5.4's `T-Unfold` and §6.1's
  Progress argument are stated for the second only — "it does not step until observed" — which means
  the first has **no formation rule and no termination premise** in the calculus, which is
  `overview.md` §12.132. The two also carry different recursion spellings in their spec record: a
  data unfold's `out:` is `Family`, a behavior unfold's is `Self`. The prototype implements both
  (`installUnfoldImpl` in `src/Data.mts`, `unfold({ in, out: self })` in `src/Behavior.mts`), which
  is why neither is an open question about _whether_ the form belongs — only about what the calculus
  states for it.
- **An implementation's capture scan binds a `Family` field to `⊥`, never to the carrier.** Before
  `σ` is known the body's type is not available to decide anything, so whatever an arm's scan binds
  a recursive field to is a placeholder for `σₙ` and not a premise. `⊥` is the only admissible
  placeholder: `S-Bot` puts it below every type, so every premise the converged `σₙ` could satisfy
  is satisfiable during the scan, while the carrier (an upper bound on the field, which rejects
  `Succ(rest)` before the fixpoint runs) and `Any` (the wrong direction, since a `Nat` premise
  cannot accept it) both decide the fold early. Acceptance and rejection stay the fixpoint's — a
  body that cannot type under the converged `σ` is still rejected (`lc.md` §5.2).
- **A `<para>` fold encodes its pair as a declared type, and a scheme read is an inline
  projection.** A paramorphism's handler needs the raw subterm beside the folded one, and `lc.md`
  §5.2 makes a `Family` binding the folded result — so σ becomes a pair `(Result, Raw)`
  (`elaboration.md` §4.1). The core has no product type (`lc.md` §2.1), so the pair is a
  **declared** single-variant data type minted at elaboration, one per fold, never a calculus
  addition. Two consequences that are decisions rather than mechanics:
  - **The projections are inline lambdas, not `Ω` entries.** A paramorphism is an encoding, so it
    must add nothing to the operation namespace — `Ω` is keyed by `(carrier, name)` and an author
    cannot see or avoid a synthetic entry. A lambda applied to the σ value needs nothing the core
    lacks.
  - **A `<para>` fold that reads `@old` must declare `out:`.** The pair's `res` slot is typed at the
    fold's result, and an omitted `out:` is inferred from the very term the pair wraps, so the slot
    would have to be typed before the inference that types it. Requiring the declaration breaks the
    cycle where an author can resolve it.
  - **A scheme key is inert until its read is written, and the read is what must be encodable.**
    `<para>` without `@old`, `<histo>` without `@prev`, and `<aux: #d>` without `@aux d` each emit
    the ordinary fold: the key buys an option, and acting on an unused one would change σ for
    nothing. This is one rule, not three — refusing a `<histo>` key whose read is absent while
    ignoring a `<para>` key whose read is absent would make the two keys mean different kinds of
    thing.
  - **`@old` on a non-recursive field is that field's value.** A fold substitutes σ for the
    recursive positions only, so a `Family` binder holds the pair and every other binder already
    holds what the read names. Projecting the pair's `raw` component out of a non-pair type is the
    mistake the split prevents; the binder map it needs is carried by the render context.
  - **`<histo>` and `<aux:>` have no encoding when their read is written.** `elaboration.md` §4.2
    leaves a history stream's base case unstated, and `@aux d` names a companion operation where
    every other read names a field, so "the companion's result at `f`" is undefined when an arm has
    several recursive fields. Both are reported at the read rather than treated as a plain fold.
  - **The minted pair's name is the author's namespace, so a collision is reported.** The name is
    derived (`Para_<fold>_<carrier>`) and registration is final, so a program declaring it is told
    which fold needed which name — never left to a thrown `TypeRegistryError` from a pass whose
    contract is to report.
- **A fold's result type is declared or inferred; it is never defaulted to `Any`.** `T-Fold`'s `σ`
  is the fixpoint `⨆ᵢ type of tᵢ` seeded at `⊥` (`lc.md` §5.2) — the join's identity, so the arms'
  common type is the result. The limit is the **join**, so arms with no common supertype below `Any`
  make the fold `Any`; that is the typing rule and it does not change. What changes at the surface
  is that an omitted `out:` is **inferred** as that LUB, and an inference landing on `Any` from
  _disagreement_ is **reported**, not admitted. The reason is the direction of subtyping: `Any` is
  the top, so an entry typed `Nat → Any` is substitutable into no narrower position and its declared
  result says nothing about its arms — a caller cannot use the value where the arms' type is wanted.
  Writing `out: Any` makes that an explicit decision. An arm that is itself `Any`-typed is the
  honest case and is accepted, since `join` collapses the two into `Any` and only the arms can tell
  them apart. A **declared** `out:` is a premise on every arm, checked case by case so the
  diagnostic names the arm and its type rather than the join's `Any`. `elaboration.md` §1.3 states
  both rules; `T-Fold` is unchanged.
- **Iso-recursive, not equi-recursive.** `fold_T`/`unfold_T` are explicit core terms, not silent
  coercions. Rationale: in Lapis, fold and unfold are not type coercions (as in TAPL) but the
  primary computational constructs — the catamorphism and anamorphism. They carry semantic weight:
  `properties` (algebraic laws), `@requires`/`@ensures` (contracts), `<para>`/`<histo>`/`<aux>`
  (recursion scheme modifiers), and `<in:`/`<out:` (type specs) are all declared _on the fold_.
  Making fold/unfold implicit (equi-recursive) would destroy the declaration surface where the user
  tells the compiler the algebraic structure of their operation — which is the whole point of the
  language. The hybrid: iso-recursive core + elaboration, equi-recursive surface for pattern
  matching inside fold handlers (the user pattern-matches directly; the fold machinery manages the
  recursive boundary). Subtyping rules (S-Data-Width, S-Data-Depth) use the guarded assumption
  (`α <: T'` in the premise) — the standard iso-recursive treatment (Amadio-Cardelli).

### Design rationale narrative

The calculus is shaped by three deliberate choices, each with a cost that is paid back by a design
feature:

1. **F<:, not Fω.** No higher-kinded polymorphism, and **no generics at any kind**. Subtyping is the
   sole abstraction mechanism (Meyer, Bracha); protocols are predicates over the subtyping lattice,
   not type-constructors. The cost — loss of parametricity — is recovered _by declaration_ via
   `properties`. Permanent: no surface type-variable or type-parameter production exists or will.

   **What this rules out, named.** Two frameworks state the capability the surface does not have.
   **Ernst**, "Family Polymorphism" (ECOOP 2001), and **Oliveira & Cook**, "Extensibility for the
   Masses" (ECOOP 2012), object algebras. In both, an operation is written once and refers to _the
   family it is installed in_, so an inherited operation reaches an override in a subtype. That
   needs a **distinct family type** alongside the carrier type — the algebra object in Oliveira &
   Cook, the family object in Ernst — and it is a type-parameter mechanism. Lapis spells one type
   where those frameworks spell two: `Self` is the carrier of the scope, and a signature has no
   second type to name.

   `Family` is **not** that family type, and the collision is only a name. In this language `Family`
   is the μ-bound recursive **field**: the type of a variant's recursive position, declared inside
   the variant and legal nowhere else (`prelude.md` §3). Oliveira & Cook note that object algebras
   need no F-bounds, so their absence here is not what forbids family polymorphism — the absence of
   type parameters is. The fusion combinator those papers call `Combine`/`Union` **is** present, and
   is spelled `properties: (distributive: #fold)` over a `merge`; only its implementation is
   outstanding (`overview.md` §12.42, [#128](https://github.com/lapis-lang/lapis-lang/issues/128)).

2. **μ/ν, not general fix.** Data is μ (initial algebra); codata is ν (final coalgebra). No `fix` or
   `Y`. Termination of folds and productivity of unfolds follow from the F-structure being the
   measure — no separate termination checker. This is the soundness lever.

3. **Iso-recursive, not equi-recursive.** (See bullet above.) The cost — explicit fold/unfold in the
   core — is paid back by the declaration surface for laws, contracts, and recursion scheme
   modifiers.

4. **Effect-free.** No effect type. Contracts elaborate to `Result`; IO is a Mealy data value. The
   core is sound for pure fold/unfold + contracts-as-results.

**Position vs. Verse (Epic Games).** The most credible recent contrast — full comparison in
`_docs/theory/lapis-vs-verse.md`, summary in `why-lapis.md` §3. Verse's two-decade lineage (Ontic's
committed choice → λℵ's set-theoretic single-term language → the untyped Verse calculus) converges
with Lapis on rejecting the primitive conditional, but the foundations are incompatible:
**types-as-predicates (sets) vs types-as-shapes (μF/νG)** — a set has no recursion structure, so a
terms-only foundation deletes fold/unfold, the bialgebra, and the law machinery Lapis exists to
build (λℵ's own undecidability wall is the cautionary precedent). Verse makes logic, failure, and
time ambient in one unified calculus with a fixed closed effect vocabulary and per-effect totality
(`converges` sublanguage); Lapis stratifies — failure is data, logic is a fixpoint fragment, time is
external (Mealy driver) — with unconditional totality. The compatible residue: the _phase
distinction_ (types-as-shapes govern elaboration; types-as-predicates — contracts, law screens,
`instanceof` — govern the live runtime), already Lapis's implicit practice, now stated explicitly.
Verse has no algebraic-law story; the exploitation tier is unoccupied there too.

## Evaluation model

- Eager data (μ), lazy codata (ν). Fixed by declaration kind — NOT a user knob.
- Church–Rosser invoked to justify compiler rewrites _within_ each strategy (confluence for
  terminating reductions).
- Strictness of data fields is part of the type. Lazy field = explicit `Lazy τ` (trivial codata
  wrapper) or behavior-typed field.
- **Application is call-by-value.** The eager/lazy split above is a _field and generator_ strategy;
  it does not change the application rule. Totality removes call-by-name's classical motive (a
  well-typed argument cannot diverge), and the two surviving pressures both favour CBV: the cost
  algebra is stated over evaluated arguments (`cost.ts`), and contract firing order must be statable
  — `demands:` on an unused argument fires at the call site. See §"Function values".
- Codata contracts (demands/rescue) are observation-gated — fire at observation time, not
  construction. State as feature.

## Effects

- Core is effect-FREE. Contracts (DbC) not effect systems (per lapis-js#113 analysis).
- rescue/retry elaborate to `Result`-typed core terms (sum of success/failure + retry counter).
- IO is a Mealy machine — pure data value `{init, request, respond}` interpreted by runtime. IO is
  data, not an effect.
- 20% gap (deferred exec, multi-shot continuations, nondeterminism) parked in `query`/future `Amb`.

## Laws: static where possible, dynamic when needed

- Type soundness (Progress/Preservation) is static + total — proved for fold/unfold typing,
  independent of law truth.
- Law soundness is a SEPARATE theorem, best-effort: compiler discharges statically what it can,
  runtime sample-checking (LawError) for rest.
- **Law authority is the provenance ladder (resolved 2026-09-12).** No third-party certification:
  Model B (external Coq/Agda/Lean certificates) is **rejected** — the trust anchors are the language
  definition and the programmer's own declarations, exactly the trust already extended by using the
  language. Every law in `E` is an axiom carrying a **provenance tag**:

  - **`primitive`** — the language definition pins builtin operations with fixed law sets (e.g.
    `Int.+ : associative, commutative, identity: 0`). Authority: language fiat; the TCB is the
    language implementation, the same trust already granted for totality/evaluation. The primitive
    tier is also the **axiom base** for derivations: composite laws over folds built from primitives
    are derivable via BMF calculational rules (fold-fusion etc.).
  - **`discharged`** — the compiler establishes the law itself, via three mechanisms:
    1. _Finite-domain exhaustion_: for genuinely finite types (Bool, enums, records of finites) the
       entire input space is checked — a **proof, not a screen**.
    2. _Bounded-domain exhaustion for machine-finite types_: `Float`/`Int`/`Char` are
       pattern-matched data over fixed alphabets and fixed encodings (binary64 has exactly 2⁶⁴
       inhabitants, including `Inf`/`NaN` as in-domain values). Full-domain enumeration is possible
       in principle; sub-space enumeration **certifies the checked space**.
    3. _Derivation_: law schemas proved from primitive laws + fold-induction skeletons (the BMF
       calculus as the discharge engine). **Implemented** — `src/core/derivation.ts`: the bounded,
       search-free discharger; the derivable fragment is defined by what the engine closes (the
       characterization), and an `asserted` law is never an axiom step (no laundering).
  - **`asserted`** — programmer declaration, screened (falsifies, never establishes). The honest
    residual: laws on unbounded-depth types (List/Tree-shaped μ-types) whose handler bodies call
    non-primitive, non-discharged operations in semantically essential ways.

  Soundness of `↝` is **relative to E**, and the trust boundary corresponds to a theorem: laws in
  the `discharged`/`primitive` tiers are established unconditionally (by the discharge mechanism);
  only `asserted` laws carry declaration risk. A rare false `asserted` law (e.g. a fold that
  collapses at a hidden threshold — expressible despite totality, since the cage constrains
  recursion shape, not handler-body semantics) corrupts rewrites silently, which is why the residual
  carries visible provenance plus the observation channel below.
- **Rice-style undecidability bounds the discharge fragment; it does not erase it.** Totality does
  NOT make extensional properties decidable in general (equivalence of total programs is still
  undecidable for expressive total calculi). But the correct question is _which_ extensional
  properties of this particular calculus are decidable — and the cage carves out the non-empty
  fragments above (exhaustion, derivation) that no general-purpose language possesses.
- **Laws are environments, not terms.** The core acquires an operation signature environment `Ω` and
  an equational theory environment `E` (peers of `Γ`/`Δ`), plus a named operation application form
  `op(t₁, ..., tₙ)` — definitional sugar whose definition `Ω` carries. Laws live in `E`, attached to
  the operation _name_, never in the term grammar. Laws generate an equational theory (`≡`), never
  evaluation steps: AC-laws as reduction rules would immediately nonterminate (oscillation). The
  optimizer uses directed consequences (`↝`) of `≡` — the direction is a compiler strategy, not
  semantics. See `_docs/theory/lc.md` §7. (`Σ` stays reserved for the unfold seed type per lc.md
  §2.5.)
- **Operation identity must survive elaboration.** Surface operator use elaborates to
  `op(t₁, ..., tₙ)`, not to an anonymous lambda — otherwise `let`-inlining erases the very identity
  an optimizer needs to recognize two applications of the same algebraic operation. This is the one
  core-syntax concession laws require; it is sugar over ordinary application, so the core stays
  computation-minimal.
- **Closed law vocabulary.** Users declare membership in a fixed catalog (associative, commutative,
  identity, idempotent, involutory, distributive, absorbing) — never arbitrary equations. Arbitrary
  user equations would import the full equational-theory problem space (matching modulo AC, critical
  pairs, undecidable equality) into the compiler.
- **Intrinsic vs. relational laws.** One-operation laws (associative, ...) vs. two-operation
  relations (distributive:g) are distinct in the core representation — different axiom schemas,
  different screening arities.
- Core carries law _declarations_ as constraints, not proofs. Checking strategy is per-law,
  per-mode. The verification ladder is `asserted` (screening, the floor) → `discharged`
  (exhaustion + derivation — algorithmic because the induction motive is fixed by the fold schema) →
  `primitive` (language fiat). Provenance upgrades evidence; it never gates declaration. Lapis does
  not compete with proof assistants on arbitrary theorems (unstatable without dependent types,
  excluded by F<:); it substitutes for them on catalog claims — see
  `_docs/theory/lapis-vs-provers.md`.
- **Runtime observation as the fourth channel (live-image mode).** No finite evidence establishes a
  universal law, but a live system accumulates it: the property harness continuously re-screens
  declared laws against actual usage, building per-operation evidence profiles; an observed
  counterexample **withdraws** the axiom from `E` at runtime (checked mode), making bad library laws
  self-limiting rather than silently corrupting. For `asserted` laws on unbounded-depth types this
  is the only additional evidence channel that exists — something neither Coq nor Haskell can do,
  possible only because Lapis is a live system with an executable theory. Package-boundary trust
  policy (which tiers a build may exploit from dependencies) is a follow-up decision, not v0.3.0.
- Leaves room for Lapis as a Programming Language System (Smalltalk/DBMS family): live-image mode
  with runtime checking.
- **Parser associativity ≠ algebraic associativity.** The parser groups binary operators
  left-associatively (a syntactic convention); `associative` declares a semantic equivalence between
  the two groupings. Documented explicitly to prevent confusion — see lc.md §7.3.
- **`Ω` is acyclic by construction (cycles × growth).** Named operations reintroduce a call graph;
  unguarded cyclic op references would reintroduce general recursion through `Ω` with no syntactic
  witness of a decreasing measure — the Charity-style per-program semantic checker this language
  deliberately does not have. Rule: **an operation may only reference operations declared earlier in
  `Ω`** — a decidable dependency-graph condition checked once per declaration, the same
  stratification family as Datalog's negation stratification. The framing: unsafe recursion =
  **cycles × value growth**. Datalog forbids growth, keeps cycles (finite active domain ⇒ finite
  lattice ⇒ monotone ascent to lfp — termination and PTIME by construction). Lapis requires growth
  (constructors are the point; μ-types are initial algebras) and so forbids cycles. The two moves
  are dual. Lapis already runs the Datalog argument where it applies: `relation`/`closure` is a
  fixpoint engine over the finite span-projection space, cycles included.
- **Cost is analyzable: certified vs. flagged (the cost algebra).** Totality guarantees termination,
  not feasibility — but container-shaped recursion (a fold's recursion tree isomorphic to its input
  structure, independent of handler bodies) makes a **cost/depth algebra** mechanically computable
  over terms. The stratified fragment (no value-size feedback) is **certified** — its
  primitive-recursive/polynomial bounds close by recurrence; affine constructor use extends
  certification (Hofmann LFPL). The residual — higher-order result-size feedback, the Ackermann
  shape — is undecidable in general (the correctly-stated Rice wall) and is **flagged** statically,
  then observed at runtime (profiling — the same certified/flagged split as law provenance). See
  `_docs/theory/semantics.md` §5.5. **Implemented in `src/core/cost.ts`**: the polynomial-form
  expression algebra, the recurrence solver (the recursion variable must appear BARE in the step — a
  symbolic factor riding it is multiplicative feedback, which does NOT close: the certificate states
  the recurrence coarsely rather than a false linear bound), the memoized op summaries, `CostEngine`
  (the grammar-subclass vehicle) and `CostPass extends SemanticPass` (the derivation-tree entry),
  with the flag's payload (the feedback edge, the missing bound, the suggested runtime profile) in
  `test/cost.test.ts`.

### Quotient types (open — deferred)

- **The gap.** Data equality is structural; codata equality is bisimulation (already a coinductive
  quotient); terms have `≡`. Missing: **quotient μ-types** `T // ≈` — data types whose elements are
  equivalence classes of a user-declared relation (Nuprl, Hofmann). Without them, laws are
  optimizer-visible but never runtime-observable (`equals(Bag(1,2,3), Bag(3,1,2))` is false without
  hand-written canonicalization), and law-bearing folds lack their natural denotation: the initial
  (Ω,E)-algebra — the term algebra quotiented by declared laws.
- **Position (tentative, not v0.3.0).** Lapis's enforcement already makes quotients _definable_ (the
  relation `≈` is a fold; the canonicalizer is a fold); the missing piece is _declaring_ them. Two
  candidate mechanisms reuse machinery already on the books:
  1. **Well-definedness as a screened algebraic claim (Model A).** Eliminating from `T // ≈`
     requires proving `x ≈ y ⟹ f(x) = f(y)` in Nuprl/Coq-style systems. Lapis would make "this fold
     respects `≈`" a law-vocabulary claim (`respect: #equalsOp`), screened by sampling, trusted as
     an axiom in `E` — the same authority model as every other law, no proof obligations. This is
     the distinctive option; no mainstream language has it.
  2. **Canonical forms as computational content.** The directed rewrites (`↝`) normalize to
     representative terms, so `T // ≈` has decidable equality and efficient hashing/dedup — avoiding
     the setoid tax (relations threaded through every signature, no canonical representation).
- **Open sub-questions** (see `semantics.md` §9.9): cross-theory congruence for elimination into
  another quotient; interaction of `≈` with `equals`-as-a-fold, hashing, memoization; quotient
  subtyping (`T // ≈` vs `T // ≈'`) — no standard treatment exists; coinductively-defined `≈`.

## No conditional — branching is structural dispatch

- `Bool` is a data type: `Bool = μ α. (True | False)`, and it appears in **result position only**. A
  predicate eliminates a meaningful type and produces a verdict (`fold isWarm <out: Bool>`); `Bool`
  is never a declaration site.
- **There is no named eliminator for `Bool`** and no sugar for one. An operation declared on `Bool`
  that returns its two outcomes takes them as parameters — it discards its eliminated structure and
  has nothing to dispatch on, inverting the rule that every operation is declared inside the type it
  eliminates.
- **Branching takes two forms, both structural.** Fold arms dispatch on a variant, so the arm keying
  is the decision. Unfold arms decide on a seed — `guard | payload`, first match wins.
- **A decision with no discriminating variants is a decision on a seed**, so it belongs in an unfold
  over a declared seed type, never in a fold arm's body (`syntax-design.md` §"Behavior").
- **Fold arms stay order-free.** Guards on fold arms were considered and rejected: no corpus arm
  needs one, and they would make arms a first-match chain, spending exhaustiveness checking, the
  per-variant induction skeleton (`derivation.ts`), and variant-keyed inheritance (#86). `unfold`
  escapes this because generators are first-match by construction.

## No base types — everything is μ or ν (pattern-matched data)

- Base types (`ι` in the calculus: `Int`, `String`, `Bool`, ...) are **eliminated**. All types are
  `μ` (data) or `ν` (codata).
- `Bool` = `data Bool (True | False)` — named constructors, zero fields.
- **A value spelling is a declared constructor's name.** There is no special-value category: no
  `nil`, no reserved `true`/`false`. A literal is whatever text a declared pattern matched, and
  every other value is written as the constructor that builds it (`True`, `False`, a declared
  `Nil`). The consequence is that an undeclared name denotes nothing rather than being a value the
  language supplies — the same rule that stops an unknown type name from minting a `TypeVar`
  (`overview.md` §12.29, §12.69). A null value specifically has no denotation to give: the calculus
  has no such term (`lc.md` has no `nil`), and `Nothing` is the uninhabited bottom type, so a
  spelling for it could only ever mean "nothing at all".
- `Int`, `String`, `Complex`, `Rational`, etc. = `data` types with **pattern-matched constructors**
  (a compact specification of an infinite constructor set). `Int`'s one pattern is `-?[0-9]+`,
  covering both signs.
- `Nat` = `data Nat (Zero | Succ pred: Family)` — a **named** Peano carrier, not a pattern type. It
  carries the integer story where a definition is required of the _language_ rather than of the
  lexer, and it is what the law suite's `add` is declared over. There is no `Nat <: Int`: pattern
  subtyping requires the subtype to declare every pattern source its super declares, and `Int`'s
  language is not `Nat`'s. See [`theory/prelude.md`](./theory/prelude.md) §2.4–§2.5.
- **Pattern language**: restricted regular fragment with type references — character literals,
  character classes `[...]`, negated classes `[^...]`, any character `.`, quantifiers `+ * ?`,
  escape `\`, type reference `<TypeName>` (pattern interpolation — match the pattern of another data
  type here). NO alternation `|` (use multiple variants), NO groups `()`, NO anchors, NO
  backreferences. Compiles to a DFA for flat patterns; type references make it context-free (handled
  by the lang-forma engine's lazy recursion). Longest match wins; declaration order breaks ties.
- **Pattern constraints**: patterns match contiguous characters. A pattern may consume whitespace if
  its structure includes it (via `.`, `[^...]`, character classes containing space, or delimited
  regions). Whitespace that no pattern consumes is a token boundary (fallback). Patterns must be
  **anchored** — must start with a specific literal character or character class (not `.*` or `*` or
  `?`); a pattern starting with `.` is allowed only if preceded by a literal delimiter (e.g., `".*"`
  is fine; bare `.*` is rejected). This is how lexers work: undelimited patterns (like `[0-9]+`)
  naturally exclude space; delimited patterns (like `"<Char>*"`) naturally include it.
- **Metacharacters** (must be escaped with `\` when meant literally): `+ * ? [ ] \ . < >`. `.` = any
  single character. `<TypeName>` = type reference (non-terminal). `\<` and `\>` = literal angle
  brackets.
- **Bootstrapping order**: alphabet (primitive — input domain, not a type) → `Token` (primitive: raw
  matched text, the one non-μ type, core-only and not user-spellable) → `Char` (`'.'` — any quoted
  single character) → `String` (`"<Char>*"` — quoted sequence of Chars) → `Int` (`-?[0-9]+`) →
  `Bool` (named) → operators on `Int` → everything else. `Token` is deliberately absent from the
  _prelude_, which is the user-visible layer: the core needs it to type the `match` binding, and a
  program never names it (`theory/prelude.md` §2.1).
- **Pattern-matched folds are flat**: no `Family` fields, no recursion. The fold is a single-step
  extraction: the handler receives the matched token (implicit `match` field) and transforms it.
  Recursion depth 1.
- **Mixed constructors**: a `data` type can have both pattern constructors (terminals/leaves) and
  named constructors (non-terminals/recursive). The `data` declaration _is_ a grammar production;
  the `fold` is the semantic action. This is grammar-as-semantics at the language level.
- **Lexer priority**: patterns > operators > identifiers. Within each phase, longest match wins;
  ties broken by declaration order. Named constructors take precedence over patterns when both could
  match (more specific).
- **No collection literal.** A container value is a declared constructor, never a bracketed or
  braced spelling: `List`'s empty value is `Nil` and a non-empty one is `Cons …` / the `,` operator.
  There is no `{}` or `{a, b, c}` production, so no array literal, no list literal, and no array
  type to go with one (`prelude.md` §2.6 retires `Array`). The `,` operator is the only
  multi-element spelling, and it is a fold on `List` rather than sugar over one (`overview.md`
  §12.71).

## Comments and result annotations

- **Comments are `/* ... */` — flat block form, one level.** The first close delimiter ends the
  comment, so an inner opener is ordinary text and prose may not contain the close delimiter; there
  are no escapes. A star that begins no close delimiter is content, so prose may end in one. Nesting
  was rejected: written as a production its content alternation overlaps the opener, so `n`
  delimiter runs cost `2^n` derivations, and no mainstream language nests (`overview.md` §12.80).
  Consumed at statement boundaries before any token phase; the production sits only in the line-end
  and between-items positions, so no expression and no declaration body item can contain a comment
  node.
- **Value spellings reserved:** strings `"foo"` (`String = μ α. "<Char>*"` — `\"` inside, the
  `match("p")` convention), char values `'a'` (exactly one character; `\'` inside).
- **A comment's position is its grade.** Trailing after an expression = a _result annotation_ (a
  record of what it produces — documentation-grade, never checked by the language; the future
  checker is a doc-example harness). Own-line = a _prose comment_ describing the construct beneath
  it (forward association). The realization behind the grade rule: top-level source has no
  expression statements — trailing annotations are a doc-fragment device; the language's checked
  answer for result claims in real code is contracts (`ensures:`/`invariant:`/`demands:`).
- **Reservation rules (generalizing the letter-leading pattern rule):** a user-declared pattern's
  leftmost-matchable set (computed from its AST) must exclude `'` and `"` — reserved for the char
  and string value forms — AND its reserved two-character PREFIX language must exclude `/*`: a
  pattern whose matchable strings can begin with the comment opener is rejected (the prefix check
  walks the AST's per-position first-sets, so `/[0-9]` stays legal while `/*`-spelling shapes
  reject). Built-ins exempt (they define the spellings). Declared symbolic operation names may not
  contain `/*` or `*/` (the comment scanner runs at every boundary before lexical phases).
- **Retired:** the `"..."` comment form (the original §1.4 assumption — died when strings stayed
  double-quoted: a shared delimiter reintroduces the comment-vs-value ambiguity); a `comment ...`
  keyword (freezes descriptions into source — wrong channel for the Language-System roadmap;
  image-time association is the metaprogramming lane's mechanism, `language-design.md` §5 Stage 7).

## Layout

- **A construction's field pairs are the one form that may span lines, and they continue at the arm
  body's column (12).** L1 already says a block's contents sit one unit past the line that
  introduces them and that "continuation lines are indented further"; the missing piece was _which_
  production continues. It is the pair list: every pair may begin a line at column 12, so the
  variant name and the first pair need not share a line. That is not a fourth column tier — it is
  the column of the body the construction sits in, which is why a `map` transform's body
  (`fieldTransformProd`) and a `<aux: …>` clause body get the same continuation for free. Two
  consequences are load-bearing. A keyword part's value does not continue — `x a: Empty` is a send,
  not a construction, so `b: Empty` below it is a parse error. And the column is exact rather than
  "any deeper", so a pair sits where the body does and nowhere else. Rejected alternatives: a
  _distinct_ fixed column (the body's column already exists as `ARM_BODY_COLUMN`, so a second
  constant would be one number meaning one thing at two sites), and parentheses-only (the
  parenthesized form takes a single `expr`, so it would need widening too, and it buys no clarity
  over the column rule). The separator carries no space production of its own: `lineEnd` already
  consumes the run before the newline, and two adjacent space productions let one run split between
  them — the multiplication `overview.md` §12.88 fixed for line ends. `surface-grammar.md` §4,
  `overview.md` §12.89.

## Program shape and name introduction

- **A program's top level is declarations only.** `program ::= declaration*` — no expression
  statements, and no definition/binding form. `name = expr` is **not** a production, at any level:
  `=` is an equality _operator_ (a declared fold name, §"Symbolic operation names"), so a definition
  spelling would also reintroduce the uniform-precedence footgun (`x = y + 1` grouping as
  `(x = y) + 1`). Trailing comments in the docs are documentation fragments — a doc-example harness
  device, never source (`surface-syntax.md` §1.4).
- **Names are declared, never bound.** A value name is introduced by a zero-field variant
  (`variantRef`, `src/surface/grammar.ts`). A computation name is introduced by an operation
  declaration — which is what makes it carry a declared type, membership in `Ω`, a law set
  (`properties:`), and a memoized cost summary. Nothing introduces a name by assignment: the core
  has `let` and no store (`lc.md` §3, `E-Let` and no `E-Assign`).
- **Every binding site introduces a name once.** The sites are a variant's field, an arm head's
  binders, a contract clause's head, and a `map` transform, and each is a _declaration_: a second
  introduction of one name in one scope is rejected there (`duplicate-field`, `duplicate-binding`,
  `duplicate-transform`, `duplicate-arm`). The rule is the same one read at each site, not one rule
  per site. An arm head's binders joined that list when they stopped being the declaration's field
  names (`surface-grammar.md` §4.1, `overview.md` §12.105): field names are distinct by
  construction, an author's `:`-marked names are not. A duplicate arm is included even when the two
  bodies are textually identical — a fold's arms are a dispatch table keyed by variant (`lc.md`
  §3.1), so the second arm has no scope to override and is simply unreachable, and "the same body,
  so it does not matter" would reward the copy-paste the rule exists to catch. An _inherited_ arm's
  override is a different relationship, owned by comb inheritance (`surface-syntax.md` §4.1,
  "Extension semantics"). `Family` and `Self` are references the language defines, so no binding
  site may take either name (`reserved-binding-name`) — the same rule `RESERVED_DECLARATION_NAMES`
  applies to declarations (`overview.md` §12.16), read from the other side. A `map` transform's
  parameter is author-chosen and may take no machinery name at all; a clause head names those same
  words for a different reason — it is a parameter list, so `self` names the argument the machinery
  passes in the slot that word denotes rather than borrowing a name from somewhere else
  (`surface-grammar.md` §4.5).
- **A clause head is a parameter list, and nothing in a clause is ambient.** A clause's body is
  applied to the arguments its kind is declared with (`elaboration.md` §5.1–§5.3), so the head is
  that argument list: one name per argument, with the operation's `in:` last where it declares one
  and `rescue`'s `retry` after it because a retry is the closure the handler returns rather than an
  argument it is passed. Three consequences follow, and each exists because the alternative made a
  head decorative. **The count is exact** — a head one short leaves a slot unnamed and one over
  names an argument nothing passes. **The names are compared as a set, not a position** — a slot
  name is the machinery's, so `old` identifies the pre-call snapshot wherever it is written, and
  `ensures self result old` is the same clause as `ensures self old result` rather than a swap that
  reads the wrong argument. What is reported is a name that is no slot at all, or a slot no name
  covers. **Nothing is supplied invisibly** — `self` is readable because the head wrote it, and
  declaring `in:` does not put `in` in a clause body, which is what makes the head the single place
  a reader sees what the body may use. `_` discards the slot at its own position, exactly as an arm
  head's `_` discards a field.
- **There is no arm-level binding form.** No `let … in`, no `name ::= expr` header, no
  initialised-slot block, and no default-valued block parameter used as a binder. Each candidate was
  rejected on its own terms:

  | Candidate                                | Rejected because                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       |
  | ---------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
  | `let … in`                               | Two keywords for zero new semantics — `T-Let`/`E-Let` is `λ`-application (`E-App`), so the form buys only spelling. `let` is not a declaration former and `in` is not an operation name; exposing both makes `in` a surface keyword for the first time (it is currently reserved only for the core's terminator) and adds a non-declaration grammar former to a language whose pitch is "your declarations are your lexer".                                                                            |
  | `name = expr` at arm level               | Steals `=`, a declared operator (same defect as the top-level form).                                                                                                                                                                                                                                                                                                                                                                                                                                   |
  | `name ::= expr` / `name := expr`         | Would be the only reserved _operator spelling_. `opIdent` is deliberately keyword- and shape-permissive (`grammar.ts`), and `LC_RESERVED_WORDS` is `["in"]` alone because every keyword position is positionally disjoint from operation application. An infix `::=` is not disjoint: `lo ::= x` is simultaneously a declaration line and a well-formed binary expression. It also silently settles the open operator-charset question (whether `:` is an operator character) by carving a hole in it. |
  | Initialised block head, `[x: 40 \| …]`   | Defaults are observable only at a call site, so the block must be _called_ — the surface has no application production (§10 open question 11). Auto-invoking a block in arm position would give one syntax two meanings by position. Worse, a block standing alone in an arm body has no expected type, so its parameter is typed `Any` (`elaboration.md` §2.3) — a regression from the checked type a declared operation carries.                                                                     |
  | `Let` constructor + infix `in` operation | The only candidate that reserves no vocabulary, but a runtime constructor cannot bind a name: binder names resolve at parse/elaboration time (`extendCtx`), so this requires names-as-values and an environment interpreter — contradicting "static where possible" and the ban on ambient scope, and requiring `Symbol` back (retired, `overview.md` §12.23) with its interning/equality and reference-vs-value collision unresolved.                                                                 |

- **An intermediate needed by an arm is a declared sibling operation.** Either a fold consumed by
  another fold, or a companion fused into the same traversal via `<aux: …>`. This is not a
  workaround: the declared form is strictly stronger (declared type, reuse, laws, cost summary,
  identity preserved through elaboration by `E-Op`). The quadratic formula is the canonical case —
  the discriminant is a `fold discriminant <out: Float>` and `roots` is `<aux: #discriminant>`
  (`examples/quadratic.lapis`). The corpus supports the rule: no worked example in `_docs/` needs a
  local except the two-root case, which `aux` already serves.
- **Revisit trigger.** Reifiable binding (a `Let` _value_, programs-as-data) is a Stage-7
  metaprogramming question, not a surface-syntax one. Any such proposal must first answer name
  interning and equality, and the `#name` reference-vs-value spelling collision — exactly the clause
  `overview.md` §12.23 leaves open for `Symbol`.
- **Every name position is resolved, and each has exactly one rule.** Four positions name things,
  and each is checked in the pass that can see what the name needs: a **type name** must be built in
  or declared; a **constructor** must be a declared variant, with a qualifier naming a type that
  declares it; an **arm head's bindings** must be the carrier variant's field names, positionally;
  and an **operation occurrence** — a lowercase name in reference, operator, or postfix-message
  position — must denote a binding in the enclosing body, or (in a send position) a declared
  operation. An unknown name in any of them is an error at the name, never a silent pass-through
  that surfaces later as "the definition does not type-check" (`overview.md` §12.70).
- **A reference position admits a binding only; a send position admits a declared operation.** An
  operation is reachable only through an instance of its carrier, and the receiver of a send is that
  instance — so in `x size` and `a + b` the name has an owner to resolve, now or at `T-Op`. A bare
  `opRef` supplies no receiver, so it has no owner to select and no core spelling: the core reads a
  bare name as a variable (`surface-syntax.md` §3.1 — a function value cannot be passed). Admitting
  a declared operation there would only move an unavoidable failure downstream, which is the defect
  this rule exists to remove.
- **A body's scope is per body, and the operation set is whole-program.** An arm binds its own
  head's fields and, when the fold declares one, `in`; a sibling arm's bindings are not in scope,
  because each arm is its own clause. Declared operation names, by contrast, are collected across
  the whole program, because the surface has no declaration ordering rule — a fold may name an
  operation declared below it. The core still applies its own ordering when it installs `Ω`; that is
  the core's rule, not the surface's.
- **`self` is an unfold name, not a fold name.** It denotes the codata value an unfold generator
  constructs, and the core binds it only there (`typing_grammar.ts`'s `typedUnfoldGenerator`). A
  fold handler's context is built from the variant's field bindings and nothing else, so a fold arm
  reading `self` names nothing. Resolution rejects it in a fold arm rather than letting the emitted
  term fail as one opaque type error (`overview.md` §12.86); which fold-arm value `self` _should_
  denote is a separate question ([#172](https://github.com/lapis-lang/lapis-lang/issues/172)).
- **`not` is a declared operation, not a keyword.** `prelude.md` §3.3 declares it on `Bool`, and a
  keyword cannot be declared — the same token cannot be both. The suffix send `b not` is an ordinary
  message send to that fold (`overview.md` §12.75).
- **A field is not a selector.** A field is a slot a variant declares, so it has no declaration of
  its own and cannot be the name of a send: `somePoint x` sends `x`, which names no operation.
  Uniform access is stated in terms of _parameterless folds_ (`elaboration.md` §2.5), so a field is
  read by a **declared** fold that projects it, and the prelude's own accessors (`size`, `first`,
  `tail`, `isEmpty`) are folds for exactly this reason. The fold may carry the field's own name —
  `fold x` and `fold y` beside `Point2D x: y:` read as `p x`, because a fold's key and a variant's
  slot are different namespaces — so the call site is the one a reader expects; what is new is the
  declaration. No per-field accessor is derived — deriving one would give every field a name in `Ω`,
  collision-prone across variants and outside the author's control. A send naming a field is
  rejected at the name with a diagnostic that says so (`overview.md` §12.76).
- **A selector names an operation; a binding is a receiver, never a selector.** A send either
  applies an operation (`pred size`) or calls one with an argument (`pred plus: Zero`), and in both
  the name is the operation's. So a name in a message, operator, or keyword-part position must be a
  declared operation, and only a **reference** position admits a binding. This is the same namespace
  distinction the field rule above relies on, read from the other side: reaching a binding is the
  send's **receiver**, and no binding has operations of its own. Two consequences follow, both from
  `elaboration.md` §2.3's "a selector has one keyword part at most, because an operation takes the
  receiver and at most one `in:` value": several keyword parts name no operation at all
  (`selector-arity`, kept separate from `arity-mismatch`, which is an arm head against a variant's
  field count), and a selector can therefore never be an application form. That is why the retired
  `value:` spelling cannot work in any position, whatever the receiver is. The diagnostic's remedy
  follows the send form, because the fold that satisfies one does not satisfy the other: a bare send
  is a property access (`fold x <out: T>`), a keyword send passes an argument
  (`fold x <in: T, out:
  U>`), and an operator send gets no remedy at all because both operands are
  positional.
- **The reason is a type whose variants present one value differently.** `data Plane` with a
  `Cartesian x: Float y: Float` variant and a `Polar r: Float theta: Float` variant is the
  representative case: `x` is a stored slot on one and `r · cos θ` on the other, so no field read
  can denote it — `x` is not a field of `Polar`, and a resolver would have to reject `p x` or
  dispatch on the variant a value is at runtime, which a static `Ω` cannot do. The operation
  spelling is the only one that covers both representations, and it is what gives a _partial_
  relation (`head` on a `List` whose `Nil` has no head) somewhere to state its `demands:` condition.
  So the field read is not rejected for want of machinery; it is the special case where every
  variant happens to store the value. `elaboration.md` §2.5 carries the worked example. A fold may
  be named after the field it exposes — `fold x` over `Plane` is legal, because `Ω`'s key and a
  variant's slot are different namespaces — so `p x` still reads as it did; what a field read cannot
  do is mean the computed arm.

## Function values: no literal, no wrapper type

- **There is no block literal.** `[params | expr]` is removed from the grammar. It was the surface
  language's last anonymous binder: no top-level definition form, no `let … in`, and no arm-level
  binding remain (see the section above), so retiring it completes that rule rather than departing
  from it.
- **Why remove it at all.** The literal bought nothing the declared form does not: an operation
  reference carries a declared type, a `properties:` law set, membership in `Ω`, and a memoized cost
  summary (`lc.md` §2.2, `E-Op`); an anonymous lambda carries none of them. A block literal was also
  a thunk-by-hand in the one place (contracts) where the elaborator was already going to delay the
  body.
- **A function value is a value of function type.** Its type is the operation's curried signature, a
  `FunType` chain (`ops.ts`'s `OpSig.signature`) — there is no function-value type in the prelude,
  and no wrapper for a lambda to inhabit. An intermediate `Block<σ,τ>` codata type was considered
  and **rejected**: it would have needed type parameters to be writable, which §2.1 rules out, and
  it would have been uninhabited anyway, since an `unfold` cannot produce a `σ → τ` and an operation
  reference already _is_ one.
- **Applying a function value needs no production.** A keyword send already means "eliminate the
  receiver, then apply the arguments" (`elaboration.md` §2.5): `fold` eliminates data, **observation
  eliminates codata**, and **application eliminates a function type**. Application is therefore
  _derived_ rather than _added_ — there is no `expr expr` production and no `value:` suffix. **The
  surface cannot in fact reach it:** a surface type is `atomType` (`src/surface/grammar.ts`), so no
  declaration can state a function type and no expression can acquire a receiver of one. Application
  stays a core rule, reached by elaboration and never written.
- **Parentheses re-open the message chain.** `(f k: x) k: y` is two sends, not one two-part selector
  — the same mechanism that keeps uniform binary precedence unambiguous. The core's application is
  single-argument, so multi-argument function values are curried by nesting, matching the core's
  `Observer` (one type slot). No tuple/product type is introduced.
- **Under-application is an error.** `xs append` where `append` has an `<in: …>` parameter is an
  arity error, never a silently produced function value. The uniform-access getter/method split is
  unchanged. Partial application (a section) is a separate open item — `overview.md` §12.27,
  [#109](https://github.com/lapis-lang/lapis-lang/issues/109).
- **Operation references are the function-value spelling.** An unbound camelCase `ident` in
  `primary` position resolves through `ρ` (an arm binding), then through `Ω`. Since nothing binds a
  name otherwise, an operation is the only thing such a name can denote — no new resolution rule.
  Qualification follows constructor qualification exactly: `Int double`, bare when unique in scope.
  One rule for variants, patterns, and operations.
- **Contract clauses take an indented body, not a block.** `demands:`, `ensures:`, `invariant:`,
  `rescue:` each take an expression at the arm-body column. The clause's body is always forced by
  the fold machinery at its own chosen moment and never held as a value, so a literal added a thunk
  for no reason and a second spelling for "a body at a given column."
- **A `map` is field-keyed, not variant-keyed.** A transform names one field and binds that field's
  current value; every field it does not name, and the variant itself, is copied. A fold must list
  every variant and is checked for exhaustiveness, whereas a map says only what it changes — that
  asymmetry is the whole reason to have the form, and it is what lets **one** transform apply at
  every variant that declares the field. The variant-keyed spelling spelled an exhaustive fold, had
  to repeat itself per variant, and its recursive arm was a self-call the acyclicity rule rejects;
  it does not say anything a fold cannot, so it was retired (`elaboration.md` §4.4,
  `surface-grammar.md` §4.3).
- **A `map`'s `out:` names the result carrier, which may differ from the declaring type.** Two cases
  the form exists to serve: a **self-map**, where `out:` is the carrier and every field keeps its
  type (`scale` on an integer list), and a **map to another type**, where `out:` is a different
  carrier whose shape mirrors the source's and a field's type may change (`toString`: `42` becomes
  `"42"`). So a map is not the identity on its declaration, and it states its result rather than
  implying one. `Family` is never a result type — it is the μ-bound type variable and no value is
  `<: Family`; a self-map names its carrier or spells `Self`, and may omit `out:` to infer the arms'
  LUB (`elaboration.md` §4.4, `overview.md` §12.91).
- **A `map` transform's key is validated, and a `Family` field is not a valid target.** A key naming
  a variant, another type's field, or nothing at all describes no field while the declaration still
  reads as if it did, so it is `unknown-field`. Naming the recursive field is an error for a
  different reason: the descent through `Family` **is** the map, so a transform there could only
  mean "replace the subterm", which is a fold's job (`lc.md` §5.2).
- **A recursive field stands for the fold's result, so an arm is checked against `out:`, not against
  the carrier.** `T-Fold`'s arm premise is `Γ ⊢ tᵢ : Fᵢ(σ)[α := σ] → σ` (`lc.md` §5.2): the
  recursive position is substituted with σ, the fold's result. The surface's per-arm `out:`
  diagnostic typed it at the carrier instead, which is sound only while σ _is_ the carrier — true of
  every fold in the corpus, and false of every fold whose result is a different type.
  `fold flatten <out: List>` over `Tree` with `Node left right -> left` was rejected as "returns
  Tree, which is not <: List" though the core types the identical term `Tree → Nat`. The carrier
  remains the **seed** for the other question the same function answers — whether the arms agree
  with each other — because a seed cannot move a fixpoint's limit (`overview.md` §12.92).
- **A `map`'s `in:` binder is hygienic against the field names, as a fold's is.** The core handler
  binds the variant's fields, so a field spelled `in_` would shadow the lambda carrying the extra
  argument — and a transform that wrote `in` would silently read the field. `freeInBinding` picks
  the first unused `in_`-suffixed spelling, shared by folds and maps so the two cannot drift.
- **`inverse:` is a map-only key, and installing its law is deferred.** The key describes a map's
  partner; a fold declaring it is `unknown-spec-key` rather than recorded and dropped. Resolution
  checks the pairing's _shape_ — the target must name a declared operation, and a second map
  claiming the same partner is `duplicate-inverse`; a **mutual** claim (`a` says `inverse: #b`, `b`
  says `inverse: #a`) is one pair stated twice and is accepted. The round trip itself is the core's
  `inverse` law (`lc.md` §7.2), which is implemented and screens correctly; the surface now
  **installs** the claim as `asserted` (`elaboration.md` §6.1), but no surface pass runs the screen
  yet, so it is recorded evidence rather than a discharged axiom (`overview.md` §12.35,
  [#122](https://github.com/lapis-lang/lapis-lang/issues/122)). Running the screen belongs with the
  law-checking pass, not here (`overview.md` §12.40).
- **Ratified: application is call-by-value.** Totality removes the classical motive for call-by-name
  (no well-typed argument can diverge), and the two surviving pressures both point to CBV: the cost
  algebra is intensional over evaluated arguments (`cost.ts` —
  `cost(app t u) = cost(t) + cost(u) +
  body(u)`; an unforced argument has no cost), and contract
  firing order must be statable (`demands:` on an unused argument fires at the call site under CBV,
  not "whenever"). Eager data / lazy codata is a _field and generator_ strategy fixed by declaration
  kind — it is not a change to the application rule.

## Symbolic operation names and uniform binary precedence

- Operation names (fold names) can be **symbolic**: `+`, `-`, `*`, `<`, `<=`, `==`, etc. Following
  the Smalltalk binary selector convention. Multi-character, longest match among declared operators.
- **Position discriminates data from operations**: prefix (contiguous, start of token) =
  pattern-matched constructor (data introduction). Infix (between whitespace-delimited tokens,
  operation-application position) = symbolic operation (fold/elimination). The lexer alternates
  between "expecting a token" (prefix — try patterns > identifiers > named constructors) and
  "expecting an operator" (infix — try operators > identifiers for named sends). Whitespace is
  consumed between tokens in both modes.
- **Operation name rules**: symbolic (`+`, `<=`, `<+>`, `<>`, `==`) or named (`add`, `lessThan`). No
  spaces — an operation name is a contiguous sequence of non-whitespace characters. Recognized in
  infix position only. Longest match among declared operators. **Can never be patterns** — they're
  in a different lexical context (expression level, not pattern level). **The character set is
  closed**: `+ - * / < > = ! ? & | , .` (`surface-grammar.md` §2.3). It excludes every core
  delimiter — parentheses, brackets, braces, `:`, `\`, whitespace — because a name that could
  contain a delimiter would collide with the syntax around it, and maximal munch would then swallow
  the delimiters (`(+)` would lex as one name). Angle brackets are inside the set, so `<+>` is a
  legal name; round, square and curly brackets are not.
- **Naming convention**: PascalCase prefix = named constructor. Symbolic prefix (no whitespace) =
  pattern-matched constructor. camelCase infix = named operation. Symbolic infix = symbolic
  operation.
- **A symbolic name IS the operation's name — it is not an alias.** Aliasing (one operation, several
  names) has no surface spelling yet (`overview.md` §12.33), so a prelude row pairing `+` with `add`
  describes two _distinct_ names, not one operation with two spellings.
- **Uniform binary precedence** (Smalltalk model): ALL binary messages have the same precedence.
  Evaluated strictly left-to-right. `1 + 2 * 3` parses as `(1 + 2) * 3 = 9`. Explicit parentheses
  required for mathematical grouping: `1 + (2 * 3) = 7`. NO configurable or hierarchical operator
  precedence. Precedence between message _types_ (unary > binary > keyword) is retained.
- **Escaping in patterns**: special characters (`+ * ? [ ] \`) are escaped with `\` when meant
  literally. E.g., `[0-9]+\+[0-9]+j` for complex numbers — the `\+` is a literal `+` inside the
  token, while the unescaped `+` after `[0-9]` is the quantifier.

## Operation applications in core text carry the `#` sigil

- **Every** operation application in core concrete syntax is `#name(args)` — `#add(a, b)`,
  `#+(a, b)`, `#<+>(a, b)`. One rule, no conditionals: a symbolic name is not a special case.
- **Why a spelling of its own at all.** An operation's name is whatever the surface declared, and
  `lc.md` §2.2 says the named form _is_ "the symbolic identity of a fold". A symbolic name has no
  spelling in a grammar whose name lexeme is identifiers, and `add(a, b)` is ambiguous with variable
  application until the registry says otherwise. The sigil settles both at the lexeme.
- **Why `#` and not a bracket form.** The spelling must be one the _surface cannot produce_, so no
  user declaration can capture core-owned vocabulary. No surface operator character set contains
  `#`, so `#+`/`#add` are outside the surface's name grammar. Bracketed forms fail this test: `(+)`
  becomes spellable the moment `(` and `)` join the operator set, and each candidate bracket (`(`
  `)` `[` `]` `{` `}`) is core syntax, so admitting one overlaps the operator alphabet with the
  delimiter alphabet. This is the same reasoning that spells the core-owned raw-text type `@Token`
  (`lc.md` §2.1), which names `#name` as the precedent.
- **Why uniform rather than "sigil only for symbolic names".** A conditional sigil needs an
  `isSymbolic` test at every text boundary — render, parse, the declaration gate, the dependency
  scan, and the law machinery's obligation interpolation — and each test is a place the two sides
  can disagree. Uniform also buys a parse that does not consult `Ω` to identify the form.
- **The surface's `#` already means this.** The surface uses `#` for a spec record's `aux #name`
  entry and for a law argument's keyword-part reference (`identity: #add`). Both denote an
  operation, so they are the _same_ form as an application rather than a third kind of thing. The
  reference-vs-value distinction is `overview.md` §12.6; what this decision fixes is the _spelling_
  of an application, which the surface had none of before.
- **The registry gate stays a prefix, and it is not what identifies the form.** The sigil identifies
  the form syntactically; the gate still runs before the argument list is parsed, because parsing
  arguments the registry will reject is work the backtracking engine repeats at every enclosing
  alternative — a combinatorial blowup on exactly the nested terms law screening generates
  (`#op(#op(a))`).
- **Round-tripping.** `renderOperationName` and `parseOperationName` (`src/core/ops.ts`) are total
  and mutually inverse, so core text carries no side table, no counter, and no compilation-order
  dependence. A numeric tag would have needed all three, and would make two compilation units mint
  colliding names.

## Operation identity is the carrier and the name

- **`Ω` is keyed by `(owner, name)`, not by name.** The owner is the type whose body declared the
  operation. Two types may each carry an `add`; within one owner a name is still unique. This is
  forced by the declaration form — a `fold` is written inside a `data` body, so it is an operation
  _over that type_ by construction — and it is what lets `prelude.md` hold `add` on two carriers at
  once.
- **The carrier is always the first parameter.** `def(T, op)` begins `λe:T.`, and an `in:` argument
  is curried after it, so `σ₁ = T` in every entry. This is the fact the whole call-site rule rests
  on, and it is why no signature needs an extra owner field: the owner is recoverable from the
  parameter list it already has.
- **The receiver selects the owner; nothing else does.** `(T, op)(t₁, …, tₙ)` names its owner by
  supplying `t₁`, so `T-Op` reads the lookup key off an argument it already types (`lc.md` §5.8). No
  qualifier is added to the term grammar and none is added to the surface.
- **An observation's carrier is likewise the receiver's type, and that is what makes a shared
  observer name harmless.** `e.oₖ` names its carrier by being an observation of `e`, so `T-Obs`
  reads `oₖ` out of the observer list of `e`'s own type (`lc.md` §5.3). Two unrelated codata types
  declaring one observer name are therefore in no conflict: each observation says which it means by
  what it observes. A name-keyed index consulted before the scrutinee is what made such an
  observation ill-typed in every registration order, and the conclusion has to make the same choice
  as the premise or it types the observation against the wrong carrier.
- **A narrowed observer is read from the scrutinee's own declaration, not by most-specific typing.**
  Because `S-Codata-Depth` is contravariant, a child that narrows an inherited observer's type is
  the **subtype** of its base, so "the most specific carrier the scrutinee inhabits" answers with
  the child's type for a value the base types. The scrutinee's own declaration is the only reading
  that gives each carrier what it declares. The most-specific question survives only in one place,
  and inverted: when the scrutinee declares nothing, the carrier is whatever its `allObservers` walk
  reaches, which the inhabitants make decidable without an ordering rule.
- **A continuation observer's result is the scrutinee's type.** `Gₖ(T)[α := T]` at a continuation
  position is `T` itself, so an inherited `next: Self` observed on a child is the child. Returning
  the declaring carrier instead would make the recursive position collapse outwards.
- **There is no `Type operation` form.** A type name is not a value, so `Int double` is not a
  qualified reference — it is a meaningless expression, and resolution rejects it as
  `unknown-constructor`. An operation is reachable only through an instance of its carrier
  (`12 double`, `xs size`, `b not`). In particular there is no `Type#name` / `Type.name` spelling:
  `#` is deliberately outside every surface operator set (above) and `.` is core syntax.
- **`OpRef.qualifier` is therefore not missing a wire.** The field exists in the surface AST for a
  spelling the grammar does not have and the language does not want. Its staying unset is the
  correct state, not an unfinished path.
- **Constructor position is the opposite case, and its qualifier now rides the term.** A
  construction's qualifier is not a qualifier on a _value_ — it names the type that owns the
  constructor, and the surface writes it precisely when a bare name is ambiguous
  (`surface-grammar.md` §2.8). Unlike an operation, a constructor has no receiver to select its
  owner, so "the receiver selects" has no analogue: the owner must be in the term. The core
  therefore spells a qualified construction `#T Cₖ(t₁, …, tₙ)` (`lc.md` §2.2), and `T-Variant` is
  applied at that `T` (`lc.md` §5.1). The **bare** form stays, and stays name-gated — core text that
  knows only the constructor's name still parses, and the surface's `ambiguous-constructor` rule is
  what makes a bare surface name unique. Do not close the collision question by making a colliding
  bare name fatal: that would delete the qualified form `surface-grammar.md` §2.8 requires rather
  than implement it (overview §12.81; the collision policy itself is #161's).
- **The qualifier's type is also the field order's authority.** A construction's arguments are
  emitted in **declaration** order, and "declaration" now means the named type's — not any in-scope
  declarer's. Reading the order from a different type than the carrier is what let a transposition
  through even after the carrier was carried: with `A = Wrap(x, y)` and `B = Wrap(y, x)` both in
  scope, `A Wrap y: … x: …` produced the value in `B`'s slot order. There is one authority for both
  halves, and it is the type the author wrote.
- **Elaboration names the carrier in every construction it emits.** The core's bare form resolves a
  constructor by name alone, so the carrier it picks is whichever registered last — which is the
  fold's own carrier only when that type happens to be declared last. Since a construction inside an
  arm or a transform always _has_ a carrier in scope, emitting the bare spelling discards an answer
  the emitter already holds. The owner is therefore decided, not deferred: the written qualifier
  when there is one; otherwise the declaring type whose body is emitting the construction (a fold's
  carrier, or a map's result carrier); otherwise the single declarer. When none of those names the
  variant, the emission is **rejected** rather than guessed — a bare spelling would let declaration
  order answer a question the program left open, and the remedy is the qualifier the author can
  write (`List Nil`). Uniformity is also why the rule is unconditional: one spelling leaves no
  second path a reader has to reason about, and it retires elaboration's use of the core's
  name-keyed fallback entirely. The bare form stays in `lc.md` for hand-written terms and fixtures
  (overview §12.78, §12.94).
- **A carrier's values are constructed through the same rule that emits them.** The law machinery
  samples a carrier's inhabitants by evaluating constructor text, so a sample names the carrier it
  samples: a bare sample source is the same discarding move in a second place, and with two carriers
  declaring one variant name it returns the _other_ carrier's value, which the exhaustion sweep then
  reports as a hole in a legitimate law (overview §12.93).- **A `map`'s result type answers both
  halves of a rebuild, and it must be a data type.** A map copies structure onto its `out:`, so the
  emitted term names that type **and** places the arguments in its variant's declaration order — one
  authority for the carrier and the slot, exactly as for a construction the author wrote. Reading
  the order from the declaring variant instead put each argument in the other type's slot whenever
  the two declared their fields differently (overview §12.96). Because a rebuild needs variants to
  copy, `out:` must name a data type: `Any`, `Nothing`, and `Family` have none, and substituting the
  declaring type for one of them emitted a term of a type the declaration never named — which `Ω`
  then accepted, since `T <: Any` (overview §12.95).
- **A construction belongs to the type whose value it produces, not to the body it is written in.**
  Three positions, three answers: a fold arm's construction is the fold's carrier's, a `map`
  transform's construction is the **field's declared type's** (a transform produces one field's
  value), and a rebuild the map emits is the **result** type's. `RenderCtx` therefore carries the
  body's carrier and, separately, the type constructions in that body belong to — one field could
  not answer both without attributing a transform's value to a type the field cannot hold.- **A
  term-level representation that names its carrier must keep the name.** The core's construction
  carries its type in the term (`lc.md` §2.2), so any representation that holds a construction holds
  the type too. The derivation fragment's node keeps the carrier's name for two reasons that are the
  same reason: `renderTerm` is what produces the text a reader — an obligation key, an open-case
  report, a round-trip probe — sees, and `termEquals` is how the rewrite moves compare obligations.
  A node that dropped the name would render the bare spelling, which re-parses to whichever type the
  registry's index holds, and would equate two constructions whose sources named different types.
  Neither is observable in the fragment's own output today, which is exactly why it has to be
  stated: a representation whose loss is invisible until a reader appears is a latent wrong answer
  (overview §12.82).
- **Duplicate versus shadowing.** Uniqueness is scoped to the owner: two owners may share a name,
  one owner may not declare it twice. Bare use inside a `data T` body resolves lexically — `T`'s own
  binding, else a unique match in `Ω`, else ambiguous-with-candidates — the same rule constructors
  use. A name two types share **by inheritance** (`IntList <: List` both declaring `Cons`) is a
  distinct question, owned by `#86`: `overview.md` §2.4 already says a lookup on a child "first
  checks what `Point3` declares, then delegates to `Point2`", and that delegation rule is not
  settled here.
- **The variant index holds every declarer, and a bare name is answered only for one lineage.** A
  name has more than one declaring carrier for two reasons, and the index has to represent both: a
  comb child inherits a parent's variant (`allVariants` walks the chain, so the variant belongs to
  both), and two unrelated carriers can pick the same name. One `Map<string, DataType>` could
  represent neither — the second registrant replaced the first, so the collision was not merely
  mis-answered, it was unrepresentable (overview §12.78). The index is therefore name → carriers in
  registration order, and the bare-name question is answered in two steps: from the carriers that
  **declare** the name (a base variant its children merely inherit is declared once, so they add no
  ambiguity), then, among those, by the most specific — a child that re-declares an inherited
  variant narrows it and owns it. Registration order is deliberately not consulted for the answer;
  that is the property the pattern index had to add a lineage test to get, and doing it in the
  lookup keeps the rule in one place. There is no public plural accessor: the only askers would be a
  diagnostic and a test, and neither exists yet (overview §12.120).
- **The observer index has the same rule, and the rule alone is not enough for an observation.** The
  storage is identical — name → carriers in registration order, answered by declaring carriers first
  and then the most specific — and both indexes share one `declaringPool`/`lineageCarrier`
  implementation, so the two cannot drift. What differs is the remedy available to a caller: a bare
  construction can name its carrier when a name is ambiguous (`#T Cₖ(…)`), while `e.oₖ` has no
  qualified form. So refusing an ambiguous observer name would make a legal observation unspellable
  rather than merely require a qualifier. `T-Obs` already has `Γ ⊢ e : T`, which is the answer — the
  receiver selects its carrier, the rule `Ω` uses — but the implementation reads the index before
  the scrutinee, and that premise change is tracked separately (overview §12.78, #221).
- **A law's term argument is emitted like any other construction — or not installed.** A law's term
  is rendered in the declaring type's scope with the operation's carrier standing in for case 2 (a
  fold's carrier), because it belongs to no arm and so has nothing finer to narrow the answer. Every
  other case applies unchanged: a name several unrelated types declare, none of them that carrier,
  has no answer, and the claim is reported as `not-well-formed` — the same reason a fold arm's
  unnamed construction gets, because it is the same defect — with nothing entering `E`. The
  alternative is an axiom about a value whose identity the core would resolve by declaration order.
  The operation itself still installs, mirroring `invalid-law` (surface-grammar §2.8).
- **The law machinery is a consumer, not a bystander.** A law names its target operation, so a law
  on a name two carriers declare has to name which one it constrains. Until the surface can spell
  that (`properties:` is unimplemented — finding §12.35), the core resolves a law's target by
  `unique`: it accepts the entry only when exactly one carrier declares the name, and otherwise
  declines. Declining is deliberate — screening against whichever entry came first would silently
  constrain the wrong operation — and it means a law over an ambiguous name is currently not
  expressible rather than silently mis-scoped.
- **The owner is a type identity, and today that identity is the name.** That is sufficient for one
  compilation unit and **not obviously sufficient for modules**, which the design already commits
  to: a module is a function from dependencies to exports, so `module Lists (T: Type)` instantiated
  as `Lists Num` and `Lists String` produces two _independent_ types that share a name
  (`overview.md` §5.3, §12.24). Measured: two distinct `DataType` objects named `List` are `equals`,
  because `DataType.equals` compares names, so they collapse to one key. Two observations to settle
  when the module system lands — neither decided here:
  - `VariantVal` carries its `DataType` **by reference**, so a _value_ already distinguishes two
    instances; `TokenVal` carries only `dataTypeName`, so a _pattern_ type's instances do not. An
    owner key that must survive module instantiation wants an identity the value kinds can supply,
    which the name cannot.
  - Whether the key becomes instance identity, or stays a name resolved per instantiation, is a
    _scoping_ question rather than a keying one, and belongs with the module system's scope rules.
    What this decision fixes is only that the owner is **a** type identity — so the key has a slot
    for one — not which identity it is.

## A value carries the identity of the type it inhabits, not its name

Values must be able to answer _which type instance_ they belong to, because two instances of one
generic module share a name (`Lists Num` and `Lists String` both export `List`). Without that, an
operation lookup or a variant construction cannot tell them apart, and a name-keyed registry
silently answers with whichever registered last.

- **The rule.** A value carries a reference to the type instance it inhabits. Its `name` is a
  _display_ projection and must not be used for identity. This generalises what `VariantVal` already
  does — it holds its `DataType` object — to every value kind.
- **`TokenVal` is the one that does not, and it can.** It stores `dataTypeName`, and both of its
  introduction routes _already resolve the type instance and then discard it_: the bare atom form
  takes `registry.lookup(name)` (`grammar.ts`, `patternTokenProd`) and the `match("p")` form takes
  `patternTypeName(source)` (`patternMatchProd`), each of which yields the registry's `DataType`.
  Both actions currently pass `resolved.name` across the production boundary.
- **The cost is confined to three places.** `TokenVal`'s constructor (it would take the carrier
  instance, keeping `dataTypeName` as a derived display getter), the two eval actions that forward
  the name today, and law checking's enumerated sample text — which already holds the `DataType` it
  is enumerating (`patternSpaceOf(type, …)`), so it can pass the instance rather than a name.
- **`equals` follows identity, not names.** Today it compares `dataTypeName`; with instances it
  compares the carrier, which is stricter in exactly the case that matters (two module instances)
  and identical everywhere else, since one instance has one name.
- **Why now rather than with the module system.** The change is mechanical today and cross-cutting
  later: every site that constructs a value, and every registry that keys by a value's type, would
  have to be revisited. Making values identity-carrying now means the module system only has to
  decide _scoping_, which is the question that actually belongs to it.
- **What this does not decide.** Whether the registries key by instance or by name remains open
  (above). This decision is only that a _value_ can answer the question, so that choice stays
  available.
- **`DataType.equals` still compares names, and should be aligned when the module system lands.**
  This is deliberate rather than an oversight, but it is the last place where "same name" still
  means "same type", so it is recorded as a follow-up with its constraints:
  - **It does not currently change subtyping.** `isDataTypeSubtype` is family-scoped (see §"Data and
    codata subtyping are family-scoped"), so a pair from two _different_ declarations is unrelated
    whatever its shape, and `S-Refl`'s `equals` is what relates a type to itself. The claim that
    `S-Refl` is "redundant for data types" held only under the structural reading and no longer
    does. Aligning `equals` to identity would therefore narrow the relation for same-named instances
    — exactly the module question below — rather than leaving it alone.
  - **The one place to re-check is the σ-fixpoint.** `fold`'s convergence test is
    `(a, b) => a.equals(b)` (`typing_grammar.ts`), so two same-named instances flowing through one
    fold would stop converging. That is a module-time concern, not a today one.
  - **A family across module instances is itself a question.** If `Lists Num` and `Lists String`
    both export a shape-identical `List`, the two are distinct _instantiations_ of one declaration —
    a family-scoped relation says related if an instantiation is a declaration, unrelated if it is
    not. Whether it is, is the scope decision §12.24 leaves open — do not settle it by changing
    `equals` alone.
  - **`equals` is a display-and-deduplication test, identity is a separate notion.** The follow-up
    should ask whether the two concepts need separate predicates rather than merging them, since
    `equals` is also used for display and deduplication. Under the family-scoped relation `equals`
    is the declaration test the subtype relation agrees with, so the question is narrower than it
    was.
  - **Which verdict is right is settled.** The data subtype relation is family-scoped (a shared
    declaration decides) — `overview.md` §12.79, closed by the decision above.

## Data and codata subtyping are family-scoped

`S-Data-Width`/`S-Data-Depth` (`lc.md` §4.2) and `S-Codata-Width`/`S-Codata-Depth` (§4.3) compare
member sets and carry **no carrier condition**, so the implemented relation is structural. Two
unrelated types with the same shape were mutual subtypes while `equals` called them different — the
same question answered two ways (`overview.md` §12.79).

- **The rule.** Two carriers are related only when they **share a declaration**: they are the same
  declared type, or one is a declared descendant of the other through `<:`. Width and depth then
  apply _within_ that family. `Alpha` and `Beta` with identical shapes are unrelated;
  `Point3 <:
  Point2` is admitted, and width decides the rest.
- **Why family-scoped rather than nominal.** Nominal says "the same declaration", which is this rule
  minus the `<:` chain — and the chain is how the language already teaches data types are related
  (`overview.md` §2.4). Family-scoped is the rule that makes `<:` meaningful instead of redundant;
  nominal would need a second mechanism to admit a declared descendant.
- **Why not structural (make `equals` agree with `isSubtype` instead).** `join` is _defined_ by
  `isSubtype` (`subtyping.ts`: `if (isSubtype(s,t)) return t`), so under a structural relation
  `join` must return one of its operands. A nominal `equals` then makes the lattice's own answer
  fail its own equality test, and `join`/`meet` stay order-dependent (`join(A,B) = B` but
  `join(B,A) = A` for two shape-identical carriers). Structural typing also erases the distinction
  the language is built on: a value carries a reference to the type instance it inhabits
  specifically so two instances of one name stay apart. The structural option is the expensive one,
  not the cheap one.
- **`equals` does not change, and the premise does not restate it.**
  `DataType.equals`/`CodataType.equals` compare names, and `isSubtype` runs `S-Refl` on that test
  **before** dispatching on kind — so "the same type" is already decided before the family premise
  is consulted. `~` is therefore the declared chain alone, and adding an `equals` term to it would
  be a second, unreachable definition of a judgement that already has one. A consequence worth
  stating: the reflexive reading is **unobservable** through the subtype relation, because
  name-equality and instance-identity agree on every pair that reaches the premise (a pair they
  disagree on is admitted earlier). The recorded follow-up in §"A value carries the identity of the
  type it inhabits" — align `equals` to identity — is a **separate** question about module
  instances, not this one, and its constraint "do not settle it by changing `equals` alone" still
  holds.
- **The change is a pure restriction.** `allVariants()`/`allObservers()` already walk the parent
  chain, so a declared child's member set is a superset of its parent's and width already admits
  `child <: parent`; same-declaration pairs are admitted by reflection. Every case the spec wants
  accepted passes today, so the carrier premise can only ever _reject_. The only observable change
  is that unrelated same-shaped carriers stop being mutual subtypes.
- **The positive case is reachable from the surface.** `<:` is parsed and resolved, and elaboration
  passes the declared parent to the builder's `withParent`, so `DataType.parent` is populated for a
  surface declaration and `allVariants()` walks the chain: `data IntList <: List` publishes
  `parent=List` and inherits `Nil`/`Cons` beside its own `Neg`. The chain half of the premise
  therefore holds end to end, not only for types built at the type layer.
- **Codata is included, and must be.** A protocol is the intersection of its members (`lc.md` §2.1:
  `σ ∧ τ` is the protocol-conformance type), so `data`-style `S-Codata-Width` admits any unrelated
  behavior that happens to declare the required observers — for a protocol that is the _feature_. A
  protocol is not a `CodataType`: a `protocol` declaration is a surface AST node whose conformance
  is discharged at elaboration and which has no image in `lc.md`'s type grammar (`elaboration.md`
  §3.7), so including codata forecloses nothing the protocol story needs. Deciding data alone would
  leave the relation nominal for `data` and structural for `behavior`, which is the original defect
  one kind over.
- **The cost, stated.** Unrelated carriers cannot both appear in one expression's join, so a fold
  whose arms disagree across families now infers `Any` and is reported by §"A fold's result type is
  declared or inferred" rather than silently joining. That is the intended outcome — a declared
  `out:` was already required to accept a cross-family arm, and the diagnostic names the arm.
- **What this does not decide.** Whether a module _instantiation_ is a declaration for this purpose
  (`Lists Num`'s `List` vs `Lists String`'s `List`). That is module scope (`overview.md` §12.24) and
  is deferred; both readings are reachable, since an instance boundary is exactly where "one
  declaration" stops being obvious.
- **The open/closed recursion question was a separate defect, and it is now fixed.** Landing this
  decision did not close `#102` (§12.14): the family premise made its third acceptance criterion (an
  unrelated carrier at a closed recursive position) pass by rejecting the pair outright, but its
  positive case still failed. The cause was not a missing `FamilyType` arm — `Family` carries no
  carrier, so the lattice's dispatch cannot resolve it — but `S-Data-Depth`'s field comparison,
  which compared raw field types and so never resolved α at all. `lc.md` §4.2 states the premise as
  `Δ, α <: T' ⊢ Fᵢ(α) <: F'ᵢ(α)`; the depth comparison now resolves each field against the carrier
  the judgment is stated at (`T'`) before comparing, which is what makes a subtype's open `Family`
  field and a supertype's closed recursive field denote the same type. A declared `<:` child is
  therefore a subtype of its parent under covariant field narrowing, and the pair is _mutually_ a
  subtype (each `List` rest is a `BoundedList` rest, and the reverse), which is why `join`/`meet`
  return an operand rather than `Any`/`Nothing`. Two properties of that resolution are load-bearing
  and were decided with it. It is **one-directional**: only a μ-bound field is instantiated at `T'`,
  so a field already naming a concrete carrier keeps that name and an unrelated carrier at a closed
  position is still rejected — instantiating both sides would admit any carrier and invert what
  narrowing means. And it is **coinductive**: `α <: T'` is an assumption, so a nested pair whose
  first member is a carrier already under analysis is discharged rather than re-proved. Without the
  guard, two children of one parent that each narrow `rest` to the other — legal, and the ordinary
  comb-inheritance shape — expand forever; the fix would have replaced a wrong `false` with a stack
  overflow.

## A comb-inheritance parent is resolved inside the build group, in topological order

`<:` relates two declarations, so a child's `DataType` must be constructed with its parent **already
published** — the constructor reads the parent's primed `_allPatternsCache`, which is computed at
the parent's own construction and cannot exist for an unpublished instance. The surface, however,
has no declaration-ordering rule: `data P3 <: P2` may precede `data P2`, and `elaborateProgram`
builds every declaration in **one** `DataType.buildAll` group because a field may name any other
declaration. Passing a published `DataType` as the parent therefore cannot work for the surface's
single group.

- **The parent is a lineage, resolved like a field reference.** `DataTypeBuilder` carries a parent
  _lineage token_ as well as a parent instance; `buildAll` topologically orders its construction so
  every parent is constructed before its child, and each child reads the parent's completed cache
  from the group. This is the same discipline `Field.resolveBuild` already uses for a field that
  names another declaration — one group, one knot, references resolved at publication — extended to
  the one slot that cannot be knotted after construction.
- **A published parent still works, and is still what fixtures use.**
  `DataType.define(name, parent)` keeps accepting a built `DataType`; a builder whose parent is a
  published instance needs no ordering, so hand-built fixtures and the existing subtyping tests are
  unaffected.
- **A cycle is a declaration error, not a crash.** `buildAll` reports a parent cycle rather than
  looping; resolution owns the diagnostic, so the build's failure is the backstop.
- **Why not build in dependency order outside `buildAll`.** Splitting the group would break the
  property the group exists for — that a field may name any other declaration regardless of
  declaration order — for every type that happens to be a parent. One group, ordered internally,
  keeps both facts.

## Fold inheritance is resolved at elaboration, not in the core

`elaboration.md` §9.1 left this open between two options: (a) give the core a method-dispatch
flavour so a handler is found through the delegation chain at run time, or (b) resolve inherited
handlers at **elaboration** time, inlining the delegated body into a static handler list.

- **Decision: (b), elaboration-time resolution.** The core keeps static, variant-keyed dispatch
  (`lc.md` §3.1). A child's fold emits a handler for **every** variant in its lineage: its own arms
  for the variants it declares, and the parent's arm — re-emitted with the child's binders — for
  each inherited variant it does not re-declare. Nothing about `E-Fold` changes.
- **Why not (a).** The core's soundness story is a structural induction over a _finite_ handler list
  keyed by constructor (`T-Fold`, `lc.md` §5.2). A run-time chain walk makes the handler set depend
  on the value's runtime type, so exhaustiveness would stop being a typing premise and become a
  dynamic failure — the class of defect this repository has spent v0.4.0 removing. Option (b) keeps
  totality a static property and needs no core change at all.
- **Why the "large code" objection does not bind.** §9.1 worried that inlining produces large terms.
  The duplication is one handler per inherited variant, and a handler is already emitted once per
  fold; the growth is linear in the ancestor count, which data declarations bound to a single chain.
  Correctness-of-proof beats a constant factor here, and the elaboration is text the core re-parses
  regardless.
- **Substitution is the trap, and it is why this is not a merge of arm lists.** The parent's arm was
  written against the parent's carrier: a `Family` field there means "a Parent", `Self` there means
  `Parent`. Re-emitting it under the child must rebind both to the child — otherwise a recursive
  field arrives as the wrong type and the definition fails its own signature check. The _binder
  names_ stay the parent's (they are the parent author's, and an arm body reads them), while the
  _types_ become the child's.
- **An override is by variant name.** A child arm naming an inherited variant replaces the parent's
  for that variant outright (`surface-syntax.md` §4.1, "The child may also override an inherited arm
  outright"). It is not an extension of the parent's body: there is no `super`.
- **What is not inherited.** A child fold whose name matches no ancestor fold stands alone and must
  be exhaustive on its own — a same-named parent fold is what supplies handlers, not the ancestry
  itself. A fold on a type whose ancestor declares a fold of another name is unaffected.

## A wildcard arm is expanded at elaboration

`overview.md` §12.46 left the wildcard arm open: `resolve.ts` rejected `_` with "has no core
counterpart yet — name each variant, or wait for comb inheritance". Comb inheritance is now the
answer, and the semantics the prototype worked out are adopted as written.

- **`_` is a fallback, and expansion belongs to elaboration.** It covers every variant the fold's
  named arms do not, sharing one body. The core's `fold` has no open-wildcard handler, so the
  elaboration emits one named handler per uncovered variant — the only place that has the fold's
  variant set in hand. Expanding per arm instead would give every fold the same meaning whatever
  variants it has.
- **A variant covered by any named arm keeps that arm — including an inherited one.** A wildcard is
  a fallback, so it never shadows a handler a parent supplies; otherwise adding `_` to a child would
  silently change what an inherited variant computes. Precedence, per variant: the child's own arm,
  then each ancestor's (nearest first), then `_`.
- **`_` binds nothing.** It matches variants with different field lists, so it has no fields to
  destructure; a head that names one is `arity-mismatch`, because the name would promise a value
  nothing supplies.
- **Coverage is static, not dynamic.** The prototype resolved `_` at use time (a missing variant
  threw). Here the expansion is part of elaboration, so `T-Fold`'s exhaustiveness premise still
  holds statically and a `_`-bearing fold can never be stuck at run time. This is the same reasoning
  that chose elaboration-time fold inheritance (above).
- **Two wildcards are not a duplicate arm.** Neither names a variant, so the duplicate-arm rule (a
  dispatch table keyed by constructor) does not apply; the second simply covers nothing the first
  does not.

## A data field's type is the recursive position, and the other two spellings are rejected

`overview.md` §12.109 and §12.110 recorded the same defect twice, from opposite directions: a
variant field typed `Self`, and one typed with the enclosing declaration's own name. Both resolve
and elaborate today, both denote the **carrier**, and both leave a declaration that reads as
recursive while its folds cannot recurse at all. Resolution now rejects both as `invalid-field-type`
and names `Family`.

- **The two spellings are one behaviour, so they are one rule.** `elaborateType` maps `Family` to
  the symbolic `FamilyType` and maps `Self` and the carrier's name to the _same_ `handleFor(owner)`
  handle. A check covering only `Self` would leave the identical trap in the other spelling, and the
  two are indistinguishable once elaborated — which is why neither can be allowed to mean "the
  recursive field" by accident.
- **Rejection, not a warning or a rewrite.** Elaborating `Self` to `Family` would be friendlier and
  is what a newcomer probably meant, but it would hide the mistaken model rather than correct it,
  and it would contradict `prelude.md` §3 ("No scope makes it the recursive field") and
  `surface-grammar.md` §2.5 ("refused in a signature") — both of which already state the rule. A
  warning was the third option and the weakest: the language has one diagnostic channel and no
  warnings, and the declaration is unusable either way, so the author's only real choice is which
  spelling to write.
- **The rule is scoped to the declaring type.** Mutual recursion is load-bearing and has no other
  spelling: `data A` with a `b: B` field and `data B` with an `a: A` field is a legal inductive
  family, because a declaration is read bottom-up and each type's base case is built first. `Family`
  cannot express it — it is each type's _own_ μ-bound — so a field naming a different declaration
  stays legal. The premise is therefore "a field may not name the type it is declared in", not "a
  field may not name a declared type".
- **The failure this prevents is remote, which is why the field is the place to report it.** Nothing
  goes wrong in the declaration. It goes wrong in the first fold over the type, as a
  whole-definition `not-well-formed` or `self-reference` that names neither the field nor the
  declaration — the diagnostic class this repository has spent `v0.4.0` removing.

## Elaboration has a verdict

Elaboration is not a text emitter that leaves correctness to a later stage. `elaborateProgram`
returns a verdict: `ok`, a per-operation `errors` list, and an `Ω` holding **only** the operations
that passed. The checks are the core's own (`LCTypeCheck.opWellFormedness`, through
`OpRegistry.declare`), so the verdict and the `Ω` entry are one judgement — a second implementation
of "is this well formed" is the defect, not the fix.

- **Per-operation, not per-program.** A declaration that fails is absent from `Ω` and named in
  `errors`; its siblings still elaborate and install. This mirrors resolution's `ok` + `errors`
  shape, and it matters because a program's declarations are independent by design (no ordering
  rule).
- **`not-well-formed` covers everything `declare` rejects.** The signature comes from the spec
  (`in:` value, `out:` result) and the definition from the arms, so an `in:` that names something
  other than what the emitted lambda takes is the same failure as a mismatched result type; one
  reason, because `Ω` requires agreement component-wise. It also covers a recursive body, whose
  self-reference `Ω`'s acyclicity rule forbids. Reporting recursion as an elaboration failure is
  honest — the operation genuinely cannot be installed — but it is not the language's answer for
  recursion; that is a separate decision.
- **A fold's arity is one or two, and `in:` is the second argument.** The carrier is always the
  first parameter (the arms destructure the declaring type's variants), and at most one `in:`
  follows it (`surface-syntax.md` §2.3). The emitter writes one annotated lambda per declared
  parameter, and an arm head's binding beyond the variant's field count _names_ that lambda — it is
  not a handler binding, because the core supplies values for the variant's fields only. The
  resolver enforces the count exactly.
- **An arm head's binders are author-chosen names, written with a `:` marker.** `M :a :b -> …` binds
  the variant's two fields to `a` and `b`; position alone ties a binder to its field, and the
  emitter builds the handler from the same binders the typing read, so no rule can disagree about
  which slot a name denotes. A head may therefore rename (`M :x :y`) or reorder (`M :b :a`) its
  binders — both are legal and compute what they say, which is why `field-name-mismatch` no longer
  exists. The marker is what keeps this honest: a binder is an act of naming by the author, so it
  makes no claim about the declaration's spelling. A construction's selector is the opposite case:
  it names each slot (`x: … y: …`), so it is compared as a set and a reorder denotes the same value
  (`surface-grammar.md` §2.8). A **clause head** joins the construction side: its slots are the
  machinery's names, so they are bare and compared as a **set** — `ensures self result old` is the
  same clause as `ensures self old result`.
- **A recursion scheme's read is rejected outside the scheme that gives it a subject.** `old f`,
  `prev f` and `aux d` each read a value the fold's own machinery produces — the raw pre-fold
  sub-node, the prior results, the companion fold's result — so a fold declaring none of `<para>`,
  `<histo>`, `<aux: …>` has nothing for the read to denote, and it is `unknown-operation` naming the
  scheme the fold would have to declare. The alternative is to accept the read and let elaboration
  fail later, which reports a mistake in the declaration at a word in the body. The operand is
  resolved too, and its subject differs by read: `old`/`prev` take a **binder in scope**, because an
  arm head's names are the author's and need not match the fields' spelling, while `aux` takes a
  **declared operation on the declaring type**, because the companion fold is named rather than
  bound and `elaboration.md` §4.3 requires it on the same carrier. A clause body is the one
  exception, and only for `old`: there it is a slot its head binds, not a read (`surface-grammar.md`
  §4.5), so it is judged with the clause's own names. `prev` and `aux` stay reads inside a clause,
  since a clause body runs within the operation.
- **`_` is a token, and it has one meaning per position.** It is a **discard** as a binding in an
  arm head: the binding names nothing, so nothing can read it and the emitter spells the slot —
  preferring the field's declared name, but falling back along a suffixed chain when that name is
  already bound in the same handler, because a repeated binder in a positional list silently makes
  the body read the other slot (`surface-grammar.md` §4.1). It is the **wildcard arm** as a head by
  itself (`_ -> …`), which is exhaustiveness over an open variant set and is reported until comb
  inheritance gives it a semantics. Everywhere else it is **reserved** — it is no identifier, so a
  field, operation, spec key, or clause binding cannot be named `_`, and no production admits it in
  term position (writing `x + _` or `Point x: 3 y: _` is a parse failure). A discard can therefore
  never collide with a _declaration_; the collision it can have is with the author's own binders,
  which is why the fallback is hygienic rather than read off the declaration. The meaning `_` is
  held for in term position is partial application, and whatever spelling that decision picks either
  adopts this token or leaves it unused; a reservation is not a promise that the token will be
  spent.
- **The one non-field binding is `in`.** A fold's extra argument has no declaration to agree with,
  so the language fixes its name: `in`, matching the spec record's key and the name a protocol
  default body uses — the same word in all three positions. The emitter must translate it when
  writing a core binder, because the core reserves `in` (`LC_RESERVED_WORDS`) for its `let … in`
  delimiter; that half is `overview.md` §12.63 and #142.
- **Parameter types are compared by mutual subtyping.** A parameter _is_ the declared type, not
  merely compatible with it: one-way contravariance would admit `Any → τ` against a declared
  `N → τ`, leaving the signature and the definition describing different operations. A
  function-typed _result_ is legal and is the one case where the definition has more lambdas than
  the declared arity; there the residue must equal the declared result, since that is what callers
  are promised.
- **A clause-bearing operation is reported, not silently accepted — and still installed.** No
  contract clause elaborates: `demands:`/`ensures:`/`invariant:`/`rescue:` are specified
  (`elaboration.md` §5) and implemented nowhere, so a clause-bearing declaration reports
  `unevaluated-contract`. The distinction that makes the reason necessary is **inert vs. vacuous**:
  a clause whose body is a genuine always-true predicate (`self | True`) is _vacuous_, and one whose
  body is `Zero` is neither true nor false because nothing evaluates it at all. Both elaborate to
  byte-identical terms today, so accepting a clause would be accepting a claim the language never
  checks. The operation stays in `operations` and in `Ω` all the same: withholding it would make
  every later body that calls it fail as an undeclared operation, blaming the wrong declaration. The
  work is the contracts stage, `prelude.md` §5.1.
- **`Ω` membership and the verdict come apart for exactly one reason.** "An `Ω` holding only the
  operations that passed" is the general invariant, and `unevaluated-contract` is its single
  exception: `ok` is `errors.length === 0`, so a clause-bearing operation is in `Ω` while the
  program's verdict is false. The two answers are not in conflict — the operation is well formed
  (`Ω`) and the clause is not honoured (`ok`) — but a caller that reads `ok` as "every `Ω` entry
  passed" is now wrong, and this is the only reason for which that is so.

## A contract clause is case-arm shaped, and its block is bounded

Five decisions, made together because they are one form. Each removes a reading the language cannot
mean rather than adding a rule to remember.

- **A clause is `keyword names -> expression` — the arm's own arrow.** A clause and a case arm read
  alike, which is what they are: a head, an arrow, a body. The separator matters because `|` is the
  OR operator (`surface-grammar.md` §2.3): a clause written `demands: self | self size | self isNil`
  would carry a structural `|` and an operator `|` on one line with nothing telling them apart.
  Using the arrow leaves `|` with one meaning everywhere.
- **`->` is not an operation name** (`surface-grammar.md` §2.3). It is the separator in two
  productions, so a symbolic operation spelled the same way could not be told from one. `-`, `>`,
  `<-` and `<->` are all legal, because the exclusion is that one sequence rather than either
  character.
- **Clauses come first, as one block, separated from the arms by a gap.** A clause set describes the
  operation, so it may not sit between two arms: `Empty -> … / ensures … / Push -> …` reads as
  though the postcondition governed the second arm, and nothing in the semantics would agree. The
  gap — at least one blank or comment-only line — is what makes the block visibly one block. That is
  a layout rule doing the work a comment could only ask for.
- **The clause set is `demands`, `ensures`, `rescue` — `invariant` is not an operation clause.** An
  invariant describes the _instance_: "a `Stack` never has negative size" holds of the type, not of
  one operation, so it is declared once and checked around every operation (`elaboration.md` §5.4).
  A clause belongs to the operation it sits in, so an invariant there would have to be restated per
  operation and the copies would drift. Both reference points agree: `decorator-contracts` places
  `@invariant` on the class and asserts `context.kind === 'class'`, while `@demands`/`@ensures`/
  `@rescue` are feature-level, and §5.4's own example writes the invariant inside the variant
  declaration rather than in a `fold` body.
- **Their order is fixed: `demands`, `rescue`, `ensures`; a kind may repeat.** The order is
  `elaboration.md` §5.5's firing order, so the block reads as the operation's execution trace — the
  one reason to impose an order at all. **Repeats conjoin rather than conflict**: several `demands`
  are clauses of ONE precondition and every one must hold, which is what Design by Contract says an
  assertion built from several clauses is. So for those two the rule constrains where a clause goes,
  never how many may declare it; `rescue` is the exception, stated below.

`demands`/`ensures`/`rescue` are consequently **keywords**, and the reservation is now a decision
rather than a necessity. Its original ground was `map`: a transform was `ident param -> expr` and a
clause is `clauseKind names -> expr`, so the two productions accepted byte-identical token sequences
(`demands self -> f`) whenever `demands` were a legal `ident`, and no lookahead could separate them
— the distinction was the entire sequence, so preferring one reading would silently reinterpret a
transform named `demands` as a clause. **The binder marker removed that ground:** a transform's
second token is `:`, so `demands :self -> f` (a transform over a field named `demands`) and
`demands self -> f` (a clause) are different sequences. The names stay reserved because a clause
should be recognizable at its first token, and because releasing them would let a
field/operation/`map` be called `demands` while `fold` stays reserved — a distinction with no
principle. The cost is unchanged: a field, operation, or declaration may not be called `demands`,
exactly as none may be called `fold`.

**`rescue` is one handler, not a repeatable claim.** `demands` and `ensures` state a claim, and
Design by Contract composes several clauses of one claim with `and`, so a repeat there is a
narrowing. A rescue is a handler: `elaboration.md` §5.3 elaborates exactly one — the `Error` branch
of a single `case` applying `rescue_handler(self, err, args, retry_fn)` — so a second has no place
to occupy and would be discarded. Alternatives belong inside the one handler, which is where
`retry_fn` and its counter already are. `duplicate-rescue`, enforced at resolution rather than
deferred to the contracts stage: a rejection is the only outcome that cannot be mistaken for a
working declaration.

## `@` is a namespace, and every machinery value wears it

A head has to answer one question about each name it introduces — **is this a binder, or a send?** —
and the marker answers it. The next question is who owns the name, and that is a **namespace**, not
a courtesy.

`@` names the machine's namespace: `@self`, `@in`, `@old`, `@result`, `@err`, `@retry`, and the
reads `@old f` / `@prev f` / `@aux d`. A bare `self`, `in`, `old`, `prev` or `aux` is an ordinary
identifier the program owns. The two never collide, which is the point: a variant may have a field
called `in` while the fold still has an `in:` argument, and
`ensures @self @old @result -> @old size` reads the snapshot without the reader having to work out
which `old` is meant.

**The five words are therefore not reserved, and that was the defect.** Reserving a word so a body
could read it also took it from every field, operation, arm binder and declaration, so
`data Foo / Bar in: Any` did not parse. Nothing needed that: a machine value is spelled `@name`,
which no user name can be.

**Why the read is marked rather than bare.** `old`, `prev` and `aux` are identifiers now, so an
unmarked `old f` is a bare reference followed by a name — already a unary send. Admitting a read as
well gives those tokens two derivations meaning different things, and the forest doubles for every
read even when both readings agree. A marker is the only thing that separates them, and it is what
the prototype's `this.value` was working around: its own design doc says the `old
field` form exists
so `self`/`this` back-references are unnecessary.

**A read is declared where it is used.** A fold declaring `<para>` makes `@old` _available_; the arm
that reads it writes `@old` in its head, so a reader sees the body's whole scope in one line instead
of scanning the spec record. An arm whose variant has no recursive field declares nothing. That is
the rule a clause head already followed, applied to the other head kind.

**Rejected: `:<name>` as the marker.** `<` and `>` are symbolic-operator characters, so `:<self>`
reads as `:` plus an operator `<`, and `a :< b` already parses as a comparison. `@` is unused, is
not an operator character, and is not an identifier start, so a leading `@` has exactly one possible
reading.

**Rejected: a `@name` binder in an arm head for a raw sub-node** (`Node :l @l_raw`). It would give a
meta-binding an author-chosen name, contradicting the rule that a slot's label is the machinery's —
and a bare `@old` beside `@old f` is the same token sequence, which is the ambiguity the marker
exists to remove.

---

## Every head marks its binders, and a clause head is no exception

One juxtaposition, two meanings: `... foo bar -> foo bar ...`. Left of `->` the names are a
**positional binder list**; right of it, the same tokens are a **send**. Nothing in the bare
spelling says which. `#194` resolved it the way Smalltalk does, with a marker — `M :a :b -> a b` —
and applied it to every head that binds author-chosen names: fold arms, unfold arms, map transforms.

**It exempted clause heads, and that exemption was the defect.** The stated reason was that a
clause's slots are machinery-supplied names the author only reads, so "they carry no marker"
(`surface-grammar.md` §2.2.1). That answers the wrong question. A head's spelling has to say **that
a name is a binder rather than a send**; _who chose the name_ is a secondary fact about the binding,
and it is not what disambiguates the arrow. A clause head needs the first answer exactly as much as
an arm head: `ensures self old result -> old` is only readable as a head because the reader knows
that everything left of `->` is bound.

**The decision: `clauseSlot ::= ":" name | "_"`, and `clauseSlots` is `bindings()`.** The four head
kinds now share one production. `ensures :self :old :result -> …` reads as a head for the reason
`M :a :b -> …` does.

**What that fixed, and it is why the exemption could not be patched locally.** `old` is both a
machinery name and a keyword beginning the paramorphism read, so a bare `old` slot collided with
`old f` in one position:

- The slot had **no spelling** — bare `old` was NO PARSE, because `referenceProd` derives only the
  prefixed form, so the one slot a clause head could not read was `old`.
- The nearest spelling was worse: `old nosuch` in a clause resolved `ok` with no `<para>` declared
  and an operand out of scope, because resolution exempted `old` in a clause from **both** premises
  a read requires, while the identical spelling in an arm body was `unknown-operation`.

Marking is what makes both halves fall out. `:old` **binds the name**, so `old size` in the body is
a send to the snapshot — which is what `elaboration.md` §5.2's application to `(old, result, val)`
requires and what the corpus writes (`result size = old size - 1`). The prefixed read is simply not
derivable where the bare form is, because one position cannot carry two readings that mean different
things. The exemption is gone, so a prefixed read anywhere is judged by its two premises.

- **Cost, stated: a clause body cannot write `old f`.** `prev` and `aux` keep their meaning there,
  so the loss is `old` alone — and it is the cheaper loss, since the alternative leaves the corpus's
  flagship postcondition unsayable (the six sites that teach it declare no `<para>`).
- **Rejected: leave the head bare and give the slot a position-scoped reading.** This is what an
  earlier draft of #197 implemented: `referenceProd` derived a bare `old` only inside a clause. It
  works, but it is a grammar special case for exactly one slot, and its symmetry is accidental —
  `result`/`err`/`retry` were readable only because they are not keywords, which is a fact about
  their spelling rather than about the language.
- **Rejected: rename the slot** (`before`, `snapshot`, …). It buys nothing — the send behaves
  identically — and it makes every corpus site wrong to no purpose.
- **Rejected: drop `old` from `CLAUSE_SLOTS`.** It makes `ensures` unable to state the one property
  the docs use to motivate `ensures`, and contradicts §5.2.

- **A clause head may take a machinery name; an arm head may not.** `ensures :self :old :result` is
  legal and `Cons :h :old` is `reserved-binding-name`. The names are not the same kind of thing: a
  clause slot's name identifies _which argument the machinery passes_, so `old` there is the
  argument's own name, and the marker says only "binder, not send". An arm binder is the author's,
  read only inside its own arm, so a machinery name there would shadow the read for that arm.
  Sharing `bindings()` gives the two heads one _production_, not one _verdict_; §4.2 owns the arm's
  rule and §4.5 owns the clause's.

**A note for the next head kind.** The question to ask is never "did the author choose this name?"
but "is this position a binder list?" Every production left of `->` is, so every one marks.

## A merge composes today, and fuses next: the optimizer is wanted

`merge` declares no body because it has no semantics of its own: its stages are the whole
declaration, applied in the order written, so the first consumes the receiver and each later stage
consumes its predecessor's result. **Composition is what the declaration says**, and the core
already checks it — each application has to type at the previous stage's result, so a pipeline whose
stages disagree is rejected by `T-Op` rather than by a rule invented for `merge`.

Three consequences worth recording, because each is a place a reader could assume otherwise:

- **Every stage traverses, so the intermediate structures are built.** Deforestation is the
  optimisation `elaboration.md` §4.5 specifies, it is not implemented, and it stays #128's subject.
  `overview.md` §3.3 and `users/rationale.md` §5 promise "one pass"; a program does not get one from
  this construct.
- **The name's case is the spelling, and it follows from the first stage.** A merge beginning with
  an `unfold` takes a seed, so it is a static construction and is PascalCase; anything else is
  reached through an instance and is camelCase. That is why the case is checked rather than
  conventional — it is a reader's only signal for how the operation is reached.
- **A composition has at most one `fold`, with no Horner exception.** The prototype collapses
  adjacent Horner-fusable pairs first so a `distributive:` claim does not trip its own check, but a
  Horner claim needs a **binary** inner fold and the outer one is consumed as the pair's second
  stage — so the emitted composition would take an arity the declaration does not have. A merge
  consumes the structure once. #128 owns both the fusion and whatever the pair is meant to mean.

A **scan** is the one composition whose traversal is decided and whose _result_ is not: it yields
the fold's answer at every subterm, which is a sequence, and the calculus has no array type. The
declaration parses and resolves, and elaboration reports what is missing rather than installing a
term that means something else. Naming the carrier is the decision that unblocks it.

**Deforestation is wanted, and composition is not its substitute.** The seven rules `elaboration.md`
§4.5 specifies are therefore acceptance criteria rather than a question, which closes the
"pairing-only" reading: a validated law licensing a _named composition_ is where the implementation
is, not where it stops. Two things follow, and they are worth separating because only the first is
settled:

- **Three of the seven rewrite pipeline _structure_** — map-map, inverse elimination, involutory
  cancellation. They need no claim about a handler's body, only the pipeline's shape, so nothing
  blocks them but a spelling to write against.
- **Horner fusion needs a handler to be inspectable**, and a handler is reachable today only by
  running it. So "an optimizer is wanted" and "single-traversal fusion is reachable" are separate
  claims, and the second is an open language-design question this construct does not answer.

**Every rule reduces to a cost assertion, and `cost.ts` already exists to make it.** A rewrite that
leaves a fused pair costing `2·O(n)` has not done what its rule describes, and nothing in the suite
would notice — which is how seven unimplemented rules survived a green suite. The cost check belongs
with the first rule, not the seventh.

## A law is a spec key, not a nested list

`properties:` was the one construct in the surface with **no working spelling**. `elaboration.md`
§6.1 taught `properties: (associative, commutative, identity: e)`, and the grammar admitted that
text only as an ordinary parenthesised **expression** — a `paren` over an `opRef` for one claim, a
`binop ","` for two. Neither is read by any pass, so the declaration elaborated to the same term as
one with no laws at all. Everything else about the form failed outright: `(a, b)` needs a space on
both sides of the comma, `(identity: Zero)` has no production, and the corpus's own flagship
declaration did not parse.

**The decision: a law is a claim key in the spec record.** There is no `properties` key and no law
list inside one:

```lapis
fold add <in: Self, out: Self, associative, commutative, identity: Zero>
fold multiply <in: Self, out: Self, distributive: #add>
```

This deletes the construct rather than relocating it, and it was the smallest possible change
because **the grammar already worked this way**. `specEntryProd` dispatches on the key and an
unrecognised key falls through to an expression, so all of the above already parses; what was
missing was a pass that reads the keys and a rule that closes the set. Measured on the eight kinds,
the three `SpecEntry` shapes are exactly the three law shapes: a flag (`flag`) for `associative`,
`commutative`, `idempotent`, `involutory`; a term (`expr`) for `identity` and `absorbing`; an
operation (`ref`) for `distributive` and `inverse`. So a law set needs no AST node of its own.

**Rejected: a delimiter that marks the list.** `properties: (…)` cannot be repaired — a parenthesis
is grouping in this language, so `(commutative)` is an expression by the language's own rule, and
keeping it would give one token two readings. Square brackets would work and are **pure sugar**: a
fence-by-fence measurement finds `[…]` in eight places, **none inside a `lapis` fence** (they are
prose and pseudo-notation), against twelve real `(…)` sites. Brackets are also core syntax (`t[τ]`,
`surface-grammar.md` §2.3), so the surface would be borrowing a token to mean something the core
never says. A delimiter here is a spelling in search of a construct that already parses.

**Rejected: keep `properties:` as a deprecated alias.** Two spellings for one concept need a
preference order, a deprecation window and a diagnostic for the day they disagree. `properties` is
not a keyword, so retiring it costs one resolution rule and no lexer change.

**Order carries no meaning, and that is now the rule for the whole record.** Each key is looked up
by name rather than by position (`elaboration.md` §6.1), so a law's place in the record says nothing
about its meaning. The consequence is that the record cannot use position to say "the laws come
first", and it should not try: `out:` before `in:` is already accepted, and a rule that one key kind
may only appear after another would be a second, positional notion of well-formedness that nothing
else in the record uses.

**The set of keys is closed, and one rule closes it.** `in`, `out`, `aux`, `para`, `histo`,
`inverse` and the eight law names are the whole set; anything else is `unknown-spec-key` naming the
closest declared key. This is the part that was `§12.35`'s real width: before the rule, **any** key
was accepted and dropped, so `bogusKey` and `properties: (commutative)` were the same defect and
neither produced a diagnostic. A retired `properties` is now caught by the same rule, which is why
it needs no special case.

- **Cost: a law name shares the record's one namespace.** `inverse` was already in both — a spec key
  naming a map's partner, and `laws.ts`'s `inverse` kind — so this makes an existing coincidence the
  rule rather than an exception. The closure check is what keeps a misspelt law from being read as a
  law-shaped claim.
- **An operation argument keeps its `#`.** The corpus writes `distributive: #add` and
  `inverse: #map1` almost everywhere, and `#name` is the reference form a spec record already uses
  for `aux:`. A bare name is not a second spelling: `specValue` builds a **reference** for a key
  that takes one, so `distributive: add` does not parse at all — the shape follows from the law, not
  from a delimiter the author chose. `spec_keys.ts` is the one list that decides which shape a key
  takes, and both the grammar and the resolver read it.
- **A reference-taking key must have a value.** `aux` is the one key that is both a scheme opt-in
  and a reference, so a bare occurrence would otherwise be the single place where "this key names an
  operation" goes unchecked. It is `invalid-law` instead, and the scheme opt-in for a fold with no
  companion is spelled the same way every other absent claim is: by not writing the key.

## A protocol's parents are a set; a data type's is a link

A `protocol` may name more than one parent and a `data` declaration may not, and the asymmetry is
not an oversight: **the two compose different things.** A data type's variant set is the union of a
_chain's_ — a child inherits its parent's constructors and narrows them, so a second parent would
have to answer which chain a constructor belongs to. A protocol's obligation set is the union of
_obligations_, and an obligation is satisfied or not; two parents asking for `combine` ask for one
thing. So the protocol head is a list and the data head stays a link.

- **The comparison is on the member records, not on built types.** Two parents disagreeing about a
  member must be decided at resolution, where no conforming type exists. So "identical `in`/`out`"
  means the **written atom names** — `Self` compared as one name — never the resolved lattice. That
  is sound for every case the surface can write: two parents either spell the same name or they do
  not. Resolving `Self` per conformer would move the check into elaboration, and is available later
  as a strengthening without changing any spelling.
- **"Matching contract presence" is the set of kinds in use.** A `ContractClause` carries a `kind`,
  bindings and a body of surface `Expr`, and two expressions have no canonical form, so clause
  equality is not decidable here. Presence of `demands`/`ensures`/`rescue` is what the rule tests,
  and it is the right test because the LSP direction already makes them compose rather than conflict
  (`semantics.md` §6.3: `demands` weakens, `ensures` strengthens). A diamond whose parents each
  supply a `demands` has two preconditions, not a disagreement.
- **A child's re-declaration unions, and that is a derivation not a decision.** `elaboration.md`
  §3.3 already states it for one parent — "a member re-declared in the child keeps the parent's laws
  and unions the child's" — so the diamond applies the same sentence to a set of parents. Nothing
  new is decided; the rule is that the union is over _every_ ancestor, and a child can add a law but
  never remove one.
- **`diamond-mismatch` is one reason for one mistake.** A kind, arity or name disagreement between
  two parents is reported once, naming both parents and the member, because the author's remedy is
  one act: re-declare the member. It does not also raise the conformance pass's `arity-mismatch`,
  which answers a different question — whether a conforming type discharged the obligation.
- **Two parents in an ancestry relation are an order, not an ambiguity.** `C <: B, A` with `B <: A`
  declares the same re-declaration twice; the nearer declaration wins, by the rule a chain already
  uses. Reporting that pair would reject a legal spelling for agreeing with itself.
- **A repeated parent is accepted, and that is a gap rather than a rule.** `protocol C <: A, A`
  resolves `ok`; conformance is unaffected because the walk visits by name, but every other binding
  site here rejects a repeat (`overview.md` §12.123).

**Precondition: a member's law keys must install at all.** They do not. `lawClaimsOf` reads a claim
off the operation the conforming type declares, and never reads a member's record, so
`protocol Monoid / fold combine <in: Self, out: Self, associative>` installs nothing and the union
rule above would be an operation over two empty sets (`overview.md` §12.122). That half must land
first; it is the same defect's cause, not a separate feature.

## A derivation tree records spans, and the forest records the verdict

`parseToTree` returns two things and they answer different questions. The **forest** holds the
pass's results — the types `LCTypeCheck` concluded, the values `LCEval` produced — and it is **empty
when the pass rejected the term**. The **trees** record _where each `@rule` production matched_:
their usefulness is spans, diagnostics, and unparsing, and they carry no pass result.

The consequence is easy to get backwards, so it is stated as a rule: **a tree spans the term iff the
term was well formed, where "well formed" means the pass accepted it.** Each pass that concludes a
verdict defines `start()` as `programProd`/`exprProd`, and that production is a `@rule`, so an
accepted term always yields exactly one root covering the whole input — a lambda, a `let`, a fold, a
qualified construction `#T C(…)`, at any type. There is no "no term production" gap to close: the
top-level production has always been there. A rejected term yields an empty forest _and_ fragment
roots only (`opIdent`, `ws`, `armHeadProd`), so no tree spans it.

- **Why this is not a contradiction.** "Rejected" and "no parse" are already one observation
  (`overview.md` §12.55); the spanning root inherits that. A term that did not type has no tree over
  it exactly as a term that did not parse has none.
- **What "round-trip" therefore means.** `Grammar.unparse` reconstructs from spans, so it is
  faithful only over a tree that covers the text. Asserting a round-trip is asserting the pass
  accepted the term — which is why the round-trip tests assert `forest.size` before comparing bytes.
- **`DerivationReader` is not the missing half.** Its `Term` is a _symbolic_ AST built for law
  derivation, not a parse tree: `lam` drops the type annotation (so `renderTerm` writes the
  parameter's type as `_`) and `let_` throws `DefinitionShapeError`. Reading a term back to a `Term`
  is a different question from reading it back to its source, and only the latter is a round-trip.
- **The diagnostic gap is separate and owned.** _Where_ a rejected term went wrong is `overview.md`
  §12.129's second half and #99's subject, not something a spanning tree can supply.
- **The parse's source text and offset belong to the base grammar, at a seam, not to a driver.** A
  production re-parses a spanned REGION of the text it is reading (`_forward`), so whichever entry
  point starts the parse must have recorded that text and reset the offset first. The engine has
  three entry points and they do not share a driver, so a per-method assignment leaves a gap: with
  only `parseToTree` assigning, `Grammar.parse()` still sliced an empty source. `AbstractLC`
  therefore records both through one helper, `withSource`, at `_parseWith` — the seam every
  `parse`/`parseWith` funnels through — and at `parseToTree` (`overview.md` §12.129). The same
  helper brackets every handler/generator/definition re-parse, so the text, the offset and the
  restore travel together instead of being re-derived at each site; `absoluteSpan` does the matching
  job for span rebasing. The rule to carry: when a field must be set for every parse, set it where
  every parse enters, not in each entry point by name.
- **The offset machinery is a library primitive we have not adopted.** `_inputOffset` and
  `absoluteSpan` exist so that a re-parse reports spans in its enclosing text's coordinates.
  `Grammar.parseSegment` states that contract as its reason to exist — "instead of re-tokenising a
  substring from offset 0 … it tokenises the segment with absolute offsets, so callers need no
  offset compensation" — and `ZipperDriver.withInitialOffset(off)` is what implements it. That
  primitive composes with derivation capture too, because `parseWithDerivation` seeds its position
  map from `initialOffset`; measured, the same segment parsed at offset 0 and at offset 5 yields
  record spans `[0,23)` and `[5,28)`. So adopting it needs **no library change**, only the migration
  of the call sites. It is not a mixin or a missing base class: `Grammar` is already the root,
  `AbstractLC` extends it, and both passes extend `AbstractLC` — the primitive is inherited and
  unused.
- **What the migration does not remove.** A span is only meaningful against the text it indexes
  into, and that text is not always the one being parsed: the op-definition window and the
  codata-generator replay both read spans in a DIFFERENT source than the enclosing parse. So
  `sourceText` and the `(source, span)` pair on a closure or codata value survive the migration;
  what goes is the rebasing arithmetic, not the carrier of the text. That distinction is the whole
  content of the change, which is why it is deferred to its own issue rather than folded into the
  round-trip work (`overview.md` §12.130).

## Citing the specification

A section number is not a citation unless it names its document. `_docs/theory/` has **six** `§2.4`
headings — `lc.md`'s _Contexts_, `surface-grammar.md`'s _Literals_, `surface-syntax.md`'s _Railroad
diagram_, `elaboration.md`'s _Binary operators_, `prelude.md`'s _`Int`_, and `semantics.md`'s
_Observation semantics_ — so a bare `§2.4` in a code comment resolves to nothing a reader can act
on. The convention (`CONTRIBUTING.md` §"Citing the specification") is to name the document, and,
where the section's title does not name the content, to cite the named paragraph inside it.

The rule exists because the failure is silent: a wrong citation looks exactly like a right one, and
nothing downstream re-checks it. `E-Op` is in `lc.md` §3.1, not §2.4, though §2.4 is where the
`Ω`-well-formedness paragraph lives; `compare` is not a prelude operation at all, though
`prelude.md` §3.1 declares five orderings that look like it.

**Fix the document, not the citation.** When a citation needs a warning attached to be usable, the
section it points at is malformed. A section whose title names one topic and whose body carries
another makes a correct number read as a wrong section — the remedy is a section per topic, not an
apology at every citation site.

This is the same rule the corpus already applies to names: a name the documents teach must be
declared somewhere a reader can find it (`prelude.md`'s types), and a finding the documents cite
must exist in the ledger. A citation is a claim, and a claim is checked against the text, not
against another citation.

## Attribute grammars + lang-forma

- Parser library published to JSR as `@lapis-lang/lang-forma`.
- `bind`/`chain` (L-attributed binds) for one-pass parsing, grammar-native contracts (`@requires`,
  `@ensures`, `@invariant`, `@rescue`) with typed predicates, `diagnostic()` for failure reporting.
- `_forward` (higher-order attributes — one-pass evaluation via re-parsing substrings under extended
  context), `parseToTree`/`SemanticPass` (retained derivation trees and tree-consuming passes),
  standalone combinators (`sseq`, `plus`, `sepBy`, `between`, `trim`, `keyword`), lexeme helpers
  (`ws`, `ws1`, `digit`, `digits`, `ident`).
- Two patterns for semantics: (1) multi-pass via `super` (subclass calls super.expr.map(evalFn)),
  (2) one-pass judgments-as-productions via `@rule expr(Γ): Parser<Type>` with `bind` for
  left-sibling synthesized → right-sibling inherited flow. With `_forward`, evaluation is also
  one-pass (closures re-parse body via `_forward`); `SemanticPass` handles passes over already-built
  trees.
- Grammar-class subtyping = natural layering for semantic passes: base grammar (syntax) → subclass
  (name resolution) → subclass (type check) → subclass (law check) → subclass (evaluation). Each
  pass inherits productions it doesn't override.
- Lapis's enforced structure means hard type-theory cases DON'T ARISE: no polymorphic recursion (no
  general recursion, declared result types), no let-generalization (subtyping not generics), `super`
  gives complete AST node (no bidirectional flow needed).
- See lang-forma `examples/stlc.ts` for headline example: STLC with 4 interpretations (AST, type
  checker, evaluator, proof-bearing) over one abstract grammar.

## Deno migration (completed 2026-07-25)

- Project converted from Node/TypeScript (.mts + package.json + tsconfig.json) to Deno (.ts +
  deno.json).
- All imports: `.mjs` → `.ts` (relative), `@lapis-lang/derivative-parser` →
  `jsr:@lapis-lang/lang-forma`.
- `deno check src/index.ts` passes clean.
- Devcontainer: `.devcontainer/devcontainer.json` (Ubuntu 24.04 + Deno feature + VS Code Deno
  extension).
- `deno.json` has tasks: check, test, build (deno compile → exe), fmt, lint.
- `minimumDependencyAge: "0"` in deno.json (lang-forma was freshly published).

## Implementation staging (see language-design.md §5)

- Stage 0: resolve foundational Qs (doc-only) — core calculus typing rules + soundness sketch
- Stage 1: minimal core (data+fold, behavior+unfold) parse→typecheck→eval, tree-walker
- Stage 2: subtyping + protocols
- Stage 3: recursion schemes (map/merge/scan/para/histo/zygo) as elaborations
- Stage 4: relation/query/io as sugar
- Stage 5: contracts + laws
- Stage 6: graph-reduction backend + GC
- Stage 7: modules + language-system mode

## Open questions (core)

1. Fold dispatch: dynamic (method on prototype, comb chain) vs static (match on tag)? Prototype
   dynamic; LC written static. Reconcile in elaboration.
2. Equality: structural for μ, bisimulation for ν. Formalize = and ≈.
3. Strictness: Lazy τ explicit wrapper recommended.
4. Multi-sorted: simultaneous μ-bindings for mutual recursion.
5. Intersection types: first-class vs elaboration-time constraints? "Static where possible" suggests
   constraints by default, first-class in live-image mode.
6. **Pattern constructors with captures — DECIDED conceptually, pinning in
   [#85](https://github.com/lapis-lang/lapis-lang/issues/85).** Pattern constructors carry named
   captures (`<name: TypeName>`) that extract sub-matches as typed fields, paralleling named
   constructor fields. E.g., `Rect <real: Int>\+<imag: Int>j` for `Complex`. The captures are the
   fields, bound in fold arms by the capture name. The pattern is a parser, captures are semantic
   values. `_docs/overview.md` §2.2 teaches the form (`Ratio <p: Int>/<q: Int>`,
   `Cartesian <re: Float>+<im: Float>i`). Remaining to pin (the #85 work items):
   capture-vs-type-reference disambiguation (`<T>` vs `<name: T>`), greedy/bounded reading of
   `String`-typed captures in delimited regions, counted-postfix interaction, and the fold
   arm-keying rule — **decided in `overview.md` §12.10**: a pattern arm keys on the declared
   constructor name; single-pattern types may keep the anonymous spelling keying on the type name
   (binding the whole match as `value`). **Adjacent decision — no letter-leading patterns:** a
   pattern's leftmost-matchable set (computed from its AST, not its source) must exclude `[A-Za-z]`;
   letter-initial matches are reserved for identifiers/keywords/variant construction (see
   `overview.md` §12.11, `surface-syntax.md` §1.3 anchoring).
7. **Blame in the calculus?** Contracts currently elaborate to folds over `Bool` and `Result` —
   blame is a runtime concern, not a calculus concern. Wadler's blame calculus ("Well-typed programs
   can't be blamed", 2009) makes blame labels first-class core entities, enabling the blame theorem
   to be proved at the calculus level. Lapis's contracts are richer (DbC with `rescue`, LSP
   subcontracting tied to the subtyping lattice), and the interaction of subtyping + contracts +
   blame may require calculus-level support. Deferred to Stage 5 (contracts + laws).
8. **`Family` in type/declaration position — DECIDED: reserved, not shadowable** (see `overview.md`
   §12.16). The form `data Family { Cons ... rest: Family }` is legal today and not
   compiler-ambiguous — the resolution chain (bound-Δ → built-ins → registry → `TypeVar` fallback)
   decides deterministically, and the `FamilyType` singleton is in none of those slots. The hazard
   is **name capture that flips semantics by scope**: in a program without a user type named
   `Family`, `rest: Family` is the open-recursion reference (the μ-bound α); in a program with one,
   the same spelling resolves to the user's type (closed recursion). Same text, opposite recursion
   discipline, decided silently by context. Fix at the lexeme: `Family` is reserved in
   type/declaration position — the language-defined μ-bound reference; user declarations that want
   the name choose another. Enforcement gap: `LC_RESERVED_WORDS` gates only the lowercase `ident`
   lexeme; `variantName`/`typeName` (PascalCase) never consult it — the gate must extend to those
   two lexemes (or a dedicated check in `atomType`'s registry route). Enforcement scoped in
   [#85](https://github.com/lapis-lang/lapis-lang/issues/85).

## The prototype is normative about semantics and nothing else

The JS DSL in `lapis-lang/lapis-js` is where this language's semantics were worked out, and much of
`_docs/theory/` was derived from it. That derivation is the point: the prototype is the **evidence**
the specification was built on, so where it and the written spec disagree, the spec wins, and where
the spec is silent entirely, the prototype is the best available statement of what was intended.

The relationship is not "the prototype says X, so X". It is two claims in opposite directions:

- **Where the prototype expresses something and the written spec is silent, that is a gap in the
  spec**, and the prototype is the witness for what the gap should be filled with. Silently ignoring
  it loses a decision that was actually made.
- **Where the prototype is silent or limited, that is not evidence of absence.** The DSL's limits
  are not the language's limits: several things this spec requires cannot be expressed in a JS
  object API at all, so the prototype cannot be consulted about them and its silence carries no
  weight. A conformance check that compares a conformer's whole signature, for instance, has no
  prototype analogue — `validateProtocolConformance` there compares the operation's _kind_ and its
  _presence_, because comparing types is not something the DSL can do. Reading that silence as
  "Lapis does not owe this" would be reading a runtime's inability as a design decision.

So the operative rule is: **consult the prototype as evidence, then decide against the
specification.** When the two directions collide — the prototype does one thing, a `theory/` section
says another — the spec is normative and the prototype becomes a candidate for a spec correction,
not a veto. When the prototype has nothing to say, that is silence, not a decision.

**What the prototype is never authoritative about: its own surface spelling.** The DSL is a
different language with a different host: `[satisfies]: [Monoid]` and
`system(deps, () => ({init,
request, respond}))` are JS idioms, not Lapis syntax, and
`surface-syntax.md` §4.1/§4.6 settle those shapes. Nor is it authoritative about what a program may
_reach_ — no `io` declaration form exists there at all, which is why `surface-syntax.md` §4.6 is a
proposal rather than a port (`overview.md` §12.121).

Two consequential cases where the prototype and this spec disagree and the spec deliberately holds:
conformance is a **typing fact**, not an `instanceof` query, and `satisfies` is a **body item**, not
a phase-one structural key.

## A declaration form exists only where a specification and a semantic both do

The surface's six declaration forms (`data`, `behavior`, `protocol`, `relation`, `query`, `io`) are
not a sequence to be filled in one at a time. A form is admitted when **two** things exist: a
production stating its shape, and an elaboration stating what it denotes in the core. Where either
is missing the form is declined outright and the source says so, rather than parsing into something
the pipeline then drops — `overview.md` §12.1's "accept-and-drop" class.

Admission is decided per form, not per family, so the record is:

- **`data`** and **`protocol`** — admitted and implemented. `protocol` elaborates to a constraint
  over `IntersectionType` (`lc.md` §4.4), with conformance discharged at elaboration
  (`elaboration.md` §3.3).
- **`behavior`** — **admitted in principle and unbuilt**, and it is the one form whose _core_ target
  already stands: `CodataType` with its observations types and evaluates (`lc.md` §4.3), and
  `elaboration.md` §3.2 states the ν-type encoding. What is absent is the normative production, so
  this is a shape to write rather than a decision to make — a different case from the three below,
  and the reason it is not in their sentence. **Admission in principle is not a production:**
  `declarationProd()` admits `protocol` and `data` only, so writing one is still a parse failure,
  and [#233](https://github.com/lapis-lang/lapis-lang/issues/233) is the work that closes the gap
  (`overview.md` §12.131). The distinction matters because a form can otherwise read as _declined_
  in one document and as _work to do_ in two others with nothing recording which was meant — which
  is what happened here.
- **`relation`**, **`query`**, **`io`** — declined for this version. Each is short a _semantic_, not
  a shape: a `relation`'s and a `query`'s value is partly carried by auto-generated operations
  (`closure()`, `reachableFrom()`, `reachingTo()`, `explore()`) that Lapis has not decided are `Ω`
  operations or an accepted runtime library, and an `io` declaration's transition function returns a
  record, which the calculus has no type for (`elaboration.md` §9's record question). Declining them
  records the missing decision instead of implying the form is nearly done.

**A declined form is not a form with an empty production.** Writing one is a parse failure today,
which is #99's diagnostic problem, not this rule's; the rule only fixes that the answer is
"declined" rather than "not yet implemented", because the latter reads as schedule.

**The prototype's silence is not evidence for admission.** It has no `io` declaration form at all —
a Mealy machine there is a function returning a record — so `surface-syntax.md` §4.6's `io` syntax
has no antecedent to port, and that absence alone would not settle whether the form belongs. The
general rule is §"The prototype is normative about semantics and nothing else"; admission is decided
by the two-existence test above. `overview.md` §12.121 records the prototype divergences.
