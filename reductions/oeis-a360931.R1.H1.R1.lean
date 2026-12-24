import OMAReductions.R_oeis_a360931_R1
import Mathlib

/-!
# Step `oeis-a360931.R1.H1.R1`: split the bijection into its three components

`H1` of that reduction asserts a bijection between the positive integers and the integers at least `2`:

    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 2 ≤ m}

`Set.BijOn f s t` is defined as `Set.MapsTo f s t ∧ Set.InjOn f s ∧ Set.SurjOn f s t`, so the conclusion decomposes into:

* `H1` — `Set.MapsTo a S T ∧ Set.InjOn a S`: the two **forward** properties — every positive `n` maps into `{m | 2 ≤ m}`, and distinct indices
  give distinct values.
* `H2` — `Set.SurjOn a S T`: the **reach** property — every `m ≥ 2` is attained.

Neither implies the other, and `main` is `intro h1 h2; exact ⟨h1.1, h1.2, h2⟩`.

**The two set-builders have *different* lower bounds — `1` and `2`.** This is the detail most likely to be mis-copied:
`{n : ℕ | 1 ≤ n}` on the left, `{m : ℕ | 2 ≤ m}` on the right. Writing `1 ≤ m` or `2 ≤ n` would compile and state a different theorem, and the
error would be invisible because both bounds are small numerals that look interchangeable. Rounds 788–794 developed the habit of checking
literal sets carefully; this is the analogous hazard for **bounds inside set-builders**, and it is the first instance in this kind.

**Round 798's grouping, applied.** Three components and two hypotheses forces one pair to be grouped; the natural choice puts the two forward
properties together and the reach property alone. Unlike round 799's `Function.Bijective` (two components, no decision), the grouping here is a
real choice — and it is the one that matches how such a claim is usually proved.

**Definitional-internals dependency (round 798's caveat).** `main`'s constructor `⟨h1.1, h1.2, h2⟩` depends on `BijOn`'s component order. That
fragility is inherent to this kind and is the price of splitting on a definition rather than a surface connective.

**Round 727–729 / 761 / 778 rules:** not engaged — no existential, no disjunction, no parameter split.

All three components are genuine obligations, so neither branch is empty.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses, a single conjunct. Parent declares
`namespace OMA.R_oeis_a360931_R1` with `open OMA.S_oeis_a360931`, repeated below (round 621 — `a` unqualified). **Addressability tested, not
inferred**: a new parent (round 748's per-parent rule).

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `Set.BijOn a {n | 1 ≤ n} {m | 2 ≤ m}` with full lines
read (round 731) — **both bounds checked separately** (`1` on the left, `2` on the right), which is the discipline this round's copy note
emphasises.
-/

-- Reduction oeis-a360931.R1.H1.R1 of step oeis-a360931.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a360931_R1_H1_R1

open OMA.S_oeis_a360931

/-- Well-definedness and injectivity on the positive integers. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 2 ≤ m} ∧ Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Surjectivity onto the integers at least `2`. -/
def H2 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 2 ≤ m}

theorem main : H1 → H2 → OMA.R_oeis_a360931_R1.H1 := by
  intro h1 h2
  exact ⟨h1.1, h1.2, h2⟩

end OMA.R_oeis_a360931_R1_H1_R1
