import OMAReductions.R_oeis_a240713_R1
import Mathlib

/-!
# Step `oeis-a240713.R1.H2.R1`: cut the unbounded tail at `n = 1000`

`H2` of that reduction is the unbounded tail of its sibling `H1` (reduced at round 792), but with **no exclusion set**:

    ∀ n : ℕ, 300 < n →
      ∃ p₁ p₂ p₃ p₄ : ℕ,
        IsGoldbachPair (2 * n) p₁ p₂ ∧ IsGoldbachPair (2 * n) p₃ p₄ ∧
        (|(p₁ : ℤ) - p₃| = 6 ∨ |(p₁ : ℤ) - p₃| = 12)

The split cuts `(300, ∞)` into `(300, 1000]` and `(1000, ∞)`:

* `H1` — `300 < n ∧ n ≤ 1000`: a **finite** range of 700 values.
* `H2` — `1000 < n`: the far tail.

**Why `1000` and not `301`.** Round 769 established the criterion for opaque, unbounded statements: choose the cut that makes one branch
**finite**, since a finite claim is one an algorithmic verification could discharge while the far tail is the genuinely unbounded obligation.
Cutting at `301` would give a single point and leave the rest unbounded — a cut at the hypothesis's own boundary that changes no structure.

That distinction applies here with a twist: unlike round 769's `IsTerm`, this statement has a **legible** conclusion shape (an explicit
existential with named predicates), so "finite branch" is not just structurally nicer but *actually checkable* — 700 values of `n` could be
verified by computation, which is precisely what the sibling's `n ≤ 300` range does for the lower half.

**The sibling relationship.** Round 792's `H1` covered `[1, 300]` minus fourteen exceptions; this covers `(300, ∞)`. Together they partition
`n ≥ 1`, so the pair decomposes the whole family claim — but note the asymmetry: `H1` needed a fourteen-element exclusion (its lower range
genuinely contains counterexamples), while `H2` needs none. So the excluded values are all below `300`, which is a fact about the
mathematics that the two statements together make explicit.

**The existential is untouched**, in round 728's after-hypotheses position; the split is on a range condition, so each branch receives the
whole `∃ p₁ p₂ p₃ p₄` and no witness is shared.

**Both branches are nonempty** (`n = 301` and `n = 1001`) and both satisfy `300 < n`, so neither is an empty branch (round 506).

**Round 761's check:** no parameter value is split, so the tautology risk does not arise.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a240713_R1` with `open OMA.S_oeis_a240713`, repeated below
(round 621). **Addressability needed no test**: round 792 established this parent is addressable via its `H1`, and round 748's per-parent
rule classifies `H2` as well.

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy with full lines read (round 731) — the four-way `∃`, the
two `IsGoldbachPair` conjuncts, and the `|·|`-disjunction on `ℤ` differences were all reproduced.
-/

-- Reduction oeis-a240713.R1.H2.R1 of step oeis-a240713.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a240713_R1_H2_R1

open OMA.S_oeis_a240713

/-- The finite portion of the tail, `(300, 1000]`. -/
def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 1000 →
    ∃ p₁ p₂ p₃ p₄ : ℕ, IsGoldbachPair (2 * n) p₁ p₂ ∧ IsGoldbachPair (2 * n) p₃ p₄ ∧
      (|(p₁ : ℤ) - p₃| = 6 ∨ |(p₁ : ℤ) - p₃| = 12)

/-- The far tail, `(1000, ∞)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n →
    ∃ p₁ p₂ p₃ p₄ : ℕ, IsGoldbachPair (2 * n) p₁ p₂ ∧ IsGoldbachPair (2 * n) p₃ p₄ ∧
      (|(p₁ : ℤ) - p₃| = 6 ∨ |(p₁ : ℤ) - p₃| = 12)

theorem main : H1 → H2 → OMA.R_oeis_a240713_R1.H2 := by
  intro h1 h2 n h300
  by_cases h : n ≤ 1000
  · exact h1 n h300 h
  · exact h2 n (not_le.mp h)

end OMA.R_oeis_a240713_R1_H2_R1
