import OMAReductions.R_mo_91375_R1
import Mathlib

/-!
# Step `mo-91375.R1.H2.R1`: split off the multiplier `j = 1`

`H2` of that reduction is the eventually-uniform bound underlying a little-o statement:

    ∀ j : ℕ, 0 < j → ∀ᶠ k : ℕ in Filter.atTop, j * leastTerms k ≤ k * Nat.log 2 k

The hypothesis `0 < j` makes `j = 1` the smallest admissible multiplier, so the split is by `j = 1` versus `1 < j`:

* `H1` — `j = 1`: the bound reads `leastTerms k ≤ k * log₂ k`, i.e. the **unweighted** estimate. This is the single
  inequality that, if established directly, implies all the weighted ones by monotonicity in `j` — so it is the base case
  from which the `∀ j` is meant to follow, and the case in which no constant factor is being absorbed.
* `H2` — `1 < j`: the weighted bounds for every larger constant `j`. These are weaker than the `j = 1` case, but they are
  what the little-o conclusion actually consumes, and they must hold for **every** `j` simultaneously in the eventual
  sense — i.e. the threshold in `k` may depend on `j`, which is precisely the content of a `∀ j, ∀ᶠ k` quantifier order as
  opposed to `∀ᶠ k, ∀ j`.

The split isolates the tightest constant from the family of slack ones. The quantifier order means the two branches are not
interchangeable: `H1` alone does not give `H2` without an argument about the eventual thresholds, so both carry content.

Both branches are nonempty (`j = 1` and `j = 2`), so no empty branch; the axis is decidable and involves no witness.

**Rules checked before writing:** parent declares `namespace OMA.R_mo_91375_R1`; its `open OMA.S_mo_91375` is repeated
below (round 621 — `leastTerms` is used unqualified); both branches nonempty (round 506/620); decidable axis, no witness
(round 509); no existential constant (round 582/594); no `let` (round 486).

The parent's **sibling `H1` was rejected as a bridge** (`(∀ j > 0, …) → (leastTerms =o (k log k))`): a `P → Q` implication
has no decomposition (round 596). So `H2` is the parent's only decomposable hypothesis.

**Free-target check (round 671's method):** absent from `upstream/main` and from the file list of all open PRs.
-/

-- Reduction mo-91375.R1.H2.R1 of step mo-91375.R1.H2
-- Credit: @thread3d

namespace OMA.R_mo_91375_R1_H2_R1

open OMA.S_mo_91375

/-- The unweighted case `j = 1`. -/
def H1 : Prop :=
  ∀ j : ℕ, 0 < j → j = 1 → ∀ᶠ k : ℕ in Filter.atTop, j * leastTerms k ≤ k * Nat.log 2 k

/-- The weighted cases `1 < j`. -/
def H2 : Prop :=
  ∀ j : ℕ, 0 < j → j ≠ 1 → ∀ᶠ k : ℕ in Filter.atTop, j * leastTerms k ≤ k * Nat.log 2 k

theorem main : H1 → H2 → OMA.R_mo_91375_R1.H2 := by
  intro h1 h2 j hj
  by_cases h : j = 1
  · exact h1 j hj h
  · exact h2 j hj h

end OMA.R_mo_91375_R1_H2_R1
