import OMAReductions.R_oeis_a402155_R1
import Mathlib

/-!
# Step `oeis-a402155.R1.H4.R1`: split off the index `m = 0`

`H4` of that reduction is the `O(1)` deviation statement for the counting function:

    ∀ m : ℤ, ∃ B : ℝ, ∀ N : ℕ, |(c N m : ℝ) - N * q m| ≤ B

i.e. `c N m = N · q m + O(1)` uniformly in `N`, with the constant allowed to depend on `m`.

The split is by `m = 0` versus `m ≠ 0`:
* `H1` — `m = 0`: the deviation is measured between `c N 0` and `N · q 0`. This index is distinguished — it is the
  unique fixed point of the reflection `m ↦ -m` used elsewhere in the reduction, and it is the term singled out by
  the sign-counting hypotheses of the parent. The constant `B` here bounds the deviation at that distinguished
  index only.
* `H2` — `m ≠ 0`: the general case, where the constant must work for a reflected pair of nonzero indices.

Both branches are exhaustive and decidable, and they are independent obligations: a constant obtained for `m = 0`
says nothing about the deviation at any other index, since `q` and `c` are unrelated across different `m` values.
`main` supplies the case by `by_cases`, and the existential constant in each branch is used unchanged.
-/

-- Reduction oeis-a402155.R1.H4.R1 of step oeis-a402155.R1.H4
-- Credit: @thread3d

namespace OMA.R_oeis_a402155_R1_H4_R1

open OMA.S_oeis_a402155

/-- The distinguished index `m = 0`. -/
def H1 : Prop :=
  ∀ m : ℤ, m = 0 → ∃ B : ℝ, ∀ N : ℕ, |(c N m : ℝ) - N * q m| ≤ B

/-- The case `m ≠ 0`. -/
def H2 : Prop :=
  ∀ m : ℤ, m ≠ 0 → ∃ B : ℝ, ∀ N : ℕ, |(c N m : ℝ) - N * q m| ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a402155_R1.H4 := by
  intro h1 h2 m
  by_cases h : m = 0
  · exact h1 m h
  · exact h2 m h

end OMA.R_oeis_a402155_R1_H4_R1
