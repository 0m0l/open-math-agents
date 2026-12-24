import OMAStatements.S_oeis_a165141

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a165141.R1: surjectivity of the count, the ratio bounds and the limit

The entry collects three assertions about the count of representations by squares, pentagonal and
hexagonal numbers and about the ratio of consecutive first occurrences:

* `H1`: every positive `k` occurs as a count at some positive index.
* `H2`: the ratio exceeds `9/10` and is below `8/5` for every index above `33`.
* `H3`: the ratio converges, to a limit strictly between `11/10` and `6/5`.

These are the three conjuncts of `main`.  `H1` is about the counts, `H2` and `H3` about the growth
of their first occurrences.
-/

namespace OMA.R_oeis_a165141_R1

open OMA.S_oeis_a165141

/-- Step H1: every positive count occurs -/
def H1 : Prop :=
  (∀ k : ℕ, 0 < k → ∃ n : ℕ, 0 < n ∧ count n = k)

/-- Step H2: the ratio lies in (9/10, 8/5) above index 33 -/
def H2 : Prop :=
  (∀ k : ℕ, 33 < k → (9:ℝ)/10 < ratio k ∧ ratio k < (8:ℝ)/5)

/-- Step H3: the ratio converges to a limit in (11/10, 6/5) -/
def H3 : Prop :=
  (∃ c : ℝ, (11:ℝ)/10 < c ∧ c < (6:ℝ)/5 ∧ Filter.Tendsto ratio Filter.atTop (nhds c))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a165141.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a165141_R1
