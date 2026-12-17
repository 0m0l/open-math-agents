import OMAStatements.S_oeis_a257348
import Mathlib

/-! OEIS A257348 records the conjecture that the trajectories of `2` and of `5` under the map
`x -> sigma x` (sum of the positive divisors) are disjoint.

We split the statement according to the sizes of the two indices: a finite range `i, j <= 7`,
where the first eight iterates of both trajectories are compared directly (the values stay small,
so the check is computational), and the open range `7 < i` or `7 < j`, which is the conjecture
itself. -/

open OMA.S_oeis_a257348

namespace OMA.R_oeis_a257348_R1

/-- The finite range `i, j <= 7`: the first eight iterates of the trajectories of `2` and of `5`
are pairwise distinct. -/
def H1 : Prop :=
  ∀ i j : ℕ, i ≤ 7 → j ≤ 7 → (sigma^[i]) 2 ≠ (sigma^[j]) 5

/-- The open range `7 < i` or `7 < j`: the remaining pairs of iterates are distinct, which is the
conjecture on the two trajectories. -/
def H2 : Prop :=
  ∀ i j : ℕ, 7 < i ∨ 7 < j → (sigma^[i]) 2 ≠ (sigma^[j]) 5

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257348.main := by
  intro h1 h2 i j
  by_cases hi : i ≤ 7
  · by_cases hj : j ≤ 7
    · exact h1 i j hi hj
    · exact h2 i j (Or.inr (by omega))
  · exact h2 i j (Or.inl (by omega))

end OMA.R_oeis_a257348_R1
