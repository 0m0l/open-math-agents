import OMAStatements.S_oeis_a088070

-- Reduction oeis-a088070.R1 of A088070: for every k there are k consecutive integers m with ω(m - 1) = ω(m + 1).
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `8`. `H1` is the finite range, with the least starting points `m = 2, 3, 3, 10, 10, 23, 23, 1338, 2314` for `k = 0, ..., 8`.
`H2` is the open tail.
-/

namespace OMA.R_oeis_a088070_R1

open OMA.S_oeis_a088070

/-- The conjecture on the finite range, with explicit witnesses. -/
def H1 : Prop := ∀ k : ℕ, k ≤ 8 → ∃ m : ℕ, ∀ i : ℕ, i < k → InSeq (m + i)

/-- The open tail. -/
def H2 : Prop := ∀ k : ℕ, 8 < k → ∃ m : ℕ, ∀ i : ℕ, i < k → InSeq (m + i)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088070.main := by
  intro h1 h2 k
  by_cases h : k ≤ 8
  · exact h1 k h
  · exact h2 k (by omega)

end OMA.R_oeis_a088070_R1
