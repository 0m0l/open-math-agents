import OMAStatements.S_oeis_a174926

-- Reduction oeis-a174926.R1 of A174926: for every n some prime is n^2 padded on both sides by square digits (0, 1, 4, 9).
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `5`. `H1` is the finite range, with witnesses `11, 11, 41, 19, 1601, 251` for `n = 0, ..., 5`.
`H2` is the open tail.
-/

namespace OMA.R_oeis_a174926_R1

open OMA.S_oeis_a174926

/-- The conjecture on the finite range, with explicit witnesses. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 5 → ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p n

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 5 < n → ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a174926.main := by
  intro h1 h2 n
  by_cases h : n ≤ 5
  · exact h1 n h
  · exact h2 n (by omega)

end OMA.R_oeis_a174926_R1
