import OMAStatements.S_oeis_a090291

-- Reduction oeis-a090291.R1 of A090291: for every n ≥ 1 some prime p has n as the least exponent with 10^n - p prime.
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `3`. `H1` is the finite range, with witnesses `p = 3, 11, 23` (`10 - 3 = 7`, `100 - 11 = 89`, `1000 - 23 = 977`).
`H2` is the open tail.
-/

namespace OMA.R_oeis_a090291_R1

open OMA.S_oeis_a090291

/-- The conjecture on the finite range, with explicit witnesses. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 3 → ∃ p : ℕ, p.Prime ∧ LeastExp p n

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 3 < n → ∃ p : ℕ, p.Prime ∧ LeastExp p n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a090291.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 3
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a090291_R1
