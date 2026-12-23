import OMAStatements.S_oeis_a085298

-- Reduction oeis-a085298.R1 of A085298: for every prime p some reversed power rev(p^x), x ≥ 1, is prime.
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `19`. `H1` is the finite range, with least exponents `x = 1, 1, 1, 1, 1, 1, 1, 2` for `p = 2, 3, 5, 7, 11, 13, 17, 19`.
`H2` is the open tail.
-/

namespace OMA.R_oeis_a085298_R1

open OMA.S_oeis_a085298

/-- The conjecture on the finite range, with explicit witnesses. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p ≤ 19 → ∃ x : ℕ, 1 ≤ x ∧ (rev10 (p ^ x)).Prime

/-- The open tail. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 19 < p → ∃ x : ℕ, 1 ≤ x ∧ (rev10 (p ^ x)).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a085298.main := by
  intro h1 h2 p hp
  by_cases h : p ≤ 19
  · exact h1 p hp h
  · exact h2 p hp (by omega)

end OMA.R_oeis_a085298_R1
