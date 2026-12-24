import OMAStatements.S_oeis_a335653

-- Reduction oeis-a335653.R1 of A335653: Smallest prime whose binary expansion has Hamming distance 1 from 2n+1, or 0 if no such prime exists.
-- Credit: @fak3plastic
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a335653_R1

/-- No prime is at Hamming distance one from 2131099. -/
def H1 : Prop :=
  ∀ p j : ℕ, p.Prime → p ^^^ 2131099 ≠ 2 ^ j

/-- Every odd number strictly below 2131099 has a prime at Hamming distance one. -/
def H2 : Prop :=
  ∀ n : ℕ, n < 1065549 → ∃ p j : ℕ, p.Prime ∧ p ^^^ (2 * n + 1) = 2 ^ j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a335653.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a335653_R1
