import OMAStatements.S_oeis_a270026

-- Reduction oeis-a270026.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_oeis_a270026_R1

open OMA.S_oeis_a270026

def H1 : Prop := (∀ n : ℕ, 2 ≤ n → a n ≠ 2 → a n ≠ 3 → n = 7 ∨ n = 32767)

def H2 : Prop := a 7 = 7

def H3 : Prop := a 32767 = 5

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a270026.main := by
  intro h1 h2 h3
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3⟩

end OMA.R_oeis_a270026_R1
