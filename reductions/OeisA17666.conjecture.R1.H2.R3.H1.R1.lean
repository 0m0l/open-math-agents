import OMAReductions.R_OeisA17666_conjecture_R1_H2_R3

-- Reduction OeisA17666.conjecture.R1.H2.R3.H1.R1 of step OeisA17666.conjecture.R1.H2.R3.H1
-- Credit: @EN1AK

namespace OMA.R_OeisA17666_conjecture_R1_H2_R3_H1_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Classical parity theorem: an odd natural number with oddly many divisors, counted with
multiplicity by their sum being odd, is a square. -/
def H1 : Prop := ∀ b : ℕ, Odd b → Odd (σ 1 b) → IsSquare b

/-- The remaining square case of odd multipliers. -/
def H2 : Prop := ∀ b k : ℕ, 1 < b → Odd b → 3 ≤ k → Odd k →
  8 ≤ b.primeFactors.card → IsSquare b → σ 1 b ≠ k * b

theorem main : H1 → H2 → OMA.R_OeisA17666_conjecture_R1_H2_R3.H1 := by
  intro hparity hsquare b k hb hbodd hk hkodd hcard heq
  refine hsquare b k hb hbodd hk hkodd hcard ?_ heq
  apply hparity b hbodd
  rw [heq]
  exact hkodd.mul hbodd

end OMA.R_OeisA17666_conjecture_R1_H2_R3_H1_R1
