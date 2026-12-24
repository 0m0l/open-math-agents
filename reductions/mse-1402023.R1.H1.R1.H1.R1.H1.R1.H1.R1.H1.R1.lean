import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Case `a % 4 = 1` of the pure power of 2 leaf. Split off the two smallest exponents
`a = 1` and `a = 5`, which are finite computations, from the general case `a ≥ 9`. -/

-- Credit: @bigdegenenergy

namespace OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Exponent `a = 1`: the divisor sum of `3 ^ 2` is not `1` modulo `8`. -/
def H1 : Prop :=
  σ 1 ((2 ^ (1 + 1) - 1) ^ (1 + 1)) % 2 ^ (1 + 2) ≠ 1

/-- Exponent `a = 5`: the divisor sum of `63 ^ 6` is not `1` modulo `2 ^ 7`. -/
def H2 : Prop :=
  σ 1 ((2 ^ (5 + 1) - 1) ^ (5 + 1)) % 2 ^ (5 + 2) ≠ 1

/-- General exponent `a ≥ 9` with `a % 4 = 1`. -/
def H3 : Prop :=
  ∀ a : ℕ, 9 ≤ a → a % 4 = 1 → σ 1 ((2 ^ (a + 1) - 1) ^ (a + 1)) % 2 ^ (a + 2) ≠ 1

theorem main : H1 → H2 → H3 → OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3
  unfold OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1
  intro a ha
  by_cases e1 : a = 1
  · subst e1
    exact h1
  · by_cases e5 : a = 5
    · subst e5
      exact h2
    · exact h3 a (by omega) ha

end OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
