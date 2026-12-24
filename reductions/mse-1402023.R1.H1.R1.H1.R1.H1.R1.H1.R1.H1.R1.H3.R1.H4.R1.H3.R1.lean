import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
import Mathlib

/-! Prime half-exponent `t ≥ 700` with Mersenne prime `2 ^ t - 1`. There is no Mersenne prime
`2 ^ t - 1` with `700 ≤ t < 1277`: every such `2 ^ t - 1` with `t` prime has a known factor.
Split off this finite range from the general case `t ≥ 1277`. -/

-- Credit: @bigdegenenergy

namespace OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Range `700 ≤ t < 1277`. -/
def H1 : Prop :=
  ∀ t : ℕ, 700 ≤ t → t < 1277 → Odd t → t.Prime → (2 ^ t - 1).Prime →
    ¬ ((2 ^ t + 1) / 3).Prime →
    let B := (2 ^ t + 1) / 3
    let poly (p e r : ℕ) :=
      1 + (p + p ^ 2) * ∑ j ∈ Finset.range r, e.choose (j + 1) * (p ^ 2 - 1) ^ j
    let product (b r : ℕ) := ∏ p ∈ b.primeFactors, poly p (b.factorization p * t) r
    let r := (2 * t + 2) / 3
    product (2 ^ (2 * t) - 1) 5 % 2 ^ min 16 (2 * t + 1) = 1 →
    (poly 3 t r * poly (2 ^ t - 1) t r * product B r) % 2 ^ (2 * t + 1) ≠ 1

/-- General case `t ≥ 1277`. -/
def H2 : Prop :=
  ∀ t : ℕ, 1277 ≤ t → Odd t → t.Prime → (2 ^ t - 1).Prime →
    ¬ ((2 ^ t + 1) / 3).Prime →
    let B := (2 ^ t + 1) / 3
    let poly (p e r : ℕ) :=
      1 + (p + p ^ 2) * ∑ j ∈ Finset.range r, e.choose (j + 1) * (p ^ 2 - 1) ^ j
    let product (b r : ℕ) := ∏ p ∈ b.primeFactors, poly p (b.factorization p * t) r
    let r := (2 * t + 2) / 3
    product (2 ^ (2 * t) - 1) 5 % 2 ^ min 16 (2 * t + 1) = 1 →
    (poly 3 t r * poly (2 ^ t - 1) t r * product B r) % 2 ^ (2 * t + 1) ≠ 1

theorem main : H1 → H2 →
    OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro h1 h2 t ht hto htp hqm hpm
  by_cases hs : t < 1277
  · exact h1 t ht hs hto htp hqm hpm
  · exact h2 t (by omega) hto htp hqm hpm

end OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
