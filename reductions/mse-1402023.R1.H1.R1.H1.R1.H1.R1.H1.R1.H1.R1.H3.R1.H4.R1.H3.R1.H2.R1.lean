import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
import Mathlib

/-! Prime half-exponent `t ≥ 1277` with Mersenne prime `2 ^ t - 1`. Split off `1277 ≤ t < 1279`
(here `2 ^ 1277 - 1` has no known factor, but it fails a Fermat test) from the general case
`t ≥ 1279`, which starts at the Mersenne prime `2 ^ 1279 - 1`. -/

-- Credit: @bigdegenenergy

namespace OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Range `1277 ≤ t < 1279`. -/
def H1 : Prop :=
  ∀ t : ℕ, 1277 ≤ t → t < 1279 → Odd t → t.Prime → (2 ^ t - 1).Prime →
    ¬ ((2 ^ t + 1) / 3).Prime →
    let B := (2 ^ t + 1) / 3
    let poly (p e r : ℕ) :=
      1 + (p + p ^ 2) * ∑ j ∈ Finset.range r, e.choose (j + 1) * (p ^ 2 - 1) ^ j
    let product (b r : ℕ) := ∏ p ∈ b.primeFactors, poly p (b.factorization p * t) r
    let r := (2 * t + 2) / 3
    product (2 ^ (2 * t) - 1) 5 % 2 ^ min 16 (2 * t + 1) = 1 →
    (poly 3 t r * poly (2 ^ t - 1) t r * product B r) % 2 ^ (2 * t + 1) ≠ 1

/-- General case `t ≥ 1279`. -/
def H2 : Prop :=
  ∀ t : ℕ, 1279 ≤ t → Odd t → t.Prime → (2 ^ t - 1).Prime →
    ¬ ((2 ^ t + 1) / 3).Prime →
    let B := (2 ^ t + 1) / 3
    let poly (p e r : ℕ) :=
      1 + (p + p ^ 2) * ∑ j ∈ Finset.range r, e.choose (j + 1) * (p ^ 2 - 1) ^ j
    let product (b r : ℕ) := ∏ p ∈ b.primeFactors, poly p (b.factorization p * t) r
    let r := (2 * t + 2) / 3
    product (2 ^ (2 * t) - 1) 5 % 2 ^ min 16 (2 * t + 1) = 1 →
    (poly 3 t r * poly (2 ^ t - 1) t r * product B r) % 2 ^ (2 * t + 1) ≠ 1

theorem main : H1 → H2 →
    OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro h1 h2 t ht hto htp hqm hpm
  by_cases hs : t < 1279
  · exact h1 t ht hs hto htp hqm hpm
  · exact h2 t (by omega) hto htp hqm hpm

end OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
