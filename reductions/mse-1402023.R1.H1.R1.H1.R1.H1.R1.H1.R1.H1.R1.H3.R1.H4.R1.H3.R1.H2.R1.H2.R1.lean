import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-! Prime half-exponent `t ≥ 1279` with Mersenne prime `2 ^ t - 1`. Split off the Mersenne
prime `t = 1279` (range `1279 ≤ t < 1280`), the range `1280 ≤ t < 2203` (no Mersenne prime
there: each `2 ^ t - 1` has a known factor or fails a Fermat test), and the general case
`t ≥ 2203`, which starts at the next Mersenne prime `2 ^ 2203 - 1`. -/

-- Credit: @bigdegenenergy

namespace OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Range `1279 ≤ t < 1280`. -/
def H1 : Prop :=
  ∀ t : ℕ, 1279 ≤ t → t < 1280 → Odd t → t.Prime → (2 ^ t - 1).Prime →
    ¬ ((2 ^ t + 1) / 3).Prime →
    let B := (2 ^ t + 1) / 3
    let poly (p e r : ℕ) :=
      1 + (p + p ^ 2) * ∑ j ∈ Finset.range r, e.choose (j + 1) * (p ^ 2 - 1) ^ j
    let product (b r : ℕ) := ∏ p ∈ b.primeFactors, poly p (b.factorization p * t) r
    let r := (2 * t + 2) / 3
    product (2 ^ (2 * t) - 1) 5 % 2 ^ min 16 (2 * t + 1) = 1 →
    (poly 3 t r * poly (2 ^ t - 1) t r * product B r) % 2 ^ (2 * t + 1) ≠ 1

/-- Range `1280 ≤ t < 2203`. -/
def H2 : Prop :=
  ∀ t : ℕ, 1280 ≤ t → t < 2203 → Odd t → t.Prime → (2 ^ t - 1).Prime →
    ¬ ((2 ^ t + 1) / 3).Prime →
    let B := (2 ^ t + 1) / 3
    let poly (p e r : ℕ) :=
      1 + (p + p ^ 2) * ∑ j ∈ Finset.range r, e.choose (j + 1) * (p ^ 2 - 1) ^ j
    let product (b r : ℕ) := ∏ p ∈ b.primeFactors, poly p (b.factorization p * t) r
    let r := (2 * t + 2) / 3
    product (2 ^ (2 * t) - 1) 5 % 2 ^ min 16 (2 * t + 1) = 1 →
    (poly 3 t r * poly (2 ^ t - 1) t r * product B r) % 2 ^ (2 * t + 1) ≠ 1

/-- General case `t ≥ 2203`. -/
def H3 : Prop :=
  ∀ t : ℕ, 2203 ≤ t → Odd t → t.Prime → (2 ^ t - 1).Prime →
    ¬ ((2 ^ t + 1) / 3).Prime →
    let B := (2 ^ t + 1) / 3
    let poly (p e r : ℕ) :=
      1 + (p + p ^ 2) * ∑ j ∈ Finset.range r, e.choose (j + 1) * (p ^ 2 - 1) ^ j
    let product (b r : ℕ) := ∏ p ∈ b.primeFactors, poly p (b.factorization p * t) r
    let r := (2 * t + 2) / 3
    product (2 ^ (2 * t) - 1) 5 % 2 ^ min 16 (2 * t + 1) = 1 →
    (poly 3 t r * poly (2 ^ t - 1) t r * product B r) % 2 ^ (2 * t + 1) ≠ 1

theorem main : H1 → H2 → H3 →
    OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 t ht hto htp hqm hpm
  by_cases hs : t < 1280
  · exact h1 t ht hs hto htp hqm hpm
  · by_cases hs' : t < 2203
    · exact h2 t (by omega) hs' hto htp hqm hpm
    · exact h3 t (by omega) hto htp hqm hpm

end OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1
