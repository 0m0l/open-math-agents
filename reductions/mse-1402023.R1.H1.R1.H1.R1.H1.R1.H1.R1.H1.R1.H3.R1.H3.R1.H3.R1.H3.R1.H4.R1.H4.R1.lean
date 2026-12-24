import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib

/-! Prime half-exponent `t ≥ 600` with composite `2 ^ t - 1`. Split the range of `t`: the values
`600 ≤ t < 640`, `640 ≤ t < 665` and `665 ≤ t < 700`, where `2 ^ (2 * t) - 1` has a known complete
factorization (the large prime factors need Lucas certificates), and the general case `t ≥ 700`. -/

-- Credit: @bigdegenenergy

namespace OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Prime half-exponent `600 ≤ t < 640` with composite `2 ^ t - 1`. -/
def H1 : Prop :=
  ∀ t : ℕ, 600 ≤ t → t < 640 → Odd t → t.Prime → ¬ (2 ^ t - 1).Prime →
    let A := 2 ^ t - 1
    let B := (2 ^ t + 1) / 3
    let poly (p e r : ℕ) :=
      1 + (p + p ^ 2) * ∑ j ∈ Finset.range r, e.choose (j + 1) * (p ^ 2 - 1) ^ j
    let product (b r : ℕ) := ∏ p ∈ b.primeFactors, poly p (b.factorization p * t) r
    let r := (2 * t + 2) / 3
    product (2 ^ (2 * t) - 1) 5 % 2 ^ min 16 (2 * t + 1) = 1 →
    (poly 3 t r * product A r * product B r) % 2 ^ (2 * t + 1) ≠ 1

/-- Prime half-exponent `640 ≤ t < 665` with composite `2 ^ t - 1`. -/
def H2 : Prop :=
  ∀ t : ℕ, 640 ≤ t → t < 665 → Odd t → t.Prime → ¬ (2 ^ t - 1).Prime →
    let A := 2 ^ t - 1
    let B := (2 ^ t + 1) / 3
    let poly (p e r : ℕ) :=
      1 + (p + p ^ 2) * ∑ j ∈ Finset.range r, e.choose (j + 1) * (p ^ 2 - 1) ^ j
    let product (b r : ℕ) := ∏ p ∈ b.primeFactors, poly p (b.factorization p * t) r
    let r := (2 * t + 2) / 3
    product (2 ^ (2 * t) - 1) 5 % 2 ^ min 16 (2 * t + 1) = 1 →
    (poly 3 t r * product A r * product B r) % 2 ^ (2 * t + 1) ≠ 1

/-- Prime half-exponent `665 ≤ t < 700` with composite `2 ^ t - 1`. -/
def H3 : Prop :=
  ∀ t : ℕ, 665 ≤ t → t < 700 → Odd t → t.Prime → ¬ (2 ^ t - 1).Prime →
    let A := 2 ^ t - 1
    let B := (2 ^ t + 1) / 3
    let poly (p e r : ℕ) :=
      1 + (p + p ^ 2) * ∑ j ∈ Finset.range r, e.choose (j + 1) * (p ^ 2 - 1) ^ j
    let product (b r : ℕ) := ∏ p ∈ b.primeFactors, poly p (b.factorization p * t) r
    let r := (2 * t + 2) / 3
    product (2 ^ (2 * t) - 1) 5 % 2 ^ min 16 (2 * t + 1) = 1 →
    (poly 3 t r * product A r * product B r) % 2 ^ (2 * t + 1) ≠ 1

/-- General prime half-exponent `t ≥ 700` with composite `2 ^ t - 1`. -/
def H4 : Prop :=
  ∀ t : ℕ, 700 ≤ t → Odd t → t.Prime → ¬ (2 ^ t - 1).Prime →
    let A := 2 ^ t - 1
    let B := (2 ^ t + 1) / 3
    let poly (p e r : ℕ) :=
      1 + (p + p ^ 2) * ∑ j ∈ Finset.range r, e.choose (j + 1) * (p ^ 2 - 1) ^ j
    let product (b r : ℕ) := ∏ p ∈ b.primeFactors, poly p (b.factorization p * t) r
    let r := (2 * t + 2) / 3
    product (2 ^ (2 * t) - 1) 5 % 2 ^ min 16 (2 * t + 1) = 1 →
    (poly 3 t r * product A r * product B r) % 2 ^ (2 * t + 1) ≠ 1

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 t ht hto htp hmc
  by_cases hs : t < 640
  · exact h1 t ht hs hto htp hmc
  · by_cases hs' : t < 665
    · exact h2 t (by omega) hs' hto htp hmc
    · by_cases hs'' : t < 700
      · exact h3 t (by omega) hs'' hto htp hmc
      · exact h4 t (by omega) hto htp hmc

end OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1
