import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-! Prime half-exponent `450 ≤ t < 500` with composite `2 ^ t - 1`. Isolate `t = 487`: there
`2 ^ 487 - 1` or `2 ^ 487 + 1` has a 388-bit prime factor `p` whose `p - 1` has an unfactored
110-digit cofactor, so a Lucas certificate is not yet available. The other values have complete
Lucas certificate chains. -/

-- Credit: @bigdegenenergy

namespace OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Prime half-exponent `450 ≤ t < 487` with composite `2 ^ t - 1`. -/
def H1 : Prop :=
  ∀ t : ℕ, 450 ≤ t → t < 487 → Odd t → t.Prime → ¬ (2 ^ t - 1).Prime →
    let A := 2 ^ t - 1
    let B := (2 ^ t + 1) / 3
    let poly (p e r : ℕ) :=
      1 + (p + p ^ 2) * ∑ j ∈ Finset.range r, e.choose (j + 1) * (p ^ 2 - 1) ^ j
    let product (b r : ℕ) := ∏ p ∈ b.primeFactors, poly p (b.factorization p * t) r
    let r := (2 * t + 2) / 3
    product (2 ^ (2 * t) - 1) 5 % 2 ^ min 16 (2 * t + 1) = 1 →
    (poly 3 t r * product A r * product B r) % 2 ^ (2 * t + 1) ≠ 1

/-- Half-exponent `t = 487`. -/
def H2 : Prop :=
  ∀ t : ℕ, 487 ≤ t → t < 488 → Odd t → t.Prime → ¬ (2 ^ t - 1).Prime →
    let A := 2 ^ t - 1
    let B := (2 ^ t + 1) / 3
    let poly (p e r : ℕ) :=
      1 + (p + p ^ 2) * ∑ j ∈ Finset.range r, e.choose (j + 1) * (p ^ 2 - 1) ^ j
    let product (b r : ℕ) := ∏ p ∈ b.primeFactors, poly p (b.factorization p * t) r
    let r := (2 * t + 2) / 3
    product (2 ^ (2 * t) - 1) 5 % 2 ^ min 16 (2 * t + 1) = 1 →
    (poly 3 t r * product A r * product B r) % 2 ^ (2 * t + 1) ≠ 1

/-- Prime half-exponent `488 ≤ t < 500` with composite `2 ^ t - 1`. -/
def H3 : Prop :=
  ∀ t : ℕ, 488 ≤ t → t < 500 → Odd t → t.Prime → ¬ (2 ^ t - 1).Prime →
    let A := 2 ^ t - 1
    let B := (2 ^ t + 1) / 3
    let poly (p e r : ℕ) :=
      1 + (p + p ^ 2) * ∑ j ∈ Finset.range r, e.choose (j + 1) * (p ^ 2 - 1) ^ j
    let product (b r : ℕ) := ∏ p ∈ b.primeFactors, poly p (b.factorization p * t) r
    let r := (2 * t + 2) / 3
    product (2 ^ (2 * t) - 1) 5 % 2 ^ min 16 (2 * t + 1) = 1 →
    (poly 3 t r * product A r * product B r) % 2 ^ (2 * t + 1) ≠ 1

theorem main : H1 → H2 → H3 → OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 t ht hlt hto htp hmc
  by_cases hs : t < 487
  · exact h1 t ht hs hto htp hmc
  · by_cases hs' : t < 488
    · exact h2 t (by omega) hs' hto htp hmc
    · exact h3 t (by omega) hlt hto htp hmc

end OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
