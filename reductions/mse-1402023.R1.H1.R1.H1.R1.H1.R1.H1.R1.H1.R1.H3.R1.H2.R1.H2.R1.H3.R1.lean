import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-! General composite half-exponent `t ≥ 183`. Split the range of `t` again: the composite odd
values `183 ≤ t < 253`, where `2 ^ (2 * t) - 1` has a known complete factorization (the large
prime factors need Lucas certificates), and the general case `t ≥ 253`. -/

-- Credit: @bigdegenenergy

namespace OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Composite half-exponent `183 ≤ t < 253`. -/
def H1 : Prop :=
  ∀ t : ℕ, 183 ≤ t → t < 253 → Odd t → ¬ t.Prime →
    let u := t.minFac
    let v := t / u
    let A := 2 ^ v - 1
    let B := (∑ i ∈ Finset.range u, (2 ^ v) ^ i)
    let C := 2 ^ t + 1
    let poly (p e r : ℕ) :=
      1 + (p + p ^ 2) * ∑ j ∈ Finset.range r, e.choose (j + 1) * (p ^ 2 - 1) ^ j
    let product (b r : ℕ) := ∏ p ∈ b.primeFactors, poly p (b.factorization p * t) r
    let r := (2 * t + 2) / 3
    product (2 ^ (2 * t) - 1) 5 % 2 ^ min 16 (2 * t + 1) = 1 →
    (product A r * product B r * product C r) % 2 ^ (2 * t + 1) ≠ 1

/-- General composite half-exponent `t ≥ 253`. -/
def H2 : Prop :=
  ∀ t : ℕ, 253 ≤ t → Odd t → ¬ t.Prime →
    let u := t.minFac
    let v := t / u
    let A := 2 ^ v - 1
    let B := (∑ i ∈ Finset.range u, (2 ^ v) ^ i)
    let C := 2 ^ t + 1
    let poly (p e r : ℕ) :=
      1 + (p + p ^ 2) * ∑ j ∈ Finset.range r, e.choose (j + 1) * (p ^ 2 - 1) ^ j
    let product (b r : ℕ) := ∏ p ∈ b.primeFactors, poly p (b.factorization p * t) r
    let r := (2 * t + 2) / 3
    product (2 ^ (2 * t) - 1) 5 % 2 ^ min 16 (2 * t + 1) = 1 →
    (product A r * product B r * product C r) % 2 ^ (2 * t + 1) ≠ 1

theorem main : H1 → H2 →
    OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 t ht hto htp
  by_cases hs : t < 253
  · exact h1 t ht hs hto htp
  · exact h2 t (by omega) hto htp

end OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
