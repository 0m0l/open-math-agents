import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib

/-! General composite half-exponent `t ≥ 49`. Split the range of `t` again: the composite odd
values `49 ≤ t < 101` and `101 ≤ t < 183`, where `2 ^ (2 * t) - 1` has a known complete
factorization (the large prime factors need Lucas certificates), and the general case
`t ≥ 183`. -/

-- Credit: @bigdegenenergy

namespace OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Composite half-exponent `49 ≤ t < 101`. -/
def H1 : Prop :=
  ∀ t : ℕ, 49 ≤ t → t < 101 → Odd t → ¬ t.Prime →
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

/-- Composite half-exponent `101 ≤ t < 183`. -/
def H2 : Prop :=
  ∀ t : ℕ, 101 ≤ t → t < 183 → Odd t → ¬ t.Prime →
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

/-- General composite half-exponent `t ≥ 183`. -/
def H3 : Prop :=
  ∀ t : ℕ, 183 ≤ t → Odd t → ¬ t.Prime →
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

theorem main : H1 → H2 → H3 →
    OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 t ht hto htp
  by_cases hs : t < 101
  · exact h1 t ht hs hto htp
  · by_cases hs' : t < 183
    · exact h2 t (by omega) hs' hto htp
    · exact h3 t (by omega) hto htp

end OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
