import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-! Composite half-exponent `t`. Split the range of `t`: the small composite odd values
`9 ≤ t < 49` (that is 9, 15, 21, 25, 27, 33, 35, 39, 45), where `2 ^ (2 * t) - 1` has a
known factorization with small primes, and the general case `t ≥ 49`. -/

-- Credit: @bigdegenenergy

namespace OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Small composite half-exponent `5 ≤ t < 49`. -/
def H1 : Prop :=
  ∀ t : ℕ, 5 ≤ t → t < 49 → Odd t → ¬ t.Prime →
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

/-- General composite half-exponent `t ≥ 49`. -/
def H2 : Prop :=
  ∀ t : ℕ, 49 ≤ t → Odd t → ¬ t.Prime →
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

theorem main : H1 → H2 → OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 t ht hto htp
  by_cases hs : t < 49
  · exact h1 t ht hs hto htp
  · exact h2 t (by omega) hto htp

end OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
