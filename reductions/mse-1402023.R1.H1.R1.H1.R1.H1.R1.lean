import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1
import Mathlib

/-! Odd exponent of 2. For `n = 2 ^ a * r ^ 2` with `r` odd, the divisor count is
`(a + 1) * σ 0 (r ^ 2)`, the divisor sum is `(2 ^ (a + 1) - 1) * σ 1 (r ^ 2)`, and the right
side factors through the coprime powers of `2` and `r`. The two hypotheses state the
identity in this explicit form: `r = 1` (a pure power of 2) and `r > 1`. -/

-- Credit: @bigdegenenergy

namespace OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem sigma_two_pow (b : ℕ) : σ 1 (2 ^ b) = 2 ^ (b + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
  have h := geom_sum_mul_add (1 : ℕ) (b + 1)
  simp only [Nat.reduceAdd, mul_one] at h
  omega

/-- Pure power of 2: `n = 2 ^ a` with `a` odd. -/
def H1 : Prop :=
  ∀ a : ℕ, Odd a →
    σ 1 ((2 ^ (a + 1) - 1) ^ (a + 1)) = (2 ^ (a + 2) - 1) * (2 ^ (a * (a + 1) + 1) - 1) →
    False

/-- Odd part `r ^ 2` with `r > 1` odd, identity in explicit form with
`k = (a + 1) * σ 0 (r ^ 2)`. -/
def H2 : Prop :=
  ∀ a r : ℕ, Odd a → Odd r → 1 < r →
    σ 1 (((2 ^ (a + 1) - 1) * σ 1 (r ^ 2)) ^ ((a + 1) * σ 0 (r ^ 2))) =
      (2 ^ ((a + 1) * σ 0 (r ^ 2) + 1) - 1) *
        ((2 ^ (a * ((a + 1) * σ 0 (r ^ 2)) + 1) - 1) *
          σ 1 (r ^ (2 * ((a + 1) * σ 0 (r ^ 2))))) →
    False

theorem main : H1 → H2 → OMA.R_mse_1402023_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2
  unfold OMA.R_mse_1402023_R1_H1_R1_H1_R1.H1
  intro n a r ha hr hn hid
  subst hn
  have h2r : Nat.Coprime 2 r := Nat.coprime_two_left.mpr hr
  have hcop : Nat.Coprime (2 ^ a) (r ^ 2) := Nat.Coprime.pow a 2 h2r
  have hk : σ 0 (2 ^ a * r ^ 2) = (a + 1) * σ 0 (r ^ 2) := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      ArithmeticFunction.sigma_zero_apply_prime_pow Nat.prime_two]
  have hs : σ 1 (2 ^ a * r ^ 2) = (2 ^ (a + 1) - 1) * σ 1 (r ^ 2) := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_two_pow]
  have hp : ∀ K : ℕ, σ 1 ((2 ^ a * r ^ 2) ^ K) =
      (2 ^ (a * K + 1) - 1) * σ 1 (r ^ (2 * K)) := by
    intro K
    rw [mul_pow, ← pow_mul, ← pow_mul,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (Nat.Coprime.pow (a * K) (2 * K) h2r), sigma_two_pow]
  rw [hk, hs, hp] at hid
  rcases Nat.lt_or_ge 1 r with hr1 | hr1
  · exact h2 a r ha hr hr1 hid
  · have hr0 : r ≠ 0 := by
      rintro rfl
      exact Nat.not_odd_zero hr
    have hr1' : r = 1 := by omega
    subst hr1'
    have e0 : σ 0 (1 ^ 2) = 1 := by
      rw [one_pow]; exact ArithmeticFunction.isMultiplicative_sigma.map_one
    have e1 : σ 1 (1 ^ 2) = 1 := by
      rw [one_pow]; exact ArithmeticFunction.isMultiplicative_sigma.map_one
    have e2 : σ 1 (1 ^ (2 * ((a + 1) * 1))) = 1 := by
      rw [one_pow]; exact ArithmeticFunction.isMultiplicative_sigma.map_one
    rw [e0, e1, e2] at hid
    simp only [mul_one] at hid
    apply h1 a ha
    rw [show a + 2 = a + 1 + 1 by ring]
    exact hid

end OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1
