import OMAReductions.R_oeis_a191363_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a191363_R1_H1_R1_H2_R2

open ArithmeticFunction

/-- For exponent one the divisor-sum equation determines the special prime
    from the square part. Rule out that equation under the remaining conditions. -/
def H1 : Prop := ∀ p w : ℕ, Odd (p * w ^ 2) →
    (¬ ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ p * w ^ 2 = q ^ f) →
    p.Prime → p % 8 = 3 → Nat.Coprime p w →
    (p : ℤ) * (2 * (w : ℤ) ^ 2 - (sigma 1 (w ^ 2) : ℤ)) ≠
      (sigma 1 (w ^ 2) : ℤ) + 2

/-- For higher exponents, only the full prime-power congruence case survives. -/
def H2 : Prop := ∀ u p e w : ℕ, 1 < u → Odd u →
    (¬ ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ u = q ^ f) →
    p.Prime → p % 8 = 3 → e % 4 = 1 → 5 ≤ e → Nat.Coprime p w →
    u = p ^ e * w ^ 2 →
    (p : ℤ) ^ e ∣ ((sigma 1 (w ^ 2) : ℤ) - 2 * ((p : ℤ) - 1)) →
    sigma 1 u + 2 ≠ 2 * u

theorem main : H1 → H2 → OMA.R_oeis_a191363_R1_H1_R1.H2 := by
  intro h1 h2 u p e w hu ho hn hp hp8 he4 hc hue heq
  have hprod : sigma 1 (p ^ e) * sigma 1 (w ^ 2) + 2 =
      2 * p ^ e * w ^ 2 := by
    simpa [hue, isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.pow e 2 hc),
      mul_assoc] using heq
  have hz : (sigma 1 (p ^ e) : ℤ) * (sigma 1 (w ^ 2) : ℤ) + 2 =
      2 * (p : ℤ) ^ e * (w : ℤ) ^ 2 := by exact_mod_cast hprod
  by_cases he : e = 1
  · subst e
    have hsum : sigma 1 (p ^ 1) = p + 1 := by
      rw [sigma_one_apply_prime_pow hp]
      simp [Finset.sum_range_succ, add_comm]
    rw [hsum] at hz
    push_cast at hz
    simp only [pow_one] at hz hue
    apply h1 p w (hue ▸ ho) (hue ▸ hn) hp hp8 hc
    linear_combination -hz
  · have hsum : (sigma 1 (p ^ e) : ℤ) * ((p : ℤ) - 1) =
        (p : ℤ) ^ e * (p : ℤ) - 1 := by
      rw [sigma_one_apply_prime_pow hp]
      push_cast
      rw [geom_sum_mul, pow_succ]
    have hm := congrArg (fun z : ℤ => z * (sigma 1 (w ^ 2) : ℤ)) hsum
    have hq := congrArg (fun z : ℤ => z * ((p : ℤ) - 1)) hz
    have hpower : (sigma 1 (w ^ 2) : ℤ) - 2 * ((p : ℤ) - 1) =
        (p : ℤ) ^ e *
          ((p : ℤ) * (sigma 1 (w ^ 2) : ℤ) - 2 * ((p : ℤ) - 1) * (w : ℤ) ^ 2) := by
      linear_combination hm - hq
    exact h2 u p e w hu ho hn hp hp8 he4 (by omega) hc hue ⟨_, hpower⟩ heq

end OMA.R_oeis_a191363_R1_H1_R1_H2_R2
