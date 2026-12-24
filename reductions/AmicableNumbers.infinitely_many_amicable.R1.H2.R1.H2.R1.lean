import OMAReductions.R_AmicableNumbers_infinitely_many_amicable_R1_H2_R1
import Mathlib

/-!
  Threshold split for H2 of AmicableNumbers.infinitely_many_amicable.R1.H2.R1 at N = 1077890.
  For 1000000 < N ≤ 1077890, the amicable pair (1077890, 1099390) with
  1077890 = 2 * 5 * 11 * 41 * 239 and 1099390 = 2 * 5 * 17 * 29 * 223 witnesses H1.
  The leftover is the same statement for N > 1077890.
-/

namespace OMA.R_AmicableNumbers_infinitely_many_amicable_R1_H2_R1_H2_R1

open scoped ArithmeticFunction.sigma

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  simpa using ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp

private lemma sigma_mul_prime {a p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ a) :
    σ 1 (a * p) = σ 1 a * (p + 1) := by
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime ((hp.coprime_iff_not_dvd.mpr hnd).symm),
      sigma_prime hp]

private lemma sigma_1077890 : σ 1 1077890 = 1077890 + 1099390 := by
  rw [show (1077890 : ℕ) = 4510 * 239 by norm_num,
      sigma_mul_prime (by norm_num) (by norm_num),
      show (4510 : ℕ) = 110 * 41 by norm_num,
      sigma_mul_prime (by norm_num) (by norm_num),
      show (110 : ℕ) = 10 * 11 by norm_num,
      sigma_mul_prime (by norm_num) (by norm_num),
      show (10 : ℕ) = 2 * 5 by norm_num,
      sigma_mul_prime (by norm_num) (by norm_num),
      sigma_prime (by norm_num)]

private lemma sigma_1099390 : σ 1 1099390 = 1077890 + 1099390 := by
  rw [show (1099390 : ℕ) = 4930 * 223 by norm_num,
      sigma_mul_prime (by norm_num) (by norm_num),
      show (4930 : ℕ) = 170 * 29 by norm_num,
      sigma_mul_prime (by norm_num) (by norm_num),
      show (170 : ℕ) = 10 * 17 by norm_num,
      sigma_mul_prime (by norm_num) (by norm_num),
      show (10 : ℕ) = 2 * 5 by norm_num,
      sigma_mul_prime (by norm_num) (by norm_num),
      sigma_prime (by norm_num)]

def H1 : Prop :=
  ∀ N : ℕ, 1000000 < N → N ≤ 1077890 →
    ∃ a b : ℕ, N ≤ a ∧ a ≠ b ∧ σ 1 a = a + b ∧ σ 1 b = a + b

def H2 : Prop :=
  ∀ N : ℕ, 1077890 < N →
    ∃ a b : ℕ, N ≤ a ∧ a ≠ b ∧ σ 1 a = a + b ∧ σ 1 b = a + b

theorem H1_holds : H1 := by
  intro N _ hN
  exact ⟨1077890, 1099390, hN, by omega, sigma_1077890, sigma_1099390⟩

theorem main : H1 → H2 → OMA.R_AmicableNumbers_infinitely_many_amicable_R1_H2_R1.H2 := by
  intro h1 h2 N hgt
  rcases Nat.lt_or_ge 1077890 N with h | h
  · exact h2 N h
  · exact h1 N hgt h

end OMA.R_AmicableNumbers_infinitely_many_amicable_R1_H2_R1_H2_R1
