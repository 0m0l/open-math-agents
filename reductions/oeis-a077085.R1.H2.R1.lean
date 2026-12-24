import OMAReductions.R_oeis_a077085_R1
import Mathlib

/-!
  Threshold split for H2 of oeis-a077085.R1 at b = 1.
  For every b ≤ 1, k = 1 ≥ b satisfies f^[1] 12960 = 16380 < 21504 = f^[2] 12960.
  The leftover is every b > 1.
-/

namespace OMA.R_oeis_a077085_R1_H2_R1
open Function OMA.S_oeis_a077085 ArithmeticFunction

private lemma phi_prime_pow (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    Nat.totient (p ^ k) = p ^ (k - 1) * (p - 1) :=
  Nat.totient_prime_pow hp hk

private lemma sig_prime (p : ℕ) (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [← pow_one p, sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ]; omega

private lemma f_12960 : f 12960 = 16380 := by
  unfold f
  have hsig : sigma 1 12960 = 45738 := by
    rw [show (12960 : ℕ) = 32 * (81 * 5) by norm_num,
        isMultiplicative_sigma.map_mul_of_coprime (by decide),
        isMultiplicative_sigma.map_mul_of_coprime (by decide),
        show (32 : ℕ) = 2 ^ 5 by norm_num, show (81 : ℕ) = 3 ^ 4 by norm_num,
        sigma_one_apply_prime_pow Nat.prime_two,
        sigma_one_apply_prime_pow Nat.prime_three,
        sig_prime 5 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  have hphi : Nat.totient 12960 = 3456 := by
    rw [show (12960 : ℕ) = 32 * (81 * 5) by norm_num,
        Nat.totient_mul (by decide), Nat.totient_mul (by decide),
        show (32 : ℕ) = 2 ^ 5 by norm_num, show (81 : ℕ) = 3 ^ 4 by norm_num,
        phi_prime_pow 2 5 Nat.prime_two (by omega),
        phi_prime_pow 3 4 Nat.prime_three (by omega),
        Nat.totient_prime (by norm_num : (5 : ℕ).Prime)]
    norm_num
  rw [hsig, hphi, show (45738 + 3456 : ℕ) = 2 * (27 * 911) by norm_num,
      Nat.totient_mul (by decide), Nat.totient_mul (by decide),
      show (27 : ℕ) = 3 ^ 3 by norm_num,
      Nat.totient_prime Nat.prime_two,
      phi_prime_pow 3 3 Nat.prime_three (by omega),
      Nat.totient_prime (by norm_num : (911 : ℕ).Prime)]
  norm_num

private lemma f_16380 : f 16380 = 21504 := by
  unfold f
  have hsig : sigma 1 16380 = 61152 := by
    rw [show (16380 : ℕ) = 4 * (9 * (5 * (7 * 13))) by norm_num,
        isMultiplicative_sigma.map_mul_of_coprime (by decide),
        isMultiplicative_sigma.map_mul_of_coprime (by decide),
        isMultiplicative_sigma.map_mul_of_coprime (by decide),
        isMultiplicative_sigma.map_mul_of_coprime (by decide),
        show (4 : ℕ) = 2 ^ 2 by norm_num, show (9 : ℕ) = 3 ^ 2 by norm_num,
        sigma_one_apply_prime_pow Nat.prime_two,
        sigma_one_apply_prime_pow Nat.prime_three,
        sig_prime 5 (by norm_num),
        sig_prime 7 (by norm_num),
        sig_prime 13 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  have hphi : Nat.totient 16380 = 3456 := by
    rw [show (16380 : ℕ) = 4 * (9 * (5 * (7 * 13))) by norm_num,
        Nat.totient_mul (by decide), Nat.totient_mul (by decide),
        Nat.totient_mul (by decide), Nat.totient_mul (by decide),
        show (4 : ℕ) = 2 ^ 2 by norm_num, show (9 : ℕ) = 3 ^ 2 by norm_num,
        phi_prime_pow 2 2 Nat.prime_two (by omega),
        phi_prime_pow 3 2 Nat.prime_three (by omega),
        Nat.totient_prime (by norm_num : (5 : ℕ).Prime),
        Nat.totient_prime (by norm_num : (7 : ℕ).Prime),
        Nat.totient_prime (by norm_num : (13 : ℕ).Prime)]
    norm_num
  rw [hsig, hphi, show (61152 + 3456 : ℕ) = 32 * (3 * 673) by norm_num,
      Nat.totient_mul (by decide), Nat.totient_mul (by decide),
      show (32 : ℕ) = 2 ^ 5 by norm_num,
      phi_prime_pow 2 5 Nat.prime_two (by omega),
      Nat.totient_prime Nat.prime_three,
      Nat.totient_prime (by norm_num : (673 : ℕ).Prime)]
  norm_num

def H1 : Prop :=
  ∀ b : ℕ, b ≤ 1 → ∃ k ≥ b, f^[k] 12960 < f^[k + 1] 12960

def H2 : Prop :=
  ∀ b : ℕ, 1 < b → ∃ k ≥ b, f^[k] 12960 < f^[k + 1] 12960

theorem H1_holds : H1 := by
  intro b hb
  refine ⟨1, hb, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_12960, f_16380]
  norm_num

theorem main : H1 → H2 → OMA.R_oeis_a077085_R1.H2 := by
  intro h1 h2 b
  rcases Nat.lt_or_ge 1 b with h | h
  · exact h2 b h
  · exact h1 b h

end OMA.R_oeis_a077085_R1_H2_R1
