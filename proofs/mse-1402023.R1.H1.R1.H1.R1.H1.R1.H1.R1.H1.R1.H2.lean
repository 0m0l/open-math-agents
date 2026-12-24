import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2
  have key : ∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q →
      σ 1 (p ^ a * q ^ b) = (∑ k ∈ Finset.range (a + 1), p ^ k) * ∑ k ∈ Finset.range (b + 1), q ^ k := by
    intro p q a b hp hq hpq
    rw [isMultiplicative_sigma.map_mul_of_coprime (((Nat.coprime_primes hp hq).2 hpq).pow a b),
      sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hq]
  rw [show (2 ^ (5 + 1) - 1) ^ (5 + 1) = 3 ^ 12 * 7 ^ 6 by norm_num,
    key 3 7 12 6 Nat.prime_three (by norm_num) (by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
