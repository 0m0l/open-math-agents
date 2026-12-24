import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2
  rw [show (2 ^ (5 + 1) - 1) ^ (5 + 1) = 3 ^ 12 * 7 ^ 6 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      (Nat.Coprime.pow 12 6 (by norm_num)),
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_three,
    ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
  decide
