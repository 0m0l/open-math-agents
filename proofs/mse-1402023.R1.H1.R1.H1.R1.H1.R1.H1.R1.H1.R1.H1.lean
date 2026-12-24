import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1
end OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1
  have e : (2 ^ (1 + 1) - 1) ^ (1 + 1) = 3 ^ 2 := by norm_num
  rw [e, ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_three]
  simp [Finset.sum_range_succ]
