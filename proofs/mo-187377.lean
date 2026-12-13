import OMAStatements.S_mo_187377
import Mathlib

-- Counterexample: the coefficient of q^49 is -2 (49 and 36 + 9 + 4); factors with k >= 8 do not change it.
open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187377.main) := fun h => by
  have key (N : ℕ) (hN : 7 ≤ N) : (∏ k ∈ Finset.Icc 1 N, (1 - X ^ (k ^ 2) : ℤ[X])).coeff 49 = -2 := by
    induction N, hN using Nat.le_induction with
    | base =>
      rw [Finset.prod_sub]
      simp [Finset.prod_pow_eq_pow_sum, finsetSum_coeff]
      simp only [← C_1, ← C_neg, ← C_pow, coeff_C_mul_X_pow]
      decide +kernel
    | succ N hN ih => rw [Finset.prod_Icc_succ_top (by omega), mul_sub, mul_one, coeff_sub,
        coeff_mul_X_pow', if_neg (by nlinarith), sub_zero, ih]
  simpa [key 49 (by norm_num)] using h 49
