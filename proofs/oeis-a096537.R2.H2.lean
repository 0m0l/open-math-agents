import OMAReductions.R_oeis_a096537_R2
import Mathlib
open Finset Filter Polynomial OMA.S_oeis_a096537

theorem OMA.solution : OMA.R_oeis_a096537_R2.H2 := by
  intro N m k
  cases m with
  | zero => simp [tower]
  | succ m =>
    rw [tower,expTrunc,← constantCoeff_apply,map_sum,sum_eq_single_of_mem 0 (by simp)]
    · simp
    · intro j _ hj
      rw [← C_mul',map_mul,map_pow]
      simp [zero_pow hj]
