import OMAReductions.R_oeis_a128318_R2
import Mathlib
open Finset Filter PowerSeries OMA.S_oeis_a128318

theorem OMA.solution : OMA.R_oeis_a128318_R2.H1 := by
  intro m k r
  rw [OMA.S_oeis_a128318.trunc, map_add, coeff_one, if_neg (Nat.succ_ne_zero r),
    zero_add, mul_assoc, coeff_C_mul, coeff_succ_X_mul, pow_two, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
