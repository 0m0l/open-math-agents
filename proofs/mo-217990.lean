import OMAStatements.S_mo_217990
import Mathlib

open OMA.S_mo_217990


theorem OMA.solution : type_of% @OMA.S_mo_217990.main := by
  constructor
  · intro x
    unfold fluxThreeHalves flux3
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx, if_pos (mul_nonneg hx hx), Real.sqrt_mul_self hx]
    · rw [abs_of_neg hx, if_neg (by nlinarith), show -(x * -x) = (-x)*(-x) by ring,
        Real.sqrt_mul_self (by linarith), neg_neg]
  · intro y
    unfold fluxThreeHalves flux3
    split_ifs with hy
    · rw [abs_of_nonneg (Real.sqrt_nonneg y), Real.mul_self_sqrt hy]
    · push_neg at hy
      rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), neg_mul, Real.mul_self_sqrt (by linarith), neg_neg]
