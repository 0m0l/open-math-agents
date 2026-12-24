import OMAStatements.S_mo_236505
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_236505 in
noncomputable def OMA.S_mo_236505.permLaw : JointHistogram where
  density := !![0, 1/4, 0, 0; 0, 0, 0, 1/4; 1/4, 0, 0, 0; 0, 0, 1/4, 0]
  nonnegative := by intro i j; fin_cases i <;> fin_cases j <;> norm_num
  x_uniform := by intro i; fin_cases i <;> simp [Fin.sum_univ_four]
  y_uniform := by intro j; fin_cases j <;> simp [Fin.sum_univ_four]

open OMA.S_mo_236505 in
noncomputable def OMA.S_mo_236505.blockLaw : JointHistogram where
  density := !![1/8, 1/8, 0, 0; 1/8, 1/8, 0, 0; 0, 0, 1/8, 1/8; 0, 0, 1/8, 1/8]
  nonnegative := by intro i j; fin_cases i <;> fin_cases j <;> norm_num
  x_uniform := by intro i; fin_cases i <;> simp [Fin.sum_univ_four] <;> norm_num
  y_uniform := by intro j; fin_cases j <;> simp [Fin.sum_univ_four] <;> norm_num

open OMA.S_mo_236505 in
theorem OMA.solution : type_of% @OMA.S_mo_236505.main := by
  refine ⟨permLaw, blockLaw, ?_, ?_, ?_⟩
  · simp [correlation, permLaw, Fin.sum_univ_four]; norm_num
  · simp [correlation, permLaw, blockLaw, Fin.sum_univ_four]; norm_num
  · simp [mutualInformation, permLaw, blockLaw, Fin.sum_univ_four]
    norm_num
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [h4]
    have := Real.log_pos (show (1:ℝ) < 2 by norm_num)
    linarith
