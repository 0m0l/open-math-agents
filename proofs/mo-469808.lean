import OMAStatements.S_mo_469808
import Mathlib

open Real in
-- Machin-like formulas: four are in Mathlib; the last uses arctan_add twice.
theorem OMA.solution : type_of% @OMA.S_mo_469808.main := by
  have e2 : (1 / 2 : ℝ) = 2⁻¹ := by norm_num
  have e3 : (1 / 3 : ℝ) = 3⁻¹ := by norm_num
  have e5 : (1 / 5 : ℝ) = 5⁻¹ := by norm_num
  have e7 : (1 / 7 : ℝ) = 7⁻¹ := by norm_num
  have e239 : (1 / 239 : ℝ) = 239⁻¹ := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e5, e239]; exact four_mul_arctan_inv_5_sub_arctan_inv_239
  · rw [e2, e3]; exact arctan_inv_2_add_arctan_inv_3
  · rw [e2, e7]; exact two_mul_arctan_inv_2_sub_arctan_inv_7
  · rw [e3, e7]; exact two_mul_arctan_inv_3_add_arctan_inv_7
  · rw [arctan_add (by norm_num), arctan_add (by norm_num)]
    have : ((1 / 2 + 1 / 5) / (1 - 1 / 2 * (1 / 5)) + 1 / 8) /
        (1 - (1 / 2 + 1 / 5) / (1 - 1 / 2 * (1 / 5)) * (1 / 8)) = (1 : ℝ) := by norm_num
    rw [this, arctan_one]
