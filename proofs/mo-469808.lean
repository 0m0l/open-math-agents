import OMAStatements.S_mo_469808
import Mathlib

open Real

theorem OMA.solution : type_of% @OMA.S_mo_469808.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [one_div] using four_mul_arctan_inv_5_sub_arctan_inv_239
  · rw [arctan_add (by norm_num),
      show ((1 : ℝ) / 2 + 1 / 3) / (1 - 1 / 2 * (1 / 3)) = 1 by norm_num, arctan_one]
  · rw [two_mul_arctan (by norm_num) (by norm_num), sub_eq_add_neg, ← arctan_neg,
      arctan_add (by norm_num),
      show (2 * ((1 : ℝ) / 2) / (1 - (1 / 2) ^ 2) + -(1 / 7)) /
        (1 - 2 * ((1 : ℝ) / 2) / (1 - (1 / 2) ^ 2) * -(1 / 7)) = 1 by norm_num, arctan_one]
  · rw [two_mul_arctan (by norm_num) (by norm_num), arctan_add (by norm_num),
      show (2 * ((1 : ℝ) / 3) / (1 - (1 / 3) ^ 2) + 1 / 7) /
        (1 - 2 * ((1 : ℝ) / 3) / (1 - (1 / 3) ^ 2) * (1 / 7)) = 1 by norm_num, arctan_one]
  · rw [arctan_add (by norm_num), arctan_add (by norm_num),
      show (((1 : ℝ) / 2 + 1 / 5) / (1 - 1 / 2 * (1 / 5)) + 1 / 8) /
        (1 - ((1 : ℝ) / 2 + 1 / 5) / (1 - 1 / 2 * (1 / 5)) * (1 / 8)) = 1 by norm_num, arctan_one]
