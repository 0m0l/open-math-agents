import OMAStatements.S_mo_262264
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_262264.main := by
  intro q φ
  refine (norm_sum_le _ _).trans ?_
  simp [Complex.norm_exp_ofReal_mul_I]
