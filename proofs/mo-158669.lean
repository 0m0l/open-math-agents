import OMAStatements.S_mo_158669
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_158669.main := by
  intro n A
  exact ⟨Matrix.isHermitian_conjTranspose_mul_self A, Matrix.isHermitian_mul_conjTranspose_self A⟩
