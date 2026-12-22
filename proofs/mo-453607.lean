import OMAStatements.S_mo_453607
import Mathlib

open OMA.S_mo_453607

theorem OMA.solution : type_of% @OMA.S_mo_453607.main := by
  intro i
  have h : (rays i).det = -1 := by
    simp [rays, Matrix.det_fin_two]
  exact ⟨h, (Matrix.isUnit_iff_isUnit_det _).2 (by simp [h])⟩
