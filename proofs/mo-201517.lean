import OMAStatements.S_mo_201517
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_201517.main := by
  intro K _ _ f t s h0 h
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num)
  have h4 := h 4 (by norm_num)
  simp [Finset.sum_Icc_succ_top, h0] at h1 h2 h3 h4
  rw [h4, h3, h2, h1]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  field_simp
  ring
