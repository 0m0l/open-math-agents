import OMAStatements.S_mo_377374
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_377374.main := by
  intro K _ A F hd hF
  have h0 : F 0 0 ≠ 0 := by
    intro h; apply hd; simp [Matrix.det_fin_two, h, hF]
  constructor
  · rintro ⟨V, hV, h⟩
    have : V = -(A*F) := eq_neg_of_add_eq_zero_left h
    subst this
    simp [Matrix.mul_apply, Fin.sum_univ_two, hF] at hV
    exact hV.resolve_right h0
  · intro hA
    exact ⟨-(A*F), by simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hF], by simp⟩
