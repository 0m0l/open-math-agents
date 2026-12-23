import OMAReductions.R_mo_244490_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_244490 (Cell Rotation box pieces move)
open Matrix

theorem OMA.solution : OMA.R_mo_244490_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro R i
  obtain ⟨hU, _⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp R.property
  have h : R.val * (R.val)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℤ).mp hU
  have hd : (R.val * (R.val)ᵀ) i i = (1 : Matrix (Fin 3) (Fin 3) ℤ) i i := by rw [h]
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply_eq] at hd
  simp only [Matrix.transpose_apply] at hd
  linarith [hd]
