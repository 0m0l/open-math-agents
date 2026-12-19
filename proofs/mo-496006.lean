import OMAStatements.S_mo_496006
import Mathlib

open OMA.S_mo_496006 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496006.main) := by
  intro h
  have h1 := (h 3 (by norm_num) ⟨1, rfl⟩).1 1
  have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  simp [g, Matrix.det_fin_two, cosineMatrix, sineMatrix, e] at h1
  field_simp at h1
  norm_num at h1
