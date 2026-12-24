import OMAStatements.S_mo_487232
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487232.main := by
  intro n u hu
  have h := (isPathConnected_univ (X := EuclideanSpace ℝ (Fin n))).image
    (f := fun x => (x, u x)) (by fun_prop)
  convert h using 1
  ext ⟨a, b⟩
  simp [eq_comm]
