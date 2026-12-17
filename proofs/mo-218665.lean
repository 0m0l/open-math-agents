import OMAStatements.S_mo_218665
import Mathlib
open OMA.S_mo_218665
theorem OMA.solution : type_of% @OMA.S_mo_218665.main := by
  intro a b ha hb
  have h : (L a b * L a b) 0 2 = a * b := by simp [L, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨h, by rw [h]; positivity, fun i => ?_⟩
  fin_cases i <;> simp [L, Fin.sum_univ_three] <;> ring
