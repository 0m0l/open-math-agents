import OMAStatements.S_mo_218665
import Mathlib

/-!
Direct computation: the (0,2) entry of L^2 is a * b, which is positive, and every row
of L sums to zero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_218665.main := by
  intro a b ha hb
  have h : (OMA.S_mo_218665.L a b * OMA.S_mo_218665.L a b) 0 2 = a * b := by
    simp [OMA.S_mo_218665.L, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨h, h ▸ mul_pos ha hb, ?_⟩
  intro i
  fin_cases i <;> simp [OMA.S_mo_218665.L, Fin.sum_univ_three]
