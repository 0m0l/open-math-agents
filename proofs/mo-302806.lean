import OMAStatements.S_mo_302806
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_302806.main := by
  intro t s x y
  have h := Real.cosh_sq_sub_sinh_sq t
  refine ⟨by linear_combination (x^2-y^2)*h, by rw [Real.cosh_add, Real.sinh_add]; ring, by rw [Real.cosh_add, Real.sinh_add]; ring⟩
