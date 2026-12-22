import OMAStatements.S_mo_267858
import Mathlib

open Matrix OMA.S_mo_267858

theorem OMA.solution : type_of% @OMA.S_mo_267858.main := by
  refine ⟨by simp [mass, damping, Fin.forall_fin_two], ?_, by simp [stiffness, Fin.forall_fin_two], ?_⟩
  · convert posSemidef_conjTranspose_mul_self !![(1:ℝ), -1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [stiffness, mul_apply]
  rintro ⟨P, ⟨T, hT, hM⟩, _, ⟨S, hS, hK⟩⟩
  have e1 := congrFun₂ hM 0 0
  have e2 := congrFun₂ hM 1 0
  have e3 := congrFun₂ hK 0 0
  have e4 := congrFun₂ hK 1 0
  have e5 := congrFun₂ P.inv_mul 0 0
  simp [mass, stiffness, mul_apply, Fin.sum_univ_two, hT, hS] at e1 e2 e3 e4 e5
  clear hM hK
  rcases eq_or_ne (P 0 0) 0 with h | h <;> simp_all
  exact h (by linear_combination -e4 + (1 - S 0 0) * e2)
