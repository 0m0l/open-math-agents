import OMAStatements.S_mo_421938
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_421938.main := by
  intro x y t hx hy ht k
  refine ⟨by simp [k], ?_⟩
  simp only [k]
  apply div_pos _ (by positivity)
  rw [sub_pos]
  apply Real.exp_lt_exp.mpr
  apply div_lt_div_of_pos_right _ (by positivity)
  nlinarith
