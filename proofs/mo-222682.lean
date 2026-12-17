import OMAStatements.S_mo_222682
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_222682.main := by
  intro a b c d h1 h2 h3 h4 h5
  by_cases hs : a + d = 0
  · have hd : d = -a := by linear_combination hs
    subst hd
    have h2' : (2:ℂ) = 0 := by linear_combination -h1 - h5
    norm_num at h2'
  · have hb : b = 0 := (mul_eq_zero.mp h2).resolve_right hs
    have hc : c = 0 := (mul_eq_zero.mp h3).resolve_right hs
    subst hb hc
    have hf : (a - 1) * (a + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp hf with ha | ha
    · have ha' : a = 1 := by linear_combination ha
      subst ha'
      left
      refine ⟨rfl, rfl, rfl, ?_⟩
      linear_combination h5
    · have ha' : a = -1 := by linear_combination ha
      subst ha'
      right
      refine ⟨rfl, rfl, rfl, ?_⟩
      linear_combination -h5
