import OMAStatements.S_mo_202012
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_202012.main := by
  intro K h
  have ha : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hb]
  have hh := mul_lt_mul_of_pos_right h (mul_pos ha ha)
  field_simp [ne_of_gt ha] at hh
  nlinarith only [hh]
