import OMAStatements.S_mo_202012

theorem OMA.solution : type_of% @OMA.S_mo_202012.main := by
  intro K h
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [div_mul_eq_mul_div, lt_div_iff₀ h2] at h
  rw [sub_lt_iff_lt_add, div_lt_iff₀ h3]
  have : Real.log 3 * (1 + K / Real.log 2) * Real.log 2 = Real.log 3 * (Real.log 2 + K) := by
    field_simp
  nlinarith
