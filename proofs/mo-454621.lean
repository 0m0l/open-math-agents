import OMAStatements.S_mo_454621

theorem OMA.solution : type_of% @OMA.S_mo_454621.main := by
  intro t
  simp only [t]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 := Real.sqrt_nonneg 2
  have hlo : 1 < Real.sqrt 2 := by nlinarith
  have hhi : Real.sqrt 2 < 2 := by nlinarith
  refine ⟨by linarith, by linarith, ?_, by ring⟩
  rw [eq_div_iff (by linarith)]
  linear_combination h2
