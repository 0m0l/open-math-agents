import OMAStatements.S_mo_239833

theorem OMA.solution : type_of% @OMA.S_mo_239833.main := by
  intro a q x b hq
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  rw [show ((a : ℝ)/(q : ℝ))*(x+q)+b = ((a : ℝ)/(q : ℝ))*x+b+a by field_simp; ring]
  exact Int.fract_add_intCast _ _
