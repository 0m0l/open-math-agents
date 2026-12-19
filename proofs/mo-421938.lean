import OMAStatements.S_mo_421938

theorem OMA.solution : type_of% @OMA.S_mo_421938.main := by
  intro x y t hx hy ht
  dsimp only
  refine ⟨by simp, ?_⟩
  apply div_pos
  · apply sub_pos.mpr
    apply Real.exp_lt_exp.mpr
    have h4t : 0 < 4 * t := by linarith
    rw [div_lt_div_iff_of_pos_right h4t]
    nlinarith
  · exact Real.sqrt_pos.mpr (by positivity)
