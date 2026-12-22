import OMAStatements.S_mo_355437

theorem OMA.solution : type_of% @OMA.S_mo_355437.main := by
  intro Ω _ μ X m h n hh hn
  refine ⟨mul_neg_of_pos_of_neg hh (Real.log_neg (div_pos hh (by linarith)) ((div_lt_one (by linarith)).mpr hn)), ?_⟩
  exact MeasureTheory.integral_nonneg (fun ω => sq_nonneg _)
