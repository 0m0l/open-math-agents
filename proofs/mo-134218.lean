import OMAStatements.S_mo_134218

theorem OMA.solution : type_of% @OMA.S_mo_134218.main := by
  refine ⟨fun x => ?_, continuous_abs, not_differentiableAt_abs_zero⟩
  rw [abs_abs]
  have : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
  nlinarith [abs_nonneg x]
