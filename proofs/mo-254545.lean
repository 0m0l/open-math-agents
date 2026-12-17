import OMAStatements.S_mo_254545

theorem OMA.solution : type_of% @OMA.S_mo_254545.main := by
  intro a τ ξ ha
  refine ⟨fun h => ?_, by ring⟩
  have hξ : ξ^2 = 0 := by nlinarith [sq_nonneg τ, sq_nonneg ξ]
  have hτ : τ^2 = 0 := by nlinarith [sq_nonneg τ, sq_nonneg ξ]
  exact ⟨(pow_eq_zero_iff two_ne_zero).mp hτ, (pow_eq_zero_iff two_ne_zero).mp hξ⟩
