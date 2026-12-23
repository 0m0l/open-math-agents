import OMAStatements.S_mo_254545

theorem OMA.solution : type_of% @OMA.S_mo_254545.main := by
  intro a τ ξ ha
  refine ⟨?_, by ring⟩
  intro h
  have hξ : ξ = 0 := by
    by_contra hne
    have hpos : 0 < ξ ^ 2 := sq_pos_of_ne_zero hne
    nlinarith [sq_nonneg τ]
  subst hξ
  exact ⟨by nlinarith, rfl⟩
