import OMAStatements.S_mo_419545

theorem OMA.solution : type_of% @OMA.S_mo_419545.main := by
  rintro X V ⟨z⟩ _ _ ⟨L, hL, hdim⟩
  have hz := hdim ⟨z, 0⟩
  have hzero : L ⟨z, 0⟩ = ⊥ := (hL _).trans (Submodule.span_zero_singleton ℂ)
  rw [hzero, finrank_bot] at hz
  contradiction
