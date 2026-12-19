import OMAStatements.S_mo_179591

theorem OMA.solution : type_of% @OMA.S_mo_179591.main := by
  intro E M _ _ _ _ _ _ _ p ε _ hcompact r hr
  obtain ⟨centers, hsubset, hfinite, hcover⟩ :=
    exists_finite_cover_balls_of_isCompact_closure hcompact hr
  exact ⟨centers, hfinite, hsubset, hcover⟩
