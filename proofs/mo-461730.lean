import OMAStatements.S_mo_461730

theorem OMA.solution : type_of% @OMA.S_mo_461730.main := by
  intro X h
  exact ⟨{ X with h11 := X.h12, h12 := X.h11, h11_pos := h }, rfl, rfl⟩
