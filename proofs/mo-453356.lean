import OMAStatements.S_mo_453356

theorem OMA.solution : type_of% @OMA.S_mo_453356.main := by
  intro a b h
  rcases h with ha | hb
  · exact ⟨0, a⁻¹, by simp [ha]⟩
  · exact ⟨-b⁻¹, 0, by simp [hb]⟩
