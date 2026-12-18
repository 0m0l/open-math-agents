import OMAStatements.S_mo_350703

-- Problem: mo-350703
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_350703.main := by
  intro a b c d h
  have h1 : a * c = 0 := by have := h 1 0; linarith
  have h2 : b * d = 0 := by have := h 0 1; linarith
  have h3 : a * d + b * c = 1 := by have := h 1 1; linarith
  rcases mul_eq_zero.1 h1 with ha | hc
  · right
    have hbc : b * c = 1 := by rw [ha] at h3; linarith
    rcases mul_eq_zero.1 h2 with hb | hd
    · rw [hb] at hbc; simp at hbc
    · exact ⟨ha, hd, hbc⟩
  · left
    have had : a * d = 1 := by rw [hc] at h3; linarith
    rcases mul_eq_zero.1 h2 with hb | hd
    · exact ⟨hb, hc, had⟩
    · rw [hd] at had; simp at had
