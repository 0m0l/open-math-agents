import OMAStatements.S_mo_350703

theorem OMA.solution : type_of% @OMA.S_mo_350703.main := by
  intro a b c d h
  have hac : a*c = 0 := by simpa using h 1 0
  have hbd : b*d = 0 := by simpa using h 0 1
  have hadbc : a*d+b*c = 1 := by
    have he := h 1 1
    simp only [mul_one] at he
    linear_combination he - hac - hbd
  rcases mul_eq_zero.mp hac with ha | hc
  · have hbc : b*c = 1 := by simpa [ha] using hadbc
    have hb : b ≠ 0 := by rintro rfl; simp at hbc
    exact Or.inr ⟨ha, (mul_eq_zero.mp hbd).resolve_left hb, hbc⟩
  · have had : a*d = 1 := by simpa [hc] using hadbc
    have hd : d ≠ 0 := by rintro rfl; simp at had
    exact Or.inl ⟨(mul_eq_zero.mp hbd).resolve_right hd, hc, had⟩
