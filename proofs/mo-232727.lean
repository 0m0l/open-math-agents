import OMAStatements.S_mo_232727

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_232727.main) := by
  rintro ⟨f, g, h⟩
  have h0 := h 0 0
  have h1 := h 0 1
  simp [OMA.S_mo_232727.coeffs] at h0 h1
  linarith
