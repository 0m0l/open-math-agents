import OMAStatements.S_oeis_a221834

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a221834.main) := by
  intro h
  have h8 := h 8 (by decide)
  exact absurd h8 (by decide +kernel)
