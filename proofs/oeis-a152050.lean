import OMAStatements.S_oeis_a152050

-- At n = p = 2, a lower twin prime would have to be smaller than 2.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a152050.main) := by
  exact fun h ↦ absurd (h 2 2) (by decide)
