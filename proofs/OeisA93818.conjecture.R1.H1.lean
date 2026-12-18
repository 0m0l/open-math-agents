import OMAReductions.R_OeisA93818_conjecture_R1

theorem OMA.solution : OMA.R_OeisA93818_conjecture_R1.H1 := by
  intro p _ _ _
  interval_cases p <;> try (norm_num at *; done)
  exacts [⟨7, by norm_num, by decide +kernel⟩, ⟨20, by norm_num, by decide +kernel⟩,
    ⟨42, by norm_num, by decide +kernel⟩, ⟨77, by norm_num, by decide +kernel⟩,
    ⟨156, by norm_num, by decide +kernel⟩]
