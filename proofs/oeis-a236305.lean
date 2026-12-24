import OMAStatements.S_oeis_a236305

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a236305.main) :=
  fun H => absurd (H 1 le_rfl) (by decide)
