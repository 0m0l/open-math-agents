import OMAStatements.S_oeis_a267882
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a267882.main) :=
  fun H => absurd (H.1 5 (by decide)) (by decide)
