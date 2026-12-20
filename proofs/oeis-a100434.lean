import OMAStatements.S_oeis_a100434
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a100434.main) :=
  fun h => absurd ((h 0).2.2) (by decide)
