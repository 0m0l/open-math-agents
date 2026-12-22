import OMAStatements.S_oeis_a266595
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a266595.main) :=
  fun h => absurd (h.2.1 5 (by decide)) (by decide)
