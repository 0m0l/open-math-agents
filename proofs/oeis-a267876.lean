import OMAStatements.S_oeis_a267876
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a267876.main) :=
  fun h => absurd (h.1 5 (by decide)) (by decide)
