import OMAStatements.S_oeis_a238879

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a238879.main) :=
  fun h => absurd (h.1 1) (by decide +kernel)
