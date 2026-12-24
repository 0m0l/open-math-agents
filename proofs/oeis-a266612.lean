import OMAStatements.S_oeis_a266612

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a266612.main) :=
  fun H => absurd (H.2.1 4 (by decide)) (by decide +kernel)
