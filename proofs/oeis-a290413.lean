import OMAStatements.S_oeis_a290413

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a290413.main) :=
  fun H => absurd (H.2 8 (by norm_num)) (by decide +kernel)
