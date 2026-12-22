import OMAStatements.S_oeis_a267160

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a267160.main) :=
  fun h => (by norm_num : ¬ (19 : ℚ) = 13 + 11 - 6) (h.1 12 (by decide))
