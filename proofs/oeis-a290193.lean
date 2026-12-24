import OMAStatements.S_oeis_a290193

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a290193.main) :=
  fun H => absurd (H.1 4 (by norm_num)) (by decide +kernel)
