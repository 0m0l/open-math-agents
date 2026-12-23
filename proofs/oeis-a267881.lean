import OMAStatements.S_oeis_a267881

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a267881.main) :=
  fun H => absurd (H.1 5 (by norm_num)) (by decide +kernel)
