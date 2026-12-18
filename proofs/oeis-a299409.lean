import OMAStatements.S_oeis_a299409

open OMA.S_oeis_a299409 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a299409.main) := by
  grind [leastNew, step, placed, a, b, c, d, e]
