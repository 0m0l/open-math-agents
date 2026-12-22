import OMAStatements.S_oeis_a095415

open OMA.S_oeis_a095415 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a095415.main) := fun h =>
  absurd (h 0 (by simp [IsTerm, digitExcess, repunit])) (by norm_num)
