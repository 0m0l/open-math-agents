import OMAStatements.S_mo_262268

open OMA.S_mo_262268 in
theorem OMA.solution : type_of% @OMA.S_mo_262268.main := by
  grind [Dual, negD, orbit, invariant]
