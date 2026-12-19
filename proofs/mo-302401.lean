import OMAStatements.S_mo_302401

open OMA.S_mo_302401 in
theorem OMA.solution : type_of% @OMA.S_mo_302401.main := by
  grind [checkValue, betValue]
