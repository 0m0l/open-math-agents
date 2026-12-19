import OMAStatements.S_mo_387200

theorem OMA.solution : type_of% @OMA.S_mo_387200.main := by
  intro K V _ _ _ _ _ f
  exact f.exists_isNilpotent_isSemisimple
