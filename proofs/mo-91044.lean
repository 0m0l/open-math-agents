import OMAStatements.S_mo_91044

theorem OMA.solution : type_of% @OMA.S_mo_91044.main := by
  intro n A hA
  simpa using hA.sperner
