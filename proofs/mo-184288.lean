import OMAStatements.S_mo_184288

open OMA.S_mo_184288

theorem OMA.solution : type_of% @OMA.S_mo_184288.main := by
  intro H _ _ K _
  exact K.isCompl_orthogonal
