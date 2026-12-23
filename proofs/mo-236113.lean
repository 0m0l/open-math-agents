import OMAStatements.S_mo_236113

theorem OMA.solution : type_of% @OMA.S_mo_236113.main := by
  intro K _ _
  exact ⟨inferInstance, IsAlgClosed.splits, IsAlgClosed.exists_root⟩
