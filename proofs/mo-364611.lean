import OMAStatements.S_mo_364611

theorem OMA.solution : type_of% @OMA.S_mo_364611.main := by
  exact ⟨Empty, Empty, inferInstance, inferInstance, id,
    inferInstance, inferInstance, inferInstance, .id,
    inferInstance, inferInstance, fun y => y.elim⟩
