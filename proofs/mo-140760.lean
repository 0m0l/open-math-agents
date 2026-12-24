import OMAStatements.S_mo_140760

open OMA.S_mo_140760

theorem OMA.solution : type_of% @OMA.S_mo_140760.main := by
  intro α _ s
  exact ⟨s.toSignedMeasure_toJordanDecomposition, s.toJordanDecomposition.mutuallySingular⟩
