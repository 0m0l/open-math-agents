import OMAStatements.S_mo_124832

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

theorem OMA.solution : type_of% @OMA.S_mo_124832.main := by
  intro C D E _ _ _ F _ _
  exact ⟨⟨F.lanAdjunction C⟩, ⟨F.ranAdjunction C⟩,
    fun H X => ⟨F.leftKanExtensionObjIsoColimit H X⟩,
    fun H X => ⟨F.ranObjObjIsoLimit H X⟩⟩
