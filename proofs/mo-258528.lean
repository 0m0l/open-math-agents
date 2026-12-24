import OMAStatements.S_mo_258528

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_258528.main := by
  intro C _ _
  refine ⟨?_, ?_, ?_⟩
  · intro X Y f
    exact ⟨(Over.mapPullbackAdj f).rightAdjoint_preservesLimits⟩
  · intro X
    exact ⟨Over.pullbackId⟩
  · intro X Y Z f g
    exact ⟨Over.pullbackComp f g⟩
