import OMAStatements.S_mo_328192

open OMA.S_mo_328192

theorem OMA.solution : type_of% @OMA.S_mo_328192.main := by
  intro X _ _
  refine ⟨inferInstance, TopologicalSpace.NoetherianSpace.isCompact, ?_⟩
  intro U V _ _ _ _
  exact TopologicalSpace.NoetherianSpace.isCompact (U ∩ V)
