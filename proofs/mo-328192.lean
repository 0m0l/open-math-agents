import OMAStatements.S_mo_328192

open OMA.S_mo_328192

theorem OMA.solution : type_of% @OMA.S_mo_328192.main := by
  intro X _ _
  exact ⟨TopologicalSpace.NoetherianSpace.compactSpace X,
    fun S => TopologicalSpace.NoetherianSpace.isCompact S,
    fun U V _ _ _ _ => TopologicalSpace.NoetherianSpace.isCompact (U ∩ V)⟩
