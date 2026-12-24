import OMAStatements.S_mo_285768

open OMA.S_mo_285768

theorem OMA.solution : type_of% @OMA.S_mo_285768.main := by
  intro X Y S f g _ _ _ _
  have : AlgebraicGeometry.UniversallyClosed g := .of_comp_surjective f g
  refine ⟨⟨⟩, fun _ ↦ connectedSpace_iff_univ.mpr ?_⟩
  rw [← f.surjective.range_eq]
  exact isConnected_range f.continuous
