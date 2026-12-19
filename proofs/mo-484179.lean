import OMAStatements.S_mo_484179

open OMA.S_mo_484179

theorem OMA.solution : type_of% @OMA.S_mo_484179.main := by
  intro X tX
  refine ⟨TopologicalSpace.vietoris X, rfl, ?_, ?_⟩
  · intro Y tY f hf
    exact hf.image_vietoris
  · intro u hu
    subst tX
    intro K hK
    exact @IsCompact.nhds_hausdorff_eq_nhds_vietoris X u K hK
