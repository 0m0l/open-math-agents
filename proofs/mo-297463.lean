import OMAStatements.S_mo_297463

theorem OMA.solution : type_of% @OMA.S_mo_297463.main := by
  intro G Ghat _ _ _ _ _ _ f hf
  refine ⟨?_, ?_, ?_⟩
  · intro H hH
    ext x
    change f x ∈ closure (f '' (H : Set G)) ↔ x ∈ (H : Set G)
    have hcl : closure (H : Set G) = f ⁻¹' closure (f '' (H : Set G)) :=
      hf.closure_eq_preimage_closure_image (H : Set G)
    rw [hH.closure_eq] at hcl
    exact Set.ext_iff.mp hcl.symm x
  · intro K hK
    exact Subgroup.topologicalClosure_minimal _ (Subgroup.map_comap_le f K) hK
  · intro H K hK
    constructor
    · intro hle x hx
      exact hle (Subgroup.le_topologicalClosure (H.map f) ⟨x, hx, rfl⟩)
    · intro hle
      refine Subgroup.topologicalClosure_minimal _ ?_ hK
      rintro _ ⟨x, hx, rfl⟩
      exact hle hx
