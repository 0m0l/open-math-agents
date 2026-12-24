import OMAStatements.S_mo_495931

open OMA.S_mo_495931

theorem OMA.solution : type_of% @OMA.S_mo_495931.main := by
  intro G _ _ _
  refine ⟨⟨?_⟩, isClosed_connectedComponent, ?_⟩
  · intro n hn g
    change g * n * g⁻¹ ∈ connectedComponent (1 : G)
    change n ∈ connectedComponent (1 : G) at hn
    simpa using (IsTopologicalGroup.continuous_conj g).mapsTo_connectedComponent
      (1 : G) hn
  · intro φ hφ hsymm
    apply Set.Subset.antisymm
    · simpa only [map_one] using hφ.image_connectedComponent_subset (1 : G)
    · intro x hx
      refine ⟨φ.symm x, ?_, φ.apply_symm_apply x⟩
      simpa only [map_one] using hsymm.mapsTo_connectedComponent (1 : G) hx
