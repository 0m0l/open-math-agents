import OMAStatements.S_mo_427298

open TopologicalSpace

-- The right adjoint is U ↦ interior (kernImage f U); its Galois connection is preimage_kernImage composed with Opens.gc.
theorem OMA.solution : type_of% @OMA.S_mo_427298.main := fun f =>
  ⟨_, fun _ => by simp [Set.kernImage_eq_compl], fun C _ => ⟨(GaloisConnection.adjunction (l := (Opens.map f).obj) fun _ _ => (Set.preimage_kernImage (f := f) ..).trans (Opens.gc ..)).op.whiskerLeft C⟩⟩
