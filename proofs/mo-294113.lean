import OMAStatements.S_mo_294113

open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum

theorem OMA.solution : type_of% @OMA.S_mo_294113.main := by
  intro A σ _ _ _ 𝒜 _ x B
  have e := Proj.stalkIso' 𝒜 x
  constructor
  · intro hr
    have reg : IsRegularLocalRing B := IsRegularLocalRing.of_ringEquiv e
    exact ⟨inferInstance, (IsRegularLocalRing.iff_finrank_cotangentSpace B).mp reg⟩
  · rintro ⟨hnoeth, hdim⟩
    have reg : IsRegularLocalRing B :=
      (IsRegularLocalRing.iff_finrank_cotangentSpace B).mpr hdim
    exact IsRegularLocalRing.of_ringEquiv e.symm
