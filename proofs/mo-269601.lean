import OMAStatements.S_mo_269601

-- Crux: For every pair of schemes W and X in universe u and every morphism
-- f : W ⟶ X, if f is smooth and surjective and W is locally Noetherian,
-- then X is locally Noetherian.

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

open OMA.S_mo_269601

universe u

private lemma affineNoetherianDescent {W X : Scheme.{u}} (f : W ⟶ X)
    [IsAffine W] [IsAffine X] [Flat f] [Surjective f] [IsLocallyNoetherian W] :
    IsNoetherianRing Γ(X, ⊤) := by
  have h : f.appTop.hom.FaithfullyFlat :=
    (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine f).mp ⟨inferInstance, inferInstance⟩
  letI : IsNoetherianRing Γ(W, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top W⟩
  algebraize [f.appTop.hom]
  apply (isNoetherianRing_iff_ideal_fg _).mpr
  intro I
  exact Ideal.FG.of_FG_map_of_faithfullyFlat (S := Γ(W, ⊤)) (Ideal.fg_of_isNoetherianRing _)

private lemma smoothNoetherianDescentAffine {W X : Scheme.{u}} (f : W ⟶ X)
    [IsAffine X] [Smooth f] [Surjective f] [IsLocallyNoetherian W] :
    IsLocallyNoetherian X := by
  let ι := {D : X.affineOpens // IsNoetherianRing Γ(X, D)}
  refine isLocallyNoetherian_of_affine_cover (S := fun D : ι => D.1) ?_
    (fun D => D.2)
  apply top_le_iff.mp
  intro x _
  rw [Opens.mem_iSup]
  obtain ⟨w, hw⟩ := f.surjective x
  obtain ⟨V, hV, hwV, _⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : W.Opens)) (x := w) (by simp)
  letI : IsAffine V.toScheme := hV
  let f' : V.toScheme ⟶ X := V.ι ≫ f
  letI : Smooth f' := by dsimp [f']; infer_instance
  let R : X.Opens := ⟨Set.range f', f'.isOpenMap.isOpen_range⟩
  have hxR : x ∈ R := ⟨⟨w, hwV⟩, by change f w = x; exact hw⟩
  -- A principal open inside the image has an affine preimage in V.
  obtain ⟨r, hr, hx⟩ := (isAffineOpen_top X).exists_basicOpen_le (V := R) ⟨x, hxR⟩ (by simp)
  let D := X.basicOpen r
  have hD : IsAffineOpen D := (isAffineOpen_top X).basicOpen r
  letI : IsAffine D.toScheme := hD
  have hpre : IsAffineOpen (f' ⁻¹ᵁ D) := by
    dsimp only [D]
    rw [Scheme.preimage_basicOpen]
    exact (isAffineOpen_top V.toScheme).basicOpen _
  letI : IsAffine (f' ⁻¹ᵁ D).toScheme := hpre
  let fD := morphismRestrict f' D
  haveI : Surjective fD := by
    constructor
    intro z
    obtain ⟨v, hv⟩ := hr z.2
    have hvD : v ∈ f' ⁻¹ᵁ D := by
      change f' v ∈ D
      rw [hv]
      exact z.2
    exact ⟨⟨v, hvD⟩, Subtype.ext ((morphismRestrict_base_coe f' D ⟨v, hvD⟩).trans hv)⟩
  letI := affineNoetherianDescent fD
  have hN : IsNoetherianRing Γ(X, D) :=
    isNoetherianRing_of_ringEquiv _ D.topIso.commRingCatIsoToRingEquiv
  exact ⟨⟨⟨D, hD⟩, hN⟩, hx⟩

private lemma smoothNoetherianDescent {W X : Scheme.{u}} (f : W ⟶ X)
    [Smooth f] [Surjective f] [IsLocallyNoetherian W] :
    IsLocallyNoetherian X := by
  refine (isLocallyNoetherian_iff_openCover X.affineCover).mpr fun i => ?_
  exact smoothNoetherianDescentAffine (pullback.snd f (X.affineCover.f i))

theorem OMA.solution : type_of% @OMA.S_mo_269601.main := by
  intro Y X f _ hLoc hFP
  obtain ⟨U, y, hAtlas, hU⟩ := hLoc
  obtain ⟨W, a, g, ha, hg, hSurj⟩ := hAtlas.2 X f
  let k : W ⟶ U := yoneda.preimage (a ≫ stackFiberProductSnd f y)
  haveI : LocallyOfFinitePresentation k :=
    (hFP U y).2.1 W a k ha.1 (Functor.map_preimage _ _).symm
  haveI : IsLocallyNoetherian U := hU
  haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian k
  haveI : Smooth g := hAtlas.1 X f W a g ha.1 hg
  haveI : Surjective g := hSurj
  exact smoothNoetherianDescent g
