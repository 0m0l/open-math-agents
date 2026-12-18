import OMAStatements.S_mo_316468

/- Crux (for every universe u).
∀ (C B : Type u) [CommRing C] [CommRing B] [IsLocalRing B] [Algebra C B]
    (M : Submonoid C), IsLocalization M B →
      IsLocalization ((maximalIdeal B).comap (algebraMap C B)).primeCompl B
-/

open IsLocalRing OMA.S_mo_316468

universe u

private theorem isLocalization_primeCompl_comap_maximalIdeal
    (C B : Type u) [CommRing C] [CommRing B] [IsLocalRing B] [Algebra C B]
    (M : Submonoid C) [IsLocalization M B] :
    IsLocalization ((maximalIdeal B).comap (algebraMap C B)).primeCompl B := by
  apply IsLocalization.of_le M
  · intro c hc
    exact notMem_maximalIdeal.mpr (IsLocalization.map_units B ⟨c, hc⟩)
  · intro c hc
    exact notMem_maximalIdeal.mp hc

private theorem strictHenselization_of_ringEquiv {R B : Type u}
    [CommRing R] [IsLocalRing R] [CommRing B] [HenselianLocalRing B]
    [IsSepClosed (ResidueField B)] (e : R ≃+* B) :
    IsStrictHenselization (e : R →+* B) := by
  constructor
  · let := (ResidueField.map (e : R →+* B)).toAlgebra
    refine ⟨inferInstance, ⟨?_⟩⟩
    intro x
    obtain ⟨y, rfl⟩ := (ResidueField.mapEquiv e).surjective x
    exact isSeparable_algebraMap y
  · intro D _ _ _ d _ j hj
    let g := d.comp (e.symm : B →+* R)
    let : IsLocalHom g := inferInstanceAs (IsLocalHom (d.comp (e.symm : B →+* R)))
    have hg : g.comp (e : R →+* B) = d := by
      apply RingHom.ext
      intro r
      simp [g]
    refine ⟨g, ⟨inferInstance, hg, ?_⟩, ?_⟩
    · apply RingHom.ext
      intro x
      obtain ⟨b, rfl⟩ := residue_surjective x
      obtain ⟨r, rfl⟩ := e.surjective b
      have hr : g (e r) = d r := DFunLike.congr_fun hg r
      have h := DFunLike.congr_fun hj (residue R r)
      simp only [RingHom.comp_apply, ResidueField.map_residue, RingHom.coe_coe] at h
      simpa only [ResidueField.map_residue, hr] using h.symm
    · rintro g' ⟨_, hg', _⟩
      apply RingHom.ext
      intro b
      obtain ⟨r, rfl⟩ := e.surjective b
      exact (DFunLike.congr_fun hg' r).trans (DFunLike.congr_fun hg r).symm

theorem OMA.solution : type_of% @OMA.S_mo_316468.main := by
  intro A B _ _ _ _ _ _ _ _ h
  obtain ⟨C, _, _, _, M, hSmooth, hTower, hLoc⟩ := h
  let p := (maximalIdeal B).comap (algebraMap C B)
  let : p.IsPrime := inferInstanceAs
    (((maximalIdeal B).comap (algebraMap C B)).IsPrime)
  let : IsLocalization p.primeCompl B := isLocalization_primeCompl_comap_maximalIdeal C B M
  let e : Localization.AtPrime p ≃ₐ[C] B :=
    IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) B
  have hStage : IsClosedFiberStrictHenselization A C B := by
    refine ⟨p, inferInstance, ?_, inferInstance, (e.toRingEquiv : Localization.AtPrime p →+* B),
      inferInstance, strictHenselization_of_ringEquiv e.toRingEquiv, ?_⟩
    · change ((maximalIdeal B).comap (algebraMap C B)).comap (algebraMap A C) = _
      rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq A C B, maximalIdeal_comap]
    · apply RingHom.ext
      intro a
      change e (algebraMap C (Localization.AtPrime p) (algebraMap A C a)) = algebraMap A B a
      rw [e.commutes, ← IsScalarTower.algebraMap_apply A C B]
  let I := PUnit
  let H := fun _ : I => B
  let : ∀ i, CommRing (H i) := fun _ => ‹CommRing B›
  let : ∀ i, Algebra A (H i) := fun _ => ‹Algebra A B›
  let f : ∀ i j : I, i ≤ j → H i →ₐ[A] H j := fun _ _ _ => AlgHom.id A B
  let : DirectedSystem H (fun i j hij => f i j hij) := ⟨fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  refine ⟨C, inferInstance, inferInstance, hSmooth, I, inferInstance, inferInstance,
    inferInstance, H, inferInstance, inferInstance, f, inferInstance, fun _ => hStage, ?_⟩
  let fromLimit : DirectLimit H f →ₐ[A] B :=
    DirectLimit.Algebra.lift H f B (fun _ => AlgHom.id A B) (by intros; rfl)
  let toLimit : B →ₐ[A] DirectLimit H f := DirectLimit.Algebra.of H f PUnit.unit
  refine ⟨AlgEquiv.ofAlgHom fromLimit toLimit ?_ ?_⟩
  · apply AlgHom.ext
    intro x
    rfl
  · apply DirectLimit.Algebra.hom_ext
    intro i
    cases i
    apply AlgHom.ext
    intro x
    rfl
