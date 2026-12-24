import OMAReductions.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R1

-- Step AlgebraicGeometry.resolution_of_singularities_of_topologicalKrullDim_le_three.R1.H1: hypothesis H1 of reduction AlgebraicGeometry.resolution_of_singularities_of_topologicalKrullDim_le_three.R1
-- Credit: @Stewasev

open AlgebraicGeometry CategoryTheory TopologicalSpace

private lemma subsingleton_of_integral_krullDim_le_zero (X : Scheme.{0}) [IsIntegral X]
    (hX : topologicalKrullDim X ≤ 0) : Subsingleton X := by
  let η : X := genericPoint X
  have hη : IsGenericPoint η Set.univ := genericPoint_spec X
  have hspec : ∀ z : X, z = η := by
    intro z
    have hle : η ⤳ z := hη.specializes (Set.mem_univ z)
    by_contra hne
    have hlt : (⟨closure {z}, isIrreducible_singleton.closure, isClosed_closure⟩ : IrreducibleCloseds X) <
        ⟨closure {η}, isIrreducible_singleton.closure, isClosed_closure⟩ := by
      refine lt_of_le_of_ne ?_ ?_
      · change closure {z} ⊆ closure {η}
        exact closure_minimal (Set.singleton_subset_iff.mpr hle.mem_closure) isClosed_closure
      · intro heq
        have heq' : closure {z} = closure {η} := congrArg SetLike.coe heq
        exact hne (Inseparable.eq (inseparable_iff_closure_eq.mpr heq'))
    have h1 : (1 : WithBot ℕ∞) ≤ topologicalKrullDim X := by
      refine le_iSup_of_le (LTSeries.mk 1 ![⟨closure {z}, isIrreducible_singleton.closure, isClosed_closure⟩,
        ⟨closure {η}, isIrreducible_singleton.closure, isClosed_closure⟩] ?_) ?_
      · intro i j hij
        fin_cases i <;> fin_cases j
        · exact absurd hij (by decide)
        · exact hlt
        · exact absurd hij (by decide)
        · exact absurd hij (by decide)
      · exact le_rfl
    exact absurd (h1.trans hX) (by decide)
  exact ⟨fun x y => by rw [hspec x, hspec y]⟩

private lemma isAffine_of_subsingleton_nonempty (X : Scheme.{0}) [Subsingleton X] [Nonempty X] :
    IsAffine X := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨U, hU, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  obtain ⟨V, hV, rfl⟩ := hU
  have htop : V = ⊤ := by
    ext y
    change y ∈ (V : Set X) ↔ True
    simp only [iff_true]
    rw [Subsingleton.elim y x]
    exact hxU
  have haffTop : IsAffineOpen (⊤ : X.Opens) := by
    rw [← htop]
    exact hV
  have : IsAffine (⊤ : X.Opens).toScheme := haffTop
  exact IsAffine.of_isIso (X.topIso.inv)

theorem OMA.solution : OMA.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R1.H1 := by
  intro k _ _ X sX _ _ _ _ hX
  have : Subsingleton X := subsingleton_of_integral_krullDim_le_zero X hX
  have : IsAffine X := isAffine_of_subsingleton_nonempty X
  let e : X ≅ Spec Γ(X, ⊤) := X.isoSpec
  let φ : CommRingCat.of k ⟶ Γ(X, ⊤) := (Scheme.ΓSpecIso (.of k)).inv ≫ sX.appTop
  have hsX : sX = e.hom ≫ Spec.map φ := by
    rw [← cancel_mono (Spec (CommRingCat.of k)).toSpecΓ]
    rw [Scheme.toSpecΓ_naturality]
    simp only [e, φ, Scheme.isoSpec, asIso_hom, Spec.map_comp, Category.assoc,
      SpecMap_ΓSpecIso_inv_toSpecΓ, Category.comp_id]
  have : LocallyOfFiniteType (Spec.map φ) := by
    have : Spec.map φ = e.inv ≫ sX := by rw [hsX, Iso.inv_hom_id_assoc]
    rw [this]
    infer_instance
  have hft : RingHom.FiniteType φ.hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp inferInstance
  have : IsDomain Γ(X, ⊤) := inferInstance
  have : Subsingleton (PrimeSpectrum Γ(X, ⊤)) :=
    e.inv.homeomorph.injective.subsingleton
  have : T1Space (PrimeSpectrum Γ(X, ⊤)) := inferInstance
  have hfield : IsField Γ(X, ⊤) := (PrimeSpectrum.t1Space_iff_isField).mp inferInstance
  let : Field Γ(X, ⊤) := hfield.toField
  let : Algebra k Γ(X, ⊤) := φ.hom.toAlgebra
  have : Algebra.FiniteType k Γ(X, ⊤) := hft
  have : Module.Finite k Γ(X, ⊤) := finite_of_finite_type_of_isJacobsonRing k Γ(X, ⊤)
  have : Algebra.IsAlgebraic k Γ(X, ⊤) := Algebra.IsAlgebraic.of_finite k Γ(X, ⊤)
  have : Algebra.IsSeparable k Γ(X, ⊤) := inferInstance
  have : Algebra.FormallyEtale k Γ(X, ⊤) := Algebra.FormallyEtale.of_isSeparable k Γ(X, ⊤)
  have : Algebra.FinitePresentation k Γ(X, ⊤) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Smooth k Γ(X, ⊤) := Algebra.Smooth.mk
  have hsm : RingHom.Smooth φ.hom := by rwa [RingHom.Smooth]
  have : Smooth (Spec.map φ) := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr hsm
  have : Smooth sX := by
    rw [hsX]
    infer_instance
  exact Scheme.hasResolution_of_smooth sX
