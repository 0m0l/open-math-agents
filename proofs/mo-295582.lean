import OMAStatements.S_mo_295582

open OMA.S_mo_295582
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace OMA.P_mo_295582

universe u

variable {K : Type u} [Field K]

lemma constants_spec (V : Variety K) :
    Spec.map (functionConstants V) = genericMorphism V ≫ V.π :=
  (Spec.map_surjective (genericMorphism V ≫ V.π)).choose_spec

lemma point_over {F : Type u} [Field F] [Algebra K F] (V : Variety K)
    (e : V.X.functionField ⟶ CommRingCat.of F) :
    (Spec.map e ≫ genericMorphism V) ≫ V.π = Spec.map (functionConstants V ≫ e) := by
  rw [Spec.map_comp, constants_spec, Category.assoc]

lemma affine_line_integral (V : Variety K) :
    GeometricallyIntegral
      ((𝔸(PUnit.{u + 1}; V.X) ↘ V.X) ≫ V.π) := by
  refine ⟨?_⟩
  intro L _ y Z fst snd hs
  let B := pullback V.π y
  have : IsIntegral B :=
    GeometricallyIntegral.geometrically_isIntegral y _ _ (IsPullback.of_hasPullback V.π y)
  let f : B ⟶ V.X := pullback.fst V.π y
  have h := (AffineSpace.isPullback_map (n := PUnit.{u + 1}) f).paste_vert
    (IsPullback.of_hasPullback V.π y)
  exact IsIntegral.of_isIso (h.isoPullback.hom ≫ hs.isoPullback.inv)

lemma affine_line_pos (X : Scheme.{u}) [IsIntegral X] :
    0 < topologicalKrullDim 𝔸(PUnit.{u + 1}; X) := by
  obtain ⟨R, f, hf, x, _⟩ := X.exists_Spec_apply_eq (genericPoint X)
  letI : IsOpenImmersion f := hf
  letI : Nonempty (Spec R) := ⟨x⟩
  letI : IsDomain R := (affine_isIntegral_iff R).mp (isIntegral_of_isOpenImmersion f)
  let n := PUnit.{u + 1}
  let g := AffineSpace.map n f
  haveI : IsOpenImmersion g :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n := n) f).flip hf
  let e := AffineSpace.SpecIso n R
  have hle := (e.inv ≫ g).isOpenEmbedding.isInducing.topologicalKrullDim_le
  refine lt_of_lt_of_le ?_ hle
  change 0 < topologicalKrullDim (PrimeSpectrum (MvPolynomial n R))
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  by_contra! h
  letI : Ring.KrullDimLE 0 (MvPolynomial n R) := by
    rw [Ring.KrullDimLE, Order.krullDimLE_iff, ← ringKrullDim, Nat.cast_zero]
    exact h
  have hfield : IsField (MvPolynomial n R) := Ring.KrullDimLE.isField_of_isDomain
  obtain ⟨b, hb⟩ := hfield.mul_inv_cancel (MvPolynomial.X_ne_zero PUnit.unit)
  have he := congrArg (MvPolynomial.eval (fun _ : n => (0 : R))) hb
  simp at he

end OMA.P_mo_295582

open OMA.P_mo_295582

theorem OMA.solution : type_of% @OMA.S_mo_295582.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro K _ W
    obtain ⟨r, hr, _⟩ := Cardinal.exists_ord_eq (PositiveVariety K)
    letI := hr
    let m := Ordinal.type r
    let E : Set.Iio m ≃ PositiveVariety K := (Ordinal.enum r).toEquiv
    have hm : 0 < m := lt_of_le_of_ne zero_le fun hz => by
      have hh : (E.symm W).val < m := (E.symm W).property
      exact (not_lt_of_ge (le_trans (le_of_eq hz.symm) zero_le)) hh
    let e := E.trans (Equiv.swap (E ⟨0, hm⟩) W)
    refine ⟨m, hm, e, Equiv.swap_apply_left _ _, fun V => ⟨?_, ?_⟩⟩
    · rintro ⟨i, rfl⟩
      exact (e i).property
    · intro hv
      exact ⟨e.symm ⟨V, hv⟩, congrArg Subtype.val (e.apply_symm_apply ⟨V, hv⟩)⟩
  · intro K F _ _ _ V p
    constructor
    · rintro ⟨hp, hx⟩
      have liftAt (x : V.X) (h : p (IsLocalRing.closedPoint (CommRingCat.of F)) = x) :
          ∃ e : V.X.presheaf.stalk x ⟶ CommRingCat.of F,
            Spec.map e ≫ V.X.fromSpecStalk x = p := by
        subst x
        exact ⟨_, Scheme.Spec_stalkClosedPointTo_fromSpecStalk p⟩
      obtain ⟨e, he⟩ := liftAt _ hx
      change Spec.map e ≫ genericMorphism V = p at he
      refine ⟨e, Spec.map_injective ?_, he.symm⟩
      rw [← point_over V e, he, hp]
    · rintro ⟨e, he, rfl⟩
      refine ⟨(point_over V e).trans (congrArg Spec.map he), ?_⟩
      change V.X.fromSpecStalk (genericPoint V.X)
        (Spec.map e (IsLocalRing.closedPoint (CommRingCat.of F))) = genericPoint V.X
      rw [Spec_closedPoint]
      exact Scheme.fromSpecStalk_closedPoint
  · intro K F _ _ _ m listed h V
    let A : Variety K :=
      { X := 𝔸(PUnit; V.X)
        π := (𝔸(PUnit; V.X) ↘ V.X) ≫ V.π
        geometricallyIntegral := affine_line_integral V
        locallyOfFiniteType := inferInstance
        quasiCompact := inferInstance
        separated := inferInstance }
    obtain ⟨i, hi⟩ := listed.surjective ⟨A, affine_line_pos V.X⟩
    have hh := h i
    rw [hi] at hh
    obtain ⟨e, he⟩ := hh
    refine ⟨⟨(Spec.map e ≫ genericMorphism A) ≫ (𝔸(PUnit; V.X) ↘ V.X), ?_⟩⟩
    rw [Category.assoc]
    exact (point_over A e).trans (congrArg Spec.map he)
