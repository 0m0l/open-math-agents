import OMAStatements.S_mo_410354

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped TensorProduct nonZeroDivisors

namespace OMA.S_mo_410354

private lemma closedPoints_subset_range {X Y : Scheme} {s : X ⟶ ComplexBase}
    {t : Y ⟶ ComplexBase} [LocallyOfFiniteType t] (f : X ⟶ Y) (h : f ≫ t = s)
    (hf : Function.Surjective (mapComplexPoints f h)) :
    closedPoints Y ⊆ Set.range f := by
  intro y hy
  let q : ComplexPoints t := (pointEquivClosedPoint t).symm ⟨y, hy⟩
  obtain ⟨p, hp⟩ := hf q
  refine ⟨p.1 (IsLocalRing.closedPoint ℂ), ?_⟩
  have e := congrArg (pointEquivClosedPoint t) hp
  have hq : pointEquivClosedPoint t q = ⟨y, hy⟩ := Equiv.apply_symm_apply _ _
  rw [hq] at e
  exact (Scheme.Hom.comp_apply p.1 f _).symm.trans (congrArg Subtype.val e)

private lemma universallyInjective_of_complexPoints {X Y : Scheme} {s : X ⟶ ComplexBase}
    {t : Y ⟶ ComplexBase} [LocallyOfFiniteType t] (f : X ⟶ Y) [LocallyOfFiniteType f]
    [IsSeparated f] (h : f ≫ t = s)
    (hf : Function.Injective (mapComplexPoints f h)) : UniversallyInjective f := by
  -- A closed diagonal containing every closed point is surjective.
  let δ := pullback.diagonal f
  let zBase := pullback.fst f f ≫ f ≫ t
  have hzBase : LocallyOfFiniteType zBase := by dsimp [zBase]; infer_instance
  have hXBase : LocallyOfFiniteType s := by rw [← h]; infer_instance
  have hδ : δ ≫ zBase = s := by simp [δ, zBase, ← Category.assoc, h]
  apply (UniversallyInjective.iff_diagonal f).mpr
  rw [surjective_iff, ← Set.range_eq_univ]
  refine subset_antisymm (Set.subset_univ _) ?_
  have : JacobsonSpace ↥(pullback f f) := LocallyOfFiniteType.jacobsonSpace zBase
  rw [← closure_closedPoints (X := ↥(pullback f f))]
  apply closure_minimal _ δ.isClosedMap.isClosed_range
  apply closedPoints_subset_range δ hδ
  intro p
  let a : ComplexPoints s := ⟨p.1 ≫ pullback.fst f f, by
    rw [Category.assoc, ← h]; exact p.2⟩
  let b : ComplexPoints s := ⟨p.1 ≫ pullback.snd f f, by
    rw [Category.assoc, ← h, ← Category.assoc (pullback.snd f f), ← pullback.condition, Category.assoc]
    exact p.2⟩
  have hab : a = b := hf (Subtype.ext (by
    simp only [mapComplexPoints, a, b, Category.assoc, pullback.condition]))
  refine ⟨a, Subtype.ext (pullback.hom_ext ?_ ?_)⟩
  · simp [mapComplexPoints, δ, a]
  · have e := congrArg Subtype.val hab
    simpa [mapComplexPoints, δ] using e

private lemma integrallyClosed_of_etale {R S : Type} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [CommRing S] [IsDomain S] [Algebra R S] [Algebra.Etale R S] :
    IsIntegrallyClosed S := by
  -- The generic fiber is a localization of the domain S and is finite over Frac R.
  let K := FractionRing R
  let T := S ⊗[R] K
  let : Algebra K T := Algebra.TensorProduct.rightAlgebra
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid S R⁰) T :=
    (Algebra.isLocalization_iff_isPushout (T := S) R⁰ K).mpr inferInstance
  have hle : Algebra.algebraMapSubmonoid S R⁰ ≤ S⁰ := by
    rintro _ ⟨r, hr, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R S)).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp hr))
  have : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors T hle
  have : Algebra.Etale K T := by
    let e : (K ⊗[R] S) ≃ₐ[K] T :=
      { (Algebra.TensorProduct.comm R K S).toRingEquiv with
        commutes' := fun k => by
          change (Algebra.TensorProduct.comm R K S) (k ⊗ₜ[R] 1) = 1 ⊗ₜ[R] k
          simp }
    exact Algebra.Etale.of_equiv e
  have : Module.Finite K T := Algebra.FormallyUnramified.finite_of_free K T
  have hf : IsField T := isField_of_isIntegral_of_isField' (R := K) (Field.toIsField K)
  have : IsFractionRing S T := IsLocalization.of_le (Algebra.algebraMapSubmonoid S R⁰) S⁰ hle fun s hs => by
    let := hf.toField
    exact isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff _ (IsLocalization.injective T hle)).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp hs))
  -- Smooth base change computes the integral closure in this fraction field.
  refine (isIntegrallyClosed_iff T).mpr fun {x} hx => ?_
  obtain ⟨v, hv⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := R) (S := S)
    (B := K)).surjective ⟨x, hx⟩
  have hmap (v : S ⊗[R] integralClosure R K) :
      ∃ a : S, algebraMap S T a = (TensorProduct.toIntegralClosure R S K v).1 := by
    induction v with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by simp [map_add, ha, hb]⟩
    | tmul a k =>
      obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff K).mp (inferInstance : IsIntegrallyClosed R) k.2
      refine ⟨a * algebraMap R S r, ?_⟩
      change _ = a ⊗ₜ[R] (k : K)
      rw [← hr]
      change (a * algebraMap R S r) ⊗ₜ[R] (1 : K) = a ⊗ₜ[R] algebraMap R K r
      rw [mul_comm a, ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  obtain ⟨a, ha⟩ := hmap v
  exact ⟨a, ha.trans (congrArg Subtype.val hv)⟩

private lemma exists_normal_affineOpen {Y : Scheme} [IsIntegral Y] (t : Y ⟶ ComplexBase)
    [Smooth t] (y : Y) :
    ∃ (U : Y.Opens) (_ : IsAffineOpen U) (_ : y ∈ U), IsIntegrallyClosed Γ(Y, U) := by
  obtain ⟨V, hV, U, hU, hyU, e, hs⟩ := Smooth.exists_isStandardSmooth t y
  have ht : t y ∈ V := e hyU
  have hv : V = ⊤ := by
    apply top_le_iff.mp
    intro z _
    rwa [Subsingleton.elim z (t y)]
  subst V
  let isFieldBase : IsField Γ(ComplexBase, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.toMulEquiv.isField
      (Field.toIsField ℂ)
  let := isFieldBase.toField
  obtain ⟨n, g, -, hg⟩ := hs.exists_etale_mvPolynomial
  have : Nonempty U := ⟨⟨y, hyU⟩⟩
  have : IsDomain Γ(Y, U) := IsIntegral.component_integral U
  let := g.toAlgebra
  have hEtale : Algebra.Etale (MvPolynomial (Fin n) Γ(ComplexBase, ⊤)) Γ(Y, U) :=
    RingHom.etale_algebraMap.mp (by rwa [RingHom.algebraMap_toAlgebra])
  exact ⟨U, hU, hyU, integrallyClosed_of_etale
    (R := MvPolynomial (Fin n) Γ(ComplexBase, ⊤))⟩

private lemma residueFieldMap_isIso {X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    (t : Y ⟶ ComplexBase) (f : X ⟶ Y) [UniversallyInjective f] (x : X) :
    IsIso (f.residueFieldMap x) := by
  let g := Spec.preimage (Y.fromSpecResidueField (f x) ≫ t)
  have : CharZero (Y.residueField (f x)) := charZero_of_injective_ringHom g.hom.injective
  have hi := ((tfae_universallyInjective f).out 0 2).mp ‹UniversallyInjective f›
  let := (f.residueFieldMap x).hom.toAlgebra
  have hp : IsPurelyInseparable (Y.residueField (f x)) (X.residueField x) := hi.2 x
  rw [ConcreteCategory.isIso_iff_bijective]
  exact IsPurelyInseparable.bijective_algebraMap_of_isSeparable _ _

private lemma generic_stalkMap_isIso {X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    (t : Y ⟶ ComplexBase) (f : X ⟶ Y) [UniversallyInjective f]
    (h : f (genericPoint X) = genericPoint Y) : IsIso (f.stalkMap (genericPoint X)) := by
  let x := genericPoint X
  let : Field (X.presheaf.stalk x) := (inferInstance : Field X.functionField)
  have hyField : IsField (Y.presheaf.stalk (f x)) :=
    (Y.presheaf.stalkCongr (.of_eq h)).commRingCatIsoToRingEquiv.toMulEquiv.isField
      (Field.toIsField Y.functionField)
  let : Field (Y.presheaf.stalk (f x)) := hyField.toField
  have hy : IsIso (Y.residue (f x)) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ⟨(Y.residue (f x)).hom.injective, IsLocalRing.residue_surjective⟩
  have hx : IsIso (X.residue x) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ⟨(X.residue x).hom.injective, IsLocalRing.residue_surjective⟩
  have hr := residueFieldMap_isIso t f x
  have hc : IsIso (f.stalkMap x ≫ X.residue x) := by
    rw [← Scheme.residue_residueFieldMap f x]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (X.residue x)

private lemma fromNormalization_isIso {X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsSeparated f] [QuasiCompact f]
    (h : f (genericPoint X) = genericPoint Y) [IsIso (f.stalkMap (genericPoint X))]
    (hY : ∀ y : Y,
      ∃ (U : Y.Opens) (_ : IsAffineOpen U) (_ : y ∈ U), IsIntegrallyClosed Γ(Y, U)) :
    IsIso f.fromNormalization := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := MorphismProperty.isomorphisms Scheme)
  intro y
  obtain ⟨U, hU, hyU, hnormal⟩ := hY y
  refine ⟨U, hyU, (isIso_morphismRestrict_iff_isIso_app _ hU).mpr ?_⟩
  rw [f.fromNormalization_app hU]
  have : Nonempty U := ⟨⟨y, hyU⟩⟩
  have hgen : genericPoint Y ∈ U :=
    ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr ⟨y, trivial, hyU⟩
  have hgen' : f (genericPoint X) ∈ U := h ▸ hgen
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨genericPoint X, hgen'⟩⟩
  let e : Y.functionField ≅ X.functionField :=
    Y.presheaf.stalkCongr (.of_eq h.symm) ≪≫ asIso (f.stalkMap (genericPoint X))
  have he :
      Y.germToFunctionField U ≫ e.hom = f.app U ≫ X.germToFunctionField (f ⁻¹ᵁ U) := by
    change Y.presheaf.germ U (genericPoint Y) hgen ≫
      ((Y.presheaf.stalkCongr (.of_eq h.symm)).hom ≫ f.stalkMap (genericPoint X)) =
      f.app U ≫ X.presheaf.germ (f ⁻¹ᵁ U) (genericPoint X) hgen'
    rw [← Category.assoc, ← f.germ_stalkMap U (genericPoint X) hgen']
    congr 1
    exact TopCat.Presheaf.germ_stalkSpecializes Y.presheaf hgen
      (Inseparable.of_eq h.symm).ge
  let := (f.app U).hom.toAlgebra
  -- Embed sections over the inverse image in the target's function field.
  let j : Γ(X, f ⁻¹ᵁ U) →ₐ[Γ(Y, U)] Y.functionField :=
    { toRingHom := (X.germToFunctionField (f ⁻¹ᵁ U) ≫ e.inv).hom
      commutes' := fun a => by
        have H := congrArg (fun q : Γ(Y, U) ⟶ Y.functionField => q a)
          ((Iso.eq_comp_inv e).mpr he)
        exact H.symm }
  have hj : Function.Injective j :=
    e.inv.hom.injective.comp (X.germToFunctionField_injective (f ⁻¹ᵁ U))
  have : IsFractionRing Γ(Y, U) Y.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y U hU
  have halg : Function.Bijective (algebraMap Γ(Y, U) (integralClosure Γ(Y, U) Γ(X, f ⁻¹ᵁ U))) := by
    constructor
    · intro a b hab
      apply Y.germToFunctionField_injective U
      change algebraMap Γ(Y, U) Y.functionField a = algebraMap Γ(Y, U) Y.functionField b
      have hab' : algebraMap Γ(Y, U) Γ(X, f ⁻¹ᵁ U) a =
          algebraMap Γ(Y, U) Γ(X, f ⁻¹ᵁ U) b := congrArg Subtype.val hab
      rw [← j.commutes a, ← j.commutes b, hab']
    · intro z
      obtain ⟨a, ha⟩ := (isIntegrallyClosed_iff Y.functionField).mp hnormal (z.2.map j)
      exact ⟨a, Subtype.ext (hj ((j.commutes a).trans ha))⟩
  have : IsIso (CommRingCat.ofHom (algebraMap Γ(Y, U)
      (integralClosure Γ(Y, U) Γ(X, f ⁻¹ᵁ U)))) :=
    by rwa [ConcreteCategory.isIso_iff_bijective]
  infer_instance

end OMA.S_mo_410354

open OMA.S_mo_410354

theorem OMA.solution : type_of% @OMA.S_mo_410354.main := by
  intro X Y s t _ _ _ _ _ _ _ _ f h hb
  have : LocallyOfFiniteType (f ≫ t) := h.symm ▸ (inferInstance : LocallyOfFiniteType s)
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f t
  have : IsSeparated (f ≫ t) := h.symm ▸ (inferInstance : IsSeparated s)
  have : IsSeparated f := IsSeparated.of_comp f t
  have : QuasiCompact (f ≫ t) := h.symm ▸ (inferInstance : QuasiCompact s)
  have : QuasiCompact f := QuasiCompact.of_comp f t
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace t
  have hclosed := closedPoints_subset_range f h hb.2
  have hd : DenseRange f := by
    rw [denseRange_iff_closure_range, ← Set.univ_subset_iff, ← closure_closedPoints (X := ↥Y)]
    exact closure_mono hclosed
  have hgeneric : f (genericPoint X) = genericPoint Y :=
    (by simpa only [Set.image_univ, hd.closure_range] using
      (genericPoint_spec X).image f.continuous : IsGenericPoint (f (genericPoint X)) Set.univ).eq
      (genericPoint_spec Y)
  have : UniversallyInjective f := universallyInjective_of_complexPoints f h hb.1
  have : IsIso (f.stalkMap (genericPoint X)) := generic_stalkMap_isIso t f hgeneric
  have : IsIso f.fromNormalization := fromNormalization_isIso f hgeneric (exists_normal_affineOpen t)
  -- Zariski's Main Theorem identifies the quasi-finite map as an open immersion.
  have : IsOpenImmersion f := by
    rw [← f.toNormalization_fromNormalization]
    infer_instance
  refine (isIso_iff_isOpenImmersion_and_surjective f).mpr ⟨‹_›, ?_⟩
  rw [surjective_iff, ← Set.range_eq_univ]
  by_contra hr
  obtain ⟨y, hy, hc⟩ := nonempty_inter_closedPoints
    (Set.nonempty_compl.mpr hr) f.isOpenEmbedding.isOpen_range.isClosed_compl.isLocallyClosed
  exact hy (hclosed hc)
