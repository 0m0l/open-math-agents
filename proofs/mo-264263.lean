import OMAStatements.S_mo_264263

open OMA.S_mo_264263
open CategoryTheory Limits AlgebraicGeometry

namespace OMA.P_mo_264263

universe u

set_option maxHeartbeats 2000000 in
lemma affineSmoothAt {R S : CommRingCat.{u}} (φ : R ⟶ S)
    [LocallyOfFinitePresentation (Spec.map φ)] [Flat (Spec.map φ)] (x : PrimeSpectrum S)
    (h : Smooth ((Spec.map φ).fiberToSpecResidueField ((Spec.map φ) x))) :
    ((Spec.map φ).stalkMap x).hom.FormallySmooth := by
  have hfp : φ.hom.FinitePresentation := HasRingHomProperty.Spec_iff.mp ‹LocallyOfFinitePresentation _›
  have hfl : φ.hom.Flat := HasRingHomProperty.Spec_iff.mp ‹Flat _›
  algebraize [φ.hom]
  let p : PrimeSpectrum R := x.comap φ.hom
  haveI : MorphismProperty.RespectsIso (@Smooth.{u}) := by
    rw [HasRingHomProperty.eq_affineLocally (@Smooth.{u})]
    exact affineLocally_respectsIso _ RingHom.Smooth.propertyIsLocal.respectsIso
  have hfib : Smooth (Spec.map (CommRingCat.ofHom
      (algebraMap p.asIdeal.ResidueField (p.asIdeal.Fiber ↑S)))) :=
    (MorphismProperty.arrow_mk_iso_iff (P := @Smooth)
      (Spec.fiberToSpecResidueFieldIso R S p)).mp h
  have hfs : Algebra.FormallySmooth p.asIdeal.ResidueField (p.asIdeal.Fiber ↑S) := by
    rw [← RingHom.formallySmooth_algebraMap]
    exact RingHom.Smooth.formallySmooth (HasRingHomProperty.Spec_iff.mp hfib)
  haveI : x.asIdeal.IsPrime := x.isPrime
  haveI : x.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  letI := Localization.AtPrime.algebraOfLiesOver p.asIdeal x.asIdeal
  have H : Algebra.IsSmoothAt R x.asIdeal := Algebra.IsSmoothAt.of_formallySmooth_fiber p.asIdeal x.asIdeal
  apply (RingHom.FormallySmooth.respectsIso.arrow_mk_iso_iff
    (Scheme.arrowStalkMapSpecIso φ x)).mpr
  change (algebraMap (Localization.AtPrime p.asIdeal) (Localization.AtPrime x.asIdeal)).FormallySmooth
  rw [RingHom.formallySmooth_algebraMap]
  exact Algebra.FormallySmooth.iff_restrictScalars.mp H

set_option maxHeartbeats 2000000 in
lemma affineTargetSmoothAt {X : Scheme.{u}} {R : CommRingCat.{u}} (f : X ⟶ Spec R)
    [LocallyOfFinitePresentation f] [Flat f] (x : X)
    (h : Smooth (f.fiberToSpecResidueField (f x))) :
    (f.stalkMap x).hom.FormallySmooth := by
  obtain ⟨i, p, rfl⟩ := X.affineCover.exists_eq x
  let g := X.affineCover.f i
  haveI : IsOpenImmersion g := inferInstanceAs (IsOpenImmersion (X.affineCover.f i))
  haveI : LocallyOfFinitePresentation (g ≫ f) := inferInstance
  haveI : Flat (g ≫ f) := inferInstance
  let t := (Spec R).fromSpecResidueField (f (g p))
  haveI : Smooth (pullback.snd f t) := h
  have hs : Smooth ((g ≫ f).fiberToSpecResidueField ((g ≫ f) p)) := by
    change Smooth (pullback.snd (g ≫ f) t)
    rw [← pullbackRightPullbackFstIso_inv_snd_snd]
    infer_instance
  have H : ((g ≫ f).stalkMap p).hom.FormallySmooth := by
    have hfp : LocallyOfFinitePresentation (g ≫ f) := inferInstance
    have hfl : Flat (g ≫ f) := inferInstance
    generalize he : g ≫ f = m at hfp hfl hs ⊢
    obtain ⟨φ, rfl⟩ := Spec.map_surjective m
    exact @affineSmoothAt _ _ φ hfp hfl p hs
  rw [Scheme.Hom.stalkMap_comp] at H
  exact (RingHom.FormallySmooth.respectsIso.cancel_right_isIso _ (g.stalkMap p)).mp H

set_option maxHeartbeats 2000000 in
lemma smoothAtOfFiber {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] [Flat f] (x : X)
    (h : Smooth (f.fiberToSpecResidueField (f x))) :
    (f.stalkMap x).hom.FormallySmooth := by
  obtain ⟨i, y, hy⟩ := Y.affineCover.exists_eq (f x)
  let g := Y.affineCover.f i
  have hx : x ∈ Set.range (pullback.fst f g) := by
    rw [Scheme.Pullback.range_fst]
    exact ⟨y, hy⟩
  obtain ⟨p, hp⟩ := hx
  have he : g (pullback.snd f g p) = f x := by
    rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply, hp]
  have hs : Smooth ((pullback.snd f g).fiberToSpecResidueField (pullback.snd f g p)) := by
    apply MorphismProperty.of_isPullback
    · exact isPullback_fiberToSpecResidueField_of_isPullback (IsPullback.of_hasPullback f g) _
    · rw [he]
      exact h
  have hfp : LocallyOfFinitePresentation (pullback.snd f g) := inferInstance
  have hfl : Flat (pullback.snd f g) := inferInstance
  have H := @affineTargetSmoothAt _ _ (pullback.snd f g) hfp hfl p hs
  exact (RingHom.FormallySmooth.respectsIso.arrow_mk_iso_iff
    (Scheme.stalkMapIsoOfIsPullback (IsPullback.of_hasPullback f g) p x hp)).mpr H

set_option maxHeartbeats 4000000 in
lemma fiberSmoothIff {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] [Flat f] (y : Y) :
    Smooth (f.fiberToSpecResidueField y) ↔ ∀ x : X, f x = y → x ∈ f.smoothLocus := by
  constructor
  · intro h x hx
    apply smoothAtOfFiber f x
    rwa [hx]
  · intro h
    let V := f.smoothLocus
    have hsm : Smooth (V.ι ≫ f) := by
      rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
      exact V.ι_preimage_self
    let g := Y.fromSpecResidueField y
    have hiso : IsIso (pullback.snd V.ι (pullback.fst f g)) := by
      rw [isIso_iff_isOpenImmersion_and_surjective]
      refine ⟨inferInstance, ⟨fun z ↦ ?_⟩⟩
      have hz : pullback.fst f g z ∈ V := h _ (by
        rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
        simp [g])
      have hr : z ∈ Set.range (pullback.snd V.ι (pullback.fst f g)) := by
        rw [IsOpenImmersion.range_pullbackSnd, Scheme.Opens.opensRange_ι]
        exact hz
      exact hr
    change Smooth (pullback.snd f g)
    have H : Smooth (pullback.snd (V.ι ≫ f) g) := inferInstance
    have H' : Smooth ((pullbackRightPullbackFstIso f g V.ι).hom ≫
        pullback.snd (V.ι ≫ f) g) := inferInstance
    rw [pullbackRightPullbackFstIso_hom_snd] at H'
    have H'' : Smooth (inv (pullback.snd V.ι (pullback.fst f g)) ≫
        (pullback.snd V.ι (pullback.fst f g) ≫ pullback.snd f g)) := inferInstance
    simpa only [IsIso.inv_hom_id_assoc] using H'' 

set_option maxHeartbeats 4000000 in
lemma projectiveClosed {k : Type u} [Field k] {X : Scheme.{u}}
    (x : X ⟶ Spec (.of k)) (h : IsProjectiveOver x) : UniversallyClosed x := by
  obtain ⟨n, i, hi, rfl⟩ := h
  haveI : IsScalarTower k (grading k n 0) (MvPolynomial (Fin (n+1)) k) :=
    IsScalarTower.of_algebraMap_eq (R := k) (S := grading k n 0)
      (A := MvPolynomial (Fin (n+1)) k) fun _ ↦ rfl
  have : Algebra.FiniteType (grading k n 0) (MvPolynomial (Fin (n+1)) k) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  have hsurj : Function.Surjective (constantInDegreeZero k n) := by
    intro ⟨p, hp⟩
    have hd : p.totalDegree = 0 := (MvPolynomial.totalDegree_zero_iff_isHomogeneous _).mpr hp
    refine ⟨p.coeff 0, Subtype.ext ?_⟩
    exact ((MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd)).symm
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (constantInDegreeZero k n))) :=
    IsClosedImmersion.spec_of_surjective _ hsurj
  unfold projectiveSpaceMap
  infer_instance

set_option maxHeartbeats 4000000 in
lemma rationalFiber {k : Type u} [Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (b : Y ⟶ Spec (.of k)) (a : Spec (.of k) ⟶ Y)
    (ha : a ≫ b = 𝟙 _) :
    Smooth (pullback.snd f a) ↔ Smooth (f.fiberToSpecResidueField (a (IsLocalRing.closedPoint k))) := by
  let d := Y.descResidueField (Scheme.stalkClosedPointTo a)
  have hd : Spec.map d ≫ Y.fromSpecResidueField (a (IsLocalRing.closedPoint k)) = a :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k Y a
  have hid : IsIso (Scheme.stalkClosedPointTo (𝟙 (Spec (.of k)))) := by
    unfold Scheme.stalkClosedPointTo
    have e := Scheme.Hom.stalkMap_id (Spec (.of k))
      (IsLocalRing.closedPoint k)
    rw [e]
    erw [Category.id_comp]
    exact (stalkClosedPointIso (CommRingCat.of k)).isIso_hom
  have hsurj : Function.Surjective (Scheme.stalkClosedPointTo a) := by
    have hs : Function.Surjective (Scheme.stalkClosedPointTo (a ≫ b)) := by
      rw [ha]
      exact (ConcreteCategory.bijective_of_isIso _).2
    rw [Scheme.stalkClosedPointTo_comp] at hs
    intro v
    obtain ⟨r, hr⟩ := hs v
    exact ⟨b.stalkMap _ r, hr⟩
  have : IsIso d := (ConcreteCategory.isIso_iff_bijective d).mpr
    ⟨d.hom.injective, fun v ↦ by
      obtain ⟨r, hr⟩ := hsurj v
      refine ⟨Y.residue _ r, ?_⟩
      change (Y.residue _ ≫ d) r = v
      rw [Scheme.residue_descResidueField]
      exact hr⟩
  let g := Y.fromSpecResidueField (a (IsLocalRing.closedPoint k))
  let t := Spec.map d
  have ht : IsIso t := inferInstance
  have htg : t ≫ g = a := hd
  have heq : Smooth (pullback.snd f a) ↔ Smooth (pullback.snd f (t ≫ g)) :=
    congrArg (fun m : Spec (.of k) ⟶ Y ↦ Smooth (pullback.snd f m)) htg.symm |>.to_iff
  change Smooth (pullback.snd f a) ↔ Smooth (pullback.snd f g)
  rw [heq]
  let e := pullbackLeftPullbackSndIso f g t
  have h1 : Smooth (pullback.snd f (t ≫ g)) ↔
      Smooth (pullback.snd (pullback.snd f g) t) := by
    constructor
    · intro hs
      have H : Smooth (e.hom ≫ pullback.snd f (t ≫ g)) := inferInstance
      simpa [e] using H
    · intro hs
      have H : Smooth (e.inv ≫ pullback.snd (pullback.snd f g) t) := inferInstance
      simpa [e] using H
  rw [h1]
  constructor
  · intro hs
    have H : Smooth (pullback.snd (pullback.snd f g) t ≫ t) := inferInstance
    rw [← pullback.condition] at H
    have H' : Smooth (inv (pullback.fst (pullback.snd f g) t) ≫
        (pullback.fst (pullback.snd f g) t ≫ pullback.snd f g)) := inferInstance
    simpa only [IsIso.inv_hom_id_assoc] using H'
  · intro hs
    infer_instance

end OMA.P_mo_264263

open OMA.P_mo_264263

theorem OMA.solution : type_of% @OMA.S_mo_264263.main := by
  intro k _ _ X _ x hx hp H
  have : UniversallyClosed x := projectiveClosed x hp
  have := H.closedEmbedding
  have : UniversallyClosed H.projection := inferInstance
  have := H.flatFamily
  have := H.finitelyPresentedFamily
  let f := H.projection
  refine ⟨⟨(f '' (f.smoothLocus : Set H.family)ᶜ)ᶜ,
    (f.isClosedMap _ f.smoothLocus.2.isClosed_compl).isOpen_compl⟩, ?_⟩
  intro a ha
  rw [rationalFiber f H.base a ha, fiberSmoothIff]
  change (a (IsLocalRing.closedPoint k) ∉ f '' (f.smoothLocus : Set H.family)ᶜ) ↔ _
  constructor
  · intro h z hz
    by_contra hn
    exact h ⟨z, hn, hz⟩
  · intro h ⟨z, hz, he⟩
    exact hz (h z he)
