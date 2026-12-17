import OMAStatements.S_mo_168711
import Mathlib.RingTheory.Ideal.GoingUp

/- Crux. Let Q be the spectrum of ℂ[x,y]/(x⁴ + y⁴ − 1) localized at 4y³,
with its structure map to Spec ℂ. For every complex scheme U and every pair
of morphisms i : U ⟶ Q and j : U ⟶ 𝔸¹_ℂ over Spec ℂ, if i and j are open
immersions, then U is empty. The obstruction is that for every x, y : ℂ(t)
with x ≠ 0, y ≠ 0, and x⁴ + y⁴ = 1, there exists a : ℂ such that x = a. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OMA.S_mo_168711

noncomputable section

set_option maxHeartbeats 40000 in
private theorem structureMap_natural {V W : ComplexScheme} (g : V ⟶ W) :
    g ≫ structureMap W = structureMap V :=
  Over.mkIdTerminal.hom_ext _ _

set_option maxHeartbeats 40000 in
private theorem markedSection_natural {C V W : ComplexScheme} (c : complexPoint ⟶ C)
    (g : V ⟶ W) :
    markedSection c V ≫ prod.map (𝟙 C) g = g ≫ markedSection c W := by
  have hg := structureMap_natural g
  simp only [markedSection, prod.lift_map, prod.comp_lift, Category.comp_id,
    Category.id_comp, ← Category.assoc, hg]

open scoped TensorProduct

set_option maxHeartbeats 40000 in
private theorem tensor_detects_points {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B]
    (hA : ∀ a : A, (∀ p : A →ₐ[ℂ] ℂ, p a = 0) → a = 0)
    (v : A ⊗[ℂ] B)
    (hv : ∀ p : A →ₐ[ℂ] ℂ,
      Algebra.TensorProduct.lift ((Algebra.ofId ℂ B).comp p) (AlgHom.id ℂ B)
        (fun _ _ ↦ Commute.all _ _) v = 0) : v = 0 := by
  classical
  let b := Module.Free.chooseBasis ℂ B
  apply (TensorProduct.equivFinsuppOfBasisRight b).injective
  ext i
  rw [map_zero, Finsupp.zero_apply]
  apply hA
  intro p
  let f := Algebra.TensorProduct.lift ((Algebra.ofId ℂ B).comp p) (AlgHom.id ℂ B)
    (fun _ _ ↦ Commute.all _ _)
  have h : b.repr (f v) i = p ((TensorProduct.equivFinsuppOfBasisRight b) v i) := by
    clear hv
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul a w =>
        rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
        change b.repr (algebraMap ℂ B (p a) * w) i = p (b.repr w i • a)
        rw [← Algebra.smul_def]
        simp [mul_comm]
    | add x y hx hy => simp [hx, hy]
  rw [show f v = 0 from hv p, map_zero, Finsupp.zero_apply] at h
  exact h.symm

private theorem algebra_points_detect {A : Type} [CommRing A] [IsDomain A]
    [Algebra ℂ A] [Algebra.FiniteType ℂ A] (a : A)
    (h : ∀ p : A →ₐ[ℂ] ℂ, p a = 0) : a = 0 := by
  letI : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := ℂ)
  suffices a ∈ (⊥ : Ideal A) from Ideal.mem_bot.mp this
  rw [← IsJacobsonRing.out inferInstance (Ideal.isPrime_bot.isRadical : (⊥ : Ideal A).IsRadical),
    Ideal.jacobson, Ideal.mem_sInf]
  intro m hm
  letI : m.IsMaximal := hm.2
  letI := Ideal.Quotient.field m
  haveI : Module.Finite ℂ (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ m)
  let e : ℂ ≃ₐ[ℂ] A ⧸ m := AlgEquiv.ofBijective (Algebra.ofId _ _)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let p := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ m)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply e.symm.injective
  simpa [p] using h p

private abbrev baseRing := CommRingCat.of ℂ

private def baseSections (S : ComplexScheme) : baseRing ⟶ Γ(S.left, ⊤) :=
  (Scheme.ΓSpecIso baseRing).inv ≫ S.hom.appTop

private def pointFromSections {C : ComplexScheme} [IsAffine C.left]
    (p : Γ(C.left, ⊤) ⟶ baseRing) (hp : baseSections C ≫ p = 𝟙 _) :
    complexPoint ⟶ C := by
  let g := Spec.map p ≫ C.left.isoSpec.inv
  refine Over.homMk g ?_
  have h := congrArg Spec.map hp
  change g ≫ C.hom = 𝟙 _
  have hn := C.left.toSpecΓ_naturality C.hom
  change C.hom ≫ complexBase.toSpecΓ = C.left.isoSpec.hom ≫ Spec.map C.hom.appTop at hn
  rw [← cancel_mono complexBase.toSpecΓ, Category.assoc, hn]
  simp only [g, Category.assoc, Iso.inv_hom_id_assoc, Category.id_comp]
  simp only [baseSections, Spec.map_comp, Spec.map_id, Scheme.isoSpec_Spec_inv] at h
  rw [← cancel_mono (complexBase.isoSpec.inv), Category.assoc]
  change Spec.map p ≫ Spec.map C.hom.appTop ≫ (Spec baseRing).isoSpec.inv =
    (Spec baseRing).isoSpec.hom ≫ (Spec baseRing).isoSpec.inv
  rw [Iso.hom_inv_id, Scheme.isoSpec_Spec_inv]
  exact h

set_option maxHeartbeats 60000 in
private theorem pointFromSections_appTop {C : ComplexScheme} [IsAffine C.left]
    (p : Γ(C.left, ⊤) ⟶ baseRing) (hp : baseSections C ≫ p = 𝟙 _) :
    (pointFromSections p hp).left.appTop = p ≫ (Scheme.ΓSpecIso baseRing).inv := by
  change (Spec.map p ≫ C.left.isoSpec.inv).appTop = _
  rw [Scheme.Hom.comp_appTop]
  have h : C.left.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(C.left, ⊤)).inv := by
    have h₀ :
        (Scheme.ΓSpecIso Γ(C.left, ⊤)).inv ≫ C.left.isoSpec.hom.appTop = 𝟙 _ := by
      rw [Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop, Iso.inv_hom_id]
    calc
      _ = (Scheme.ΓSpecIso Γ(C.left, ⊤)).inv ≫
          C.left.isoSpec.hom.appTop ≫ C.left.isoSpec.inv.appTop := by
        rw [← Category.assoc, h₀, Category.id_comp]
      _ = _ := by rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop,
        Category.comp_id]
  rw [h, ← Scheme.ΓSpecIso_inv_naturality]

private theorem sections_detect_affine {C W X : ComplexScheme} [IsAffine C.left] [IsAffine W.left]
    [IsIntegral C.left] [LocallyOfFiniteType C.hom] [IsSeparated X.hom]
    (a b : C ⨯ W ⟶ X)
    (h : ∀ d : complexPoint ⟶ C, markedSection d W ≫ a = markedSection d W ≫ b) :
    a = b := by
  let k := equalizer.ι a b
  haveI : IsClosedImmersion k.left :=
    AlgebraicGeometry.isClosedImmersion_equalizer_ι_left a b
  let fst : C ⨯ W ⟶ C := prod.fst
  let snd : C ⨯ W ⟶ W := prod.snd
  have hP : IsPullback fst.left snd.left C.hom W.hom :=
    Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk fst snd) (prodIsProd C W)
  letI : IsAffine (C ⨯ W).left := IsAffine.of_isPullback hP
  let A := Γ(C.left, ⊤)
  let B := Γ(W.left, ⊤)
  letI : Algebra ℂ A := (baseSections C).hom.toAlgebra
  letI : Algebra ℂ B := (baseSections W).hom.toAlgebra
  haveI : IsDomain A := inferInstanceAs (IsDomain Γ(C.left, ⊤))
  haveI : Algebra.FiniteType ℂ A := by
    apply RingHom.finiteType_algebraMap.mp
    change (baseSections C).hom.FiniteType
    apply RingHom.FiniteType.comp
    · exact HasRingHomProperty.appTop (P := @LocallyOfFiniteType) C.hom inferInstance
    · exact RingHom.FiniteType.of_surjective _ ((Scheme.ΓSpecIso baseRing).symm.commRingCatIsoToRingEquiv.surjective)
  let HT := CommRingCat.isPushout_tensorProduct ℂ A B
  have HP : IsPushout (baseSections C) (baseSections W) fst.left.appTop snd.left.appTop := by
    refine (isPushout_appTop_of_isPullback hP).of_iso (Scheme.ΓSpecIso baseRing)
      (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
    all_goals simp [baseSections]
  let E := HT.isoIsPushout _ _ HP
  have hk0 : RingHom.ker k.left.appTop.hom = ⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    let w := E.inv v
    have hw : E.hom w = v := CommRingCat.inv_hom_apply E.symm v
    suffices w = 0 by rw [← hw, this, map_zero]; exact Ideal.zero_mem _
    apply tensor_detects_points (algebra_points_detect (A := A))
    intro p
    let p' := CommRingCat.ofHom p.toRingHom
    have hp : baseSections C ≫ p' = 𝟙 _ := by
      ext z
      exact p.commutes z
    let d := pointFromSections p' hp
    let f := Algebra.TensorProduct.lift ((Algebra.ofId ℂ B).comp p) (AlgHom.id ℂ B)
      (fun _ _ ↦ Commute.all _ _)
    have hf : CommRingCat.ofHom f.toRingHom = E.hom ≫ (markedSection d W).left.appTop := by
      apply HT.hom_ext
      · rw [← Category.assoc, HT.inl_isoIsPushout_hom, ← Scheme.Hom.comp_appTop,
          ← Over.comp_left, show markedSection d W ≫ fst = structureMap W ≫ d from prod.lift_fst _ _,
          Over.comp_left, Scheme.Hom.comp_appTop, pointFromSections_appTop]
        have hb : (structureMap W).left = W.hom := by
          simpa only [show complexPoint.hom = 𝟙 _ by rfl, Category.comp_id] using
            Over.w (structureMap W)
        rw [hb, Category.assoc, ← baseSections]
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro z
        change f (z ⊗ₜ[ℂ] (1 : B)) = (algebraMap ℂ B) (p z)
        simp [f]
      · rw [← Category.assoc, HT.inr_isoIsPushout_hom, ← Scheme.Hom.comp_appTop,
          ← Over.comp_left, show markedSection d W ≫ snd = 𝟙 W from prod.lift_snd _ _,
          Over.id_left, Scheme.Hom.id_appTop]
        ext z
        change f (Algebra.TensorProduct.includeRight (R := ℂ) (A := A) z) = z
        simp [f]
    have hs : (markedSection d W).left.appTop v = 0 := by
      let u := equalizer.lift (markedSection d W) (by simpa [Category.assoc] using h d)
      have hu : u ≫ k = markedSection d W := equalizer.lift_ι _ _
      rw [← hu, Over.comp_left, Scheme.Hom.comp_appTop]
      change u.left.appTop (k.left.appTop v) = 0
      rw [show k.left.appTop v = 0 from hv, map_zero]
    change (CommRingCat.ofHom f.toRingHom) w = 0
    rw [hf]
    change (markedSection d W).left.appTop (E.hom w) = 0
    exact hw.symm ▸ hs
  haveI : IsIso k.left := by
    apply IsClosedImmersion.isIso_of_injective_of_isAffine
    have htop := (RingHom.injective_iff_ker_eq_bot _).2 hk0
    first
    | exact htop
    | apply (injective_iff_map_eq_zero _).2
      intro v hv
      apply htop
      change k.left.appTop v = k.left.appTop 0
      change k.left.app ⊤ v = 0 at hv
      simp only [map_zero, Scheme.Hom.appTop, Scheme.Hom.appLE, CommRingCat.comp_apply, hv]
  apply Over.OverMorphism.ext
  apply (cancel_epi k.left).1
  simpa only [← Over.comp_left] using congrArg (fun f ↦ f.left) (equalizer.condition a b)


private theorem sections_detect_maps {C W X : ComplexScheme} [IsAffine C.left]
    [IsIntegral C.left] [LocallyOfFiniteType C.hom] [IsSeparated X.hom]
    (a b : C ⨯ W ⟶ X)
    (h : ∀ d : complexPoint ⟶ C, markedSection d W ≫ a = markedSection d W ≫ b) :
    a = b := by
  let pr : C ⨯ W ⟶ W := prod.snd
  let 𝒰 := W.left.affineCover
  apply Over.OverMorphism.ext
  apply (𝒰.pullback₁ pr.left).hom_ext
  intro i
  let V : ComplexScheme := Over.mk (𝒰.f i ≫ W.hom)
  let g : V ⟶ W := Over.homMk (𝒰.f i)
  haveI : IsAffine V.left := by
    change IsAffine (Spec _)
    infer_instance
  let E := pullbackProdSndIsoProd g C
  have hg : E.inv ≫ pullback.fst pr g = prod.map (𝟙 C) g := by
    apply prod.hom_ext <;> simp [E, pr]
  have hp : IsPullback (pullback.fst pr g).left (pullback.snd pr g).left pr.left g.left :=
    (IsPullback.of_hasPullback pr g).map (Over.forget complexBase)
  have hcomp := sections_detect_affine (prod.map (𝟙 C) g ≫ a)
      (prod.map (𝟙 C) g ≫ b) (fun d ↦ by
    simp only [← Category.assoc, markedSection_natural]
    simpa only [Category.assoc] using
      congrArg (fun u ↦ g ≫ u) (h d))
  have hr := congrArg (fun f ↦ f.left) hcomp
  rw [← hg] at hr
  simp only [Over.comp_left, Category.assoc] at hr
  haveI : IsIso E.inv.left := (Over.forget complexBase).map_isIso E.inv
  change pullback.fst pr.left g.left ≫ a.left = pullback.fst pr.left g.left ≫ b.left
  apply (cancel_epi hp.isoPullback.hom).1
  simpa only [← Category.assoc, IsPullback.isoPullback_hom_fst] using
    (cancel_epi E.inv.left).1 hr

set_option maxHeartbeats 40000 in
private theorem equalityLocus {C S X : ComplexScheme} [IsAffine C.left]
    [IsIntegral C.left] [LocallyOfFiniteType C.hom] [IsSeparated X.hom]
    (a b : C ⨯ S ⟶ X) :
    ∃ (Z : ComplexScheme) (i : Z ⟶ S), IsClosedImmersion i.left ∧
      prod.map (𝟙 C) i ≫ a = prod.map (𝟙 C) i ≫ b ∧
      ∀ (W : ComplexScheme) (s : W ⟶ S),
        prod.map (𝟙 C) s ≫ a = prod.map (𝟙 C) s ≫ b →
        ∃! u : W ⟶ Z, u ≫ i = s := by
  let k (d : complexPoint ⟶ C) :=
    equalizer.ι (markedSection d S ≫ a) (markedSection d S ≫ b)
  let I : S.left.IdealSheafData := ⨆ d, (k d).left.ker
  let Z : ComplexScheme := Over.mk (I.subschemeι ≫ S.hom)
  let i : Z ⟶ S := Over.homMk I.subschemeι
  haveI : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
  have hI : i.left.ker = I := I.ker_subschemeι
  have liftOver {Y V W : ComplexScheme} (g : V ⟶ Y) (s : W ⟶ Y)
      [IsClosedImmersion g.left] (h : g.left.ker ≤ s.left.ker) : ∃ v : W ⟶ V, v ≫ g = s := by
    let f := IsClosedImmersion.lift g.left s.left h
    have hf : f ≫ g.left = s.left := IsClosedImmersion.lift_fac _ _ _
    have hf' : f ≫ V.hom = W.hom := by rw [← Over.w g, ← Category.assoc, hf, Over.w]
    exact ⟨Over.homMk f hf', by ext1; exact hf⟩
  refine ⟨Z, i, inferInstance, ?_, ?_⟩
  · apply sections_detect_maps
    intro d
    haveI : IsClosedImmersion (k d).left :=
      AlgebraicGeometry.isClosedImmersion_equalizer_ι_left
        (markedSection d S ≫ a) (markedSection d S ≫ b)
    have hk : (k d).left.ker ≤ i.left.ker := hI.symm ▸ le_iSup (fun d ↦ (k d).left.ker) d
    obtain ⟨u, hu⟩ := liftOver (k d) i hk
    simp only [← Category.assoc, markedSection_natural]
    rw [← hu]
    simpa only [Category.assoc] using
      congrArg (fun g ↦ u ≫ g) (equalizer.condition (markedSection d S ≫ a)
        (markedSection d S ≫ b))
  · intro W s hs
    have hle : i.left.ker ≤ s.left.ker := by
      rw [hI]
      apply iSup_le
      intro d
      have hd := congrArg (fun g ↦ markedSection d W ≫ g) hs
      simp only [← Category.assoc, markedSection_natural] at hd
      have he : s ≫ (markedSection d S ≫ a) = s ≫ (markedSection d S ≫ b) := by
        simpa only [Category.assoc] using hd
      let u := equalizer.lift s he
      have hu : u ≫ k d = s := equalizer.lift_ι s he
      have hk := u.left.le_ker_comp (k d).left
      rwa [← Over.comp_left, hu] at hk
    obtain ⟨u, hu⟩ := liftOver i s hle
    haveI : Mono i.left := inferInstance
    refine ⟨u, hu, fun v hv ↦ ?_⟩
    ext1
    apply (cancel_mono i.left).1
    exact congrArg (fun h : W ⟶ S ↦ h.left) (hv.trans hu.symm)

set_option maxHeartbeats 40000 in
private theorem pointed_of_evaluation {C X T : ComplexScheme} [IsAffine C.left]
    [IsIntegral C.left] [LocallyOfFiniteType C.hom] [IsSeparated X.hom] {c d : complexPoint ⟶ C} {x : complexPoint ⟶ X}
    {e : C ⨯ T ⟶ X} {j : T ⟶ X} [IsOpenImmersion j.left]
    (hc : markedSection c T ≫ e = structureMap T ≫ x)
    (hd : markedSection d T ≫ e = j) : IsPointedHomSubvariety c x e := by
  refine ⟨hc, ?_⟩
  intro S a _
  let r := markedSection d S ≫ a
  let V := pullback r j
  let v : V ⟶ S := pullback.fst r j
  let p : V ⟶ T := pullback.snd r j
  have hv : IsPullback v.left p.left r.left j.left :=
    (IsPullback.of_hasPullback r j).map (Over.forget complexBase)
  haveI : IsOpenImmersion v.left :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hv.flip ‹IsOpenImmersion j.left›
  obtain ⟨Z, i, hi, heq, hfac⟩ :=
    equalityLocus (prod.map (𝟙 C) v ≫ a) (prod.map (𝟙 C) p ≫ e)
  letI := hi
  refine ⟨Z, i ≫ v, i ≫ p, ?_, ?_, ?_⟩
  · rw [Over.comp_left]
    infer_instance
  · simpa only [prod.map_id_comp_assoc, Category.assoc] using heq
  · intro W s q hsq
    have hw : s ≫ r = q ≫ j := by
      have h := congrArg (fun k ↦ markedSection d W ≫ k) hsq
      simp only [← Category.assoc, markedSection_natural] at h
      simpa only [Category.assoc, hd, r] using h
    let w : W ⟶ V := pullback.lift s q hw
    have wv : w ≫ v = s := pullback.lift_fst _ _ _
    have wp : w ≫ p = q := pullback.lift_snd _ _ _
    obtain ⟨u, hu, huniq⟩ := hfac W w (by
      rw [← prod.map_id_comp_assoc, ← prod.map_id_comp_assoc, wv, wp]
      exact hsq)
    refine ⟨u, ⟨by simpa only [← Category.assoc, hu] using wv,
      by simpa only [← Category.assoc, hu] using wp⟩, ?_⟩
    intro u' hu'
    apply huniq
    apply pullback.hom_ext
    · exact hu'.1.trans wv.symm
    · exact hu'.2.trans wp.symm

private abbrev complexRing := CommRingCat.of ℂ
private abbrev lineRing := CommRingCat.of (Polynomial ℂ)

set_option maxHeartbeats 40000 in
private def coordinate {S : ComplexScheme} (g : S ⟶ affineLine) : Γ(S.left, ⊤) :=
  ((Scheme.ΓSpecIso lineRing).inv ≫ g.left.appTop) Polynomial.X

private theorem appTop_apply_comp {U V W : ComplexScheme} (f : U ⟶ V) (g : V ⟶ W)
    (z : Γ(W.left, ⊤)) :
    (f ≫ g).left.appTop z = f.left.appTop (g.left.appTop z) := by
  rw [Over.comp_left, Scheme.Hom.comp_appTop] <;> rfl

private theorem appTop_apply_id (S : ComplexScheme) (z : Γ(S.left, ⊤)) :
    (𝟙 S : S ⟶ S).left.appTop z = z := by
  rw [Over.id_left, Scheme.Hom.id_appTop] <;> rfl

set_option maxHeartbeats 40000 in
private theorem coordinate_comp {S V : ComplexScheme} (s : V ⟶ S) (g : S ⟶ affineLine) :
    coordinate (s ≫ g) = s.left.appTop (coordinate g) := by
  let g' : S.left ⟶ Spec lineRing := g.left
  change ((Scheme.ΓSpecIso lineRing).inv ≫ (s.left ≫ g').appTop) Polynomial.X =
    s.left.appTop (((Scheme.ΓSpecIso lineRing).inv ≫ g'.appTop) Polynomial.X)
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, CommRingCat.comp_apply]

set_option maxHeartbeats 40000 in
private def lineMap (S : ComplexScheme) (z : Γ(S.left, ⊤)) : S ⟶ affineLine := by
  let k := (Scheme.ΓSpecIso complexRing).inv ≫ S.hom.appTop
  let φ : lineRing ⟶ Γ(S.left, ⊤) := CommRingCat.ofHom (Polynomial.eval₂RingHom k.hom z)
  let g := (ΓSpec.adjunction.homEquiv S.left (Opposite.op lineRing)) φ.op
  have hg : (Scheme.ΓSpecIso lineRing).inv ≫ g.appTop = φ :=
    ΓSpecIso_inv_ΓSpec_adjunction_homEquiv φ
  refine Over.homMk g ?_
  apply ext_to_Spec
  change (Scheme.ΓSpecIso complexRing).inv ≫
    (g ≫ Spec.map (CommRingCat.ofHom Polynomial.C)).appTop = k
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
    Category.assoc, hg]
  ext b
  exact Polynomial.eval₂_C _ _

set_option maxHeartbeats 40000 in
private theorem coordinate_lineMap (S : ComplexScheme) (z : Γ(S.left, ⊤)) :
    coordinate (lineMap S z) = z := by
  let k := (Scheme.ΓSpecIso complexRing).inv ≫ S.hom.appTop
  let φ : lineRing ⟶ Γ(S.left, ⊤) := CommRingCat.ofHom (Polynomial.eval₂RingHom k.hom z)
  change ((Scheme.ΓSpecIso lineRing).inv ≫
    ((ΓSpec.adjunction.homEquiv S.left (Opposite.op lineRing)) φ.op).appTop) Polynomial.X = z
  rw [ΓSpecIso_inv_ΓSpec_adjunction_homEquiv]
  exact Polynomial.eval₂_X _ _

set_option maxHeartbeats 40000 in
private theorem coordinate_injective (S : ComplexScheme) :
    Function.Injective (coordinate (S := S)) := by
  intro f g h
  apply Over.OverMorphism.ext
  apply ext_to_Spec
  change (Scheme.ΓSpecIso lineRing).inv ≫ f.left.appTop =
    (Scheme.ΓSpecIso lineRing).inv ≫ g.left.appTop
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro b
    let f' : S.left ⟶ Spec lineRing := f.left
    let g' : S.left ⟶ Spec lineRing := g.left
    let k : complexRing ⟶ lineRing := CommRingCat.ofHom Polynomial.C
    have hf : f' ≫ Spec.map k = S.hom := Over.w f
    have hg : g' ≫ Spec.map k = S.hom := Over.w g
    have he := congrArg (fun u : S.left ⟶ complexBase ↦
      (Scheme.ΓSpecIso complexRing).inv ≫ u.appTop) (hf.trans hg.symm)
    simp only [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality] at he
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) b
  · exact h

set_option maxHeartbeats 40000 in
private def linePoint (z : ℂ) : complexPoint ⟶ affineLine :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom z))) (by
    change Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom z)) ≫
      Spec.map (CommRingCat.ofHom Polynomial.C) = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext b
    simp)

set_option maxHeartbeats 40000 in
private theorem coordinate_linePoint (z : ℂ) :
    coordinate (linePoint z) = (Scheme.ΓSpecIso complexRing).inv z := by
  change ((Scheme.ΓSpecIso lineRing).inv ≫
    (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom z))).appTop) Polynomial.X = _
  rw [← Scheme.ΓSpecIso_inv_naturality]
  change (Scheme.ΓSpecIso complexRing).inv ((Polynomial.evalRingHom z) Polynomial.X) = _
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_X]

set_option maxHeartbeats 40000 in
private theorem linePoint_neq :
    (linePoint 0).left (⊥ : PrimeSpectrum ℂ) ≠ (linePoint 1).left (⊥ : PrimeSpectrum ℂ) := by
  intro h
  have h' := congrArg (fun p : PrimeSpectrum (Polynomial ℂ) ↦
    Polynomial.X ∈ p.asIdeal) h
  have h0 : Polynomial.X ∈ ((linePoint 0).left (⊥ : PrimeSpectrum ℂ)).asIdeal := by
    change (Polynomial.evalRingHom (0 : ℂ)) Polynomial.X ∈ (⊥ : Ideal ℂ)
    simp
  have h1 : Polynomial.X ∉ ((linePoint 1).left (⊥ : PrimeSpectrum ℂ)).asIdeal := by
    change (Polynomial.evalRingHom (1 : ℂ)) Polynomial.X ∉ (⊥ : Ideal ℂ)
    simp
  exact h1 (h' ▸ h0)

set_option maxHeartbeats 40000 in
private def scaleFamily {C : ComplexScheme} (u : C ⟶ affineLine) :
    C ⨯ affineLine ⟶ affineLine :=
  lineMap _ ((prod.fst : C ⨯ affineLine ⟶ C).left.appTop (coordinate u) *
    (prod.snd : C ⨯ affineLine ⟶ affineLine).left.appTop (coordinate (𝟙 affineLine)))

set_option maxHeartbeats 40000 in
private theorem marked_scaleFamily {C : ComplexScheme} (u : C ⟶ affineLine)
    (d : complexPoint ⟶ C) :
    markedSection d affineLine ≫ scaleFamily u =
      lineMap affineLine
        (((structureMap affineLine ≫ d).left.appTop (coordinate u)) *
          coordinate (𝟙 affineLine)) := by
  apply coordinate_injective
  rw [coordinate_comp, scaleFamily, coordinate_lineMap, coordinate_lineMap, map_mul]
  have h₁ : markedSection d affineLine ≫ prod.fst = structureMap affineLine ≫ d := by
    exact prod.lift_fst _ _
  have h₂ : markedSection d affineLine ≫ prod.snd = 𝟙 affineLine := by
    exact prod.lift_snd _ _
  simp only [← appTop_apply_comp, h₁, h₂, appTop_apply_id]

/- Polynomial Fermat excludes a rational parametrization of the quartic. -/
private theorem rational_quartic_constant {x y : RatFunc ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ 4 + y ^ 4 = 1) :
    ∃ z : ℂ, x = RatFunc.C z := by
  let A := Polynomial ℂ
  let φ := algebraMap A (RatFunc ℂ)
  let a := x.num * y.denom
  let b := y.num * x.denom
  let c := x.denom * y.denom
  have ha : a ≠ 0 := mul_ne_zero (RatFunc.num_ne_zero hx) y.denom_ne_zero
  have hb : b ≠ 0 := mul_ne_zero (RatFunc.num_ne_zero hy) x.denom_ne_zero
  have hc : c ≠ 0 := mul_ne_zero x.denom_ne_zero y.denom_ne_zero
  have hc' : φ c ≠ 0 := RatFunc.algebraMap_ne_zero hc
  have hx' : φ a / φ c = x := by
    change φ (x.num * y.denom) / φ (x.denom * y.denom) = x
    rw [map_mul, map_mul, mul_div_mul_right _ _ (RatFunc.algebraMap_ne_zero y.denom_ne_zero)]
    exact x.num_div_denom
  have hy' : φ b / φ c = y := by
    change φ (y.num * x.denom) / φ (x.denom * y.denom) = y
    rw [mul_comm x.denom y.denom, map_mul, map_mul,
      mul_div_mul_right _ _ (RatFunc.algebraMap_ne_zero x.denom_ne_zero)]
    exact y.num_div_denom
  have habc : a ^ 4 + b ^ 4 = c ^ 4 := by
    apply RatFunc.algebraMap_injective
    rw [map_add, map_pow, map_pow, map_pow]
    rw [← hx', ← hy', div_pow, div_pow, ← add_div,
      div_eq_iff (pow_ne_zero _ hc'), one_mul] at h
    exact h
  obtain ⟨d, a', b', c', ⟨ea, _, ec⟩, ua, _, uc⟩ :=
    fermatLastTheoremWith'_polynomial (k := ℂ) (n := 4) (by decide)
      (by norm_num) a b c ha hb hc habc
  obtain ⟨α, _, hα⟩ := Polynomial.isUnit_iff.mp ua
  obtain ⟨γ, _, hγ⟩ := Polynomial.isUnit_iff.mp uc
  have hd : φ d ≠ 0 := RatFunc.algebraMap_ne_zero (by
    intro hd
    apply hc
    rw [ec, hd, mul_zero])
  refine ⟨α / γ, ?_⟩
  rw [← hx', ea, ec, map_mul, map_mul, mul_div_mul_right _ _ hd, ← hα, ← hγ]
  change algebraMap A (RatFunc ℂ) (Polynomial.C α) /
    algebraMap A (RatFunc ℂ) (Polynomial.C γ) = _
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_C, map_div₀]

private def quarticPolynomial : Polynomial (Polynomial ℂ) :=
  Polynomial.X ^ 4 + Polynomial.C (Polynomial.X ^ 4 - 1)

private theorem quarticDegree : quarticPolynomial.natDegree = 4 :=
  Polynomial.natDegree_X_pow_add_C

private def quarticPair : StandardEtalePair (Polynomial ℂ) where
  f := quarticPolynomial
  monic_f := Polynomial.monic_X_pow_add_C _ (by decide)
  g := quarticPolynomial.derivative
  cond := ⟨1, 0, 1, by simp⟩

private theorem quarticIrreducible : Irreducible quarticPolynomial := by
  let p : Polynomial ℂ := Polynomial.X - Polynomial.C 1
  let P : Ideal (Polynomial ℂ) := Ideal.span {p}
  have hP : P.IsPrime := (Ideal.span_singleton_prime (Polynomial.X_sub_C_ne_zero 1)).2
    (Polynomial.prime_X_sub_C 1)
  have h0 : quarticPolynomial.coeff 0 = Polynomial.X ^ 4 - 1 := by
    rw [quarticPolynomial, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_zero]
    norm_num
  have hE : quarticPolynomial.IsEisensteinAt P := by
    have hm : quarticPolynomial.Monic := quarticPair.monic_f
    refine hm.isEisensteinAt_of_mem_of_notMem hP.ne_top ?_ ?_
    · intro n hn
      rw [quarticDegree] at hn
      by_cases hz : n = 0
      · subst n
        rw [h0]
        change _ ∈ Ideal.span {p}
        rw [Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot]
        simp [p, Polynomial.IsRoot]
      · have hne : n ≠ 4 := Nat.ne_of_lt hn
        simp only [quarticPolynomial, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C,
          if_neg hz, if_neg hne, zero_add, Ideal.zero_mem]
    · rw [h0]
      change _ ∉ (Ideal.span {p}) ^ 2
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      rintro ⟨q, hq⟩
      have he := congrArg (fun f : Polynomial ℂ ↦ f.derivative.eval 1) hq
      norm_num [Polynomial.derivative_mul, Polynomial.derivative_pow, p] at he
  exact hE.irreducible hP quarticPair.monic_f.isPrimitive (by rw [quarticDegree]; decide)

private theorem quarticDerivative :
    quarticPolynomial.derivative = Polynomial.C (4 : Polynomial ℂ) * Polynomial.X ^ 3 := by
  rw [quarticPolynomial, Polynomial.derivative_add, Polynomial.derivative_C, add_zero,
    Polynomial.derivative_X_pow]
  norm_num

private theorem quarticDerivative_ne : quarticPolynomial.derivative ≠ 0 := by
  rw [quarticDerivative]
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr (by norm_num)) (pow_ne_zero _ Polynomial.X_ne_zero)

private theorem quarticDerivative_degree : quarticPolynomial.derivative.natDegree = 3 := by
  rw [quarticDerivative, Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X_pow]

private abbrev quarticBase := Polynomial ℂ
private abbrev quarticAdjoin := AdjoinRoot quarticPair.f
private abbrev quarticDenom : quarticAdjoin := AdjoinRoot.mk quarticPair.f quarticPair.g

private theorem quarticDenom_ne : quarticDenom ≠ 0 := by
  apply AdjoinRoot.mk_ne_zero_of_natDegree_lt quarticPair.monic_f quarticDerivative_ne
  change quarticPolynomial.derivative.natDegree < quarticPolynomial.natDegree
  rw [quarticDerivative_degree, quarticDegree]
  decide

private instance : IsDomain (AdjoinRoot quarticPair.f) :=
  AdjoinRoot.isDomain_of_prime (irreducible_iff_prime.mp quarticIrreducible)

private instance : IsDomain quarticPair.Ring := by
  haveI : IsDomain (Localization.Away (AdjoinRoot.mk quarticPair.f quarticPair.g)) :=
    IsLocalization.Away.isDomain (R := AdjoinRoot quarticPair.f) _
      (x := AdjoinRoot.mk quarticPair.f quarticPair.g) quarticDenom_ne
  let e := quarticPair.equivAwayAdjoinRoot.toRingEquiv
  exact Function.Injective.isDomain e e.injective

private noncomputable def quarticComplexMap : ℂ →+* quarticPair.Ring :=
  (algebraMap quarticBase quarticPair.Ring).comp Polynomial.C

private noncomputable def quarticScheme : ComplexScheme :=
  Over.mk (Spec.map (CommRingCat.ofHom quarticComplexMap))

private noncomputable def quarticEvaluation (z : ℂ) (hz : z = 1 ∨ z = -1) :
    quarticPair.Ring →+* ℂ := by
  letI : Algebra quarticBase ℂ := (Polynomial.evalRingHom 0).toAlgebra
  have hp : quarticPair.HasMap z := by
    constructor
    · change Polynomial.aeval z quarticPolynomial = 0
      rw [quarticPolynomial, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        map_sub, map_pow, map_one]
      change z ^ 4 + (((Polynomial.evalRingHom 0) Polynomial.X) ^ 4 - 1) = 0
      rcases hz with rfl | rfl <;> norm_num
    · change IsUnit (Polynomial.aeval z quarticPolynomial.derivative)
      rw [quarticDerivative, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        map_ofNat, isUnit_iff_ne_zero]
      rcases hz with rfl | rfl <;> norm_num
  exact (quarticPair.lift z hp).toRingHom

private theorem quarticEvaluation_base (z : ℂ) (hz : z = 1 ∨ z = -1) (p : quarticBase) :
    quarticEvaluation z hz (algebraMap quarticBase quarticPair.Ring p) = p.eval 0 := by
  letI : Algebra quarticBase ℂ := (Polynomial.evalRingHom 0).toAlgebra
  change _ = (algebraMap quarticBase ℂ) p
  exact (quarticPair.lift z _).commutes p

private theorem quarticEvaluation_X (z : ℂ) (hz : z = 1 ∨ z = -1) :
    quarticEvaluation z hz quarticPair.X = z := by
  letI : Algebra quarticBase ℂ := (Polynomial.evalRingHom 0).toAlgebra
  exact quarticPair.lift_X _ _

private noncomputable def quarticPoint (z : ℂ) (hz : z = 1 ∨ z = -1) :
    complexPoint ⟶ quarticScheme := by
  refine Over.homMk (Spec.map (CommRingCat.ofHom (quarticEvaluation z hz))) ?_
  change Spec.map (CommRingCat.ofHom (quarticEvaluation z hz)) ≫
    Spec.map (CommRingCat.ofHom quarticComplexMap) = 𝟙 _
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext b
  change quarticEvaluation z hz (algebraMap quarticBase quarticPair.Ring (Polynomial.C b)) = b
  rw [quarticEvaluation_base, Polynomial.eval_C]

private noncomputable def quarticInterpolation : quarticScheme ⟶ affineLine := by
  let z : quarticPair.Ring := (1 - quarticPair.X) * quarticComplexMap (2⁻¹ : ℂ)
  let φ := Polynomial.eval₂RingHom quarticComplexMap z
  refine Over.homMk (Spec.map (CommRingCat.ofHom φ)) ?_
  change Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom Polynomial.C) =
    Spec.map (CommRingCat.ofHom quarticComplexMap)
  rw [← Spec.map_comp]
  congr 1
  ext b
  exact Polynomial.eval₂_C _ _

private theorem quarticSmooth : Smooth quarticScheme.hom := by
  let φ : CommRingCat.of quarticBase ⟶ CommRingCat.of quarticPair.Ring :=
    CommRingCat.ofHom (algebraMap quarticBase quarticPair.Ring)
  let ψ : complexRing ⟶ CommRingCat.of quarticBase := CommRingCat.ofHom Polynomial.C
  haveI : Smooth (Spec.map φ) := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).2
    exact RingHom.smooth_algebraMap.mpr
      (inferInstance : Algebra.Smooth quarticBase quarticPair.Ring)
  haveI : Smooth (Spec.map ψ) := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).2
    change (Polynomial.C : ℂ →+* Polynomial ℂ).Smooth
    letI : Algebra.Smooth ℂ (MvPolynomial PUnit.{1} ℂ) :=
      ⟨inferInstance, inferInstance⟩
    exact RingHom.smooth_algebraMap.mpr
      (Algebra.Smooth.of_equiv (MvPolynomial.pUnitAlgEquiv ℂ :
        MvPolynomial PUnit.{1} ℂ ≃ₐ[ℂ] Polynomial ℂ))
  change Smooth (Spec.map (ψ ≫ φ))
  rw [Spec.map_comp]
  infer_instance

private theorem quarticVariety : IsVariety quarticScheme := by
  haveI : Smooth quarticScheme.hom := quarticSmooth
  refine ⟨?_, ?_, inferInstance, ?_⟩
  · change IsIntegral (Spec (CommRingCat.of quarticPair.Ring))
    infer_instance
  · change IsSeparated (Spec.map (CommRingCat.ofHom quarticComplexMap))
    infer_instance
  · change QuasiCompact (Spec.map (CommRingCat.ofHom quarticComplexMap))
    infer_instance

private theorem quarticInterpolation_point (z : ℂ) (hz : z = 1 ∨ z = -1) :
    quarticPoint z hz ≫ quarticInterpolation = linePoint ((1 - z) * 2⁻¹) := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro b
    change quarticEvaluation z hz (Polynomial.eval₂ quarticComplexMap _ (Polynomial.C b)) =
      (Polynomial.evalRingHom _) (Polynomial.C b)
    rw [Polynomial.eval₂_C, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    change quarticEvaluation z hz (algebraMap quarticBase quarticPair.Ring (Polynomial.C b)) = b
    rw [quarticEvaluation_base, Polynomial.eval_C]
  · change quarticEvaluation z hz (Polynomial.eval₂ quarticComplexMap _ Polynomial.X) =
      (Polynomial.evalRingHom _) Polynomial.X
    rw [Polynomial.eval₂_X, Polynomial.coe_evalRingHom, Polynomial.eval_X,
      map_mul, map_sub, map_one, quarticEvaluation_X]
    change (1 - z) * quarticEvaluation z hz
      (algebraMap quarticBase quarticPair.Ring (Polynomial.C (2⁻¹ : ℂ))) = _
    rw [quarticEvaluation_base, Polynomial.eval_C]

private theorem quartic_base_injective :
    Function.Injective (algebraMap quarticBase quarticPair.Ring) := by
  let e := quarticPair.equivAwayAdjoinRoot
  have h₁ : Function.Injective (algebraMap quarticBase (AdjoinRoot quarticPair.f)) := by
    apply (injective_iff_map_eq_zero _).2
    intro p hp
    by_contra h
    apply AdjoinRoot.mk_ne_zero_of_natDegree_lt quarticPair.monic_f
      (Polynomial.C_ne_zero.mpr h) _ hp
    change (Polynomial.C p).natDegree < quarticPolynomial.natDegree
    rw [Polynomial.natDegree_C, quarticDegree]
    decide
  have h₂ : Function.Injective
      (algebraMap (AdjoinRoot quarticPair.f) (Localization.Away (AdjoinRoot.mk quarticPair.f quarticPair.g))) :=
    IsLocalization.injective _ (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr quarticDenom_ne))
  intro a b h
  apply h₁
  apply h₂
  simpa only [← IsScalarTower.algebraMap_apply, ← e.commutes] using congrArg e h

private theorem quartic_relation :
    (algebraMap quarticBase quarticPair.Ring Polynomial.X) ^ 4 + quarticPair.X ^ 4 = 1 := by
  have h := quarticPair.hasMap_X.1
  change Polynomial.aeval quarticPair.X quarticPolynomial = 0 at h
  rw [quarticPolynomial, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    map_sub, map_pow, map_one] at h
  exact sub_eq_zero.mp (by simpa only [add_sub_assoc, add_comm] using h)

private theorem generic_bot (R : Type*) [CommRing R] [IsDomain R] :
    IsGenericPoint (⊥ : PrimeSpectrum R) Set.univ := by
  rw [IsGenericPoint, PrimeSpectrum.closure_singleton]
  simp

private theorem open_range_contains_bot {Y : Scheme} {R : CommRingCat} [IsDomain R]
    [Nonempty Y] (f : Y ⟶ Spec R) [IsOpenImmersion f] :
    (⊥ : PrimeSpectrum R) ∈ Set.range f := by
  apply ((generic_bot R).mem_open_set_iff f.isOpenEmbedding.isOpen_range).2
  obtain ⟨y⟩ := ‹Nonempty Y›
  exact ⟨f y, Set.mem_univ _, Set.mem_range_self y⟩

private theorem quarticIrrational : IsIrrational quarticScheme := by
  rintro ⟨U, i, j, hn, hi, hj⟩
  letI := hn
  letI := hi
  letI := hj
  let Q := CommRingCat.of quarticPair.Ring
  let F := CommRingCat.of (RatFunc ℂ)
  let i' : U.left ⟶ Spec Q := i.left
  let j' : U.left ⟶ Spec lineRing := j.left
  letI : IsOpenImmersion i' := hi
  letI : IsOpenImmersion j' := hj
  let a : lineRing ⟶ F := CommRingCat.ofHom (algebraMap quarticBase (RatFunc ℂ))
  let l := Spec.map a
  let p : Spec F := (⊥ : PrimeSpectrum (RatFunc ℂ))
  have hl : l p = (⊥ : PrimeSpectrum quarticBase) := by
    apply PrimeSpectrum.ext
    ext x
    change (algebraMap quarticBase (RatFunc ℂ)) x ∈ (⊥ : Ideal (RatFunc ℂ)) ↔
      x ∈ (⊥ : Ideal quarticBase)
    simp only [Ideal.mem_bot]
    exact map_eq_zero_iff _ (RatFunc.algebraMap_injective ℂ)
  have hr : Set.range l ⊆ Set.range j' := by
    rintro _ ⟨q, rfl⟩
    rw [Subsingleton.elim q p, hl]
    exact open_range_contains_bot j'
  let w := IsOpenImmersion.lift j' l hr
  have hwj : w ≫ j' = l := IsOpenImmersion.lift_fac _ _ _
  let g : Spec F ⟶ Spec Q := w ≫ i'
  let φ : Q ⟶ F := (Scheme.ΓSpecIso Q).inv ≫ g.appTop ≫ (Scheme.ΓSpecIso F).hom
  have hφ : Spec.map φ = g := by
    apply ext_to_Spec
    change (Scheme.ΓSpecIso Q).inv ≫ (Spec.map φ).appTop =
      (Scheme.ΓSpecIso Q).inv ≫ g.appTop
    rw [← Scheme.ΓSpecIso_inv_naturality]
    simp [φ]
  have hg : g p = (⊥ : PrimeSpectrum quarticPair.Ring) := by
    obtain ⟨v, hv⟩ := open_range_contains_bot i'
    have hwp : j' (w p) = (⊥ : PrimeSpectrum quarticBase) := by
      rw [← Scheme.Hom.comp_apply, hwj, hl]
    have hsp : w p ⤳ v := by
      apply j'.isOpenEmbedding.isInducing.specializes_iff.1
      rw [hwp]
      exact (generic_bot quarticBase).specializes (Set.mem_univ _)
    have hv' := hsp.map i'.continuous
    rw [hv] at hv'
    change (i' (w p) : PrimeSpectrum quarticPair.Ring) ⤳
      (⊥ : PrimeSpectrum quarticPair.Ring) at hv'
    let q : PrimeSpectrum quarticPair.Ring := i' (w p)
    let b : PrimeSpectrum quarticPair.Ring := ⊥
    have hqb : q ≤ b := (PrimeSpectrum.le_iff_specializes q b).mpr hv'
    have hbq : b ≤ q := bot_le
    exact show q = b from le_antisymm hqb hbq
  have hin : Function.Injective φ := by
    apply (injective_iff_map_eq_zero φ.hom).2
    intro x hx
    have h : (Spec.map φ) p = (⊥ : PrimeSpectrum quarticPair.Ring) := hφ ▸ hg
    have hmem : x ∈ ((Spec.map φ) p).asIdeal := by
      change φ x ∈ (⊥ : Ideal (RatFunc ℂ))
      exact Ideal.mem_bot.mpr hx
    rw [h] at hmem
    exact Ideal.mem_bot.mp hmem
  have hs : g ≫ Spec.map (CommRingCat.ofHom quarticComplexMap) =
      l ≫ Spec.map (CommRingCat.ofHom Polynomial.C) := by
    change (w ≫ i.left) ≫ quarticScheme.hom = l ≫ affineLine.hom
    rw [Category.assoc, Over.w i, ← Over.w j, ← Category.assoc]
    exact congrArg (· ≫ affineLine.hom) hwj
  have hconst (z : ℂ) : φ (quarticComplexMap z) = RatFunc.C z := by
    have hc : CommRingCat.ofHom quarticComplexMap ≫ φ =
        CommRingCat.ofHom Polynomial.C ≫ a := by
      apply Spec.map_injective
      rw [Spec.map_comp, hφ, Spec.map_comp]
      exact hs
    change φ (quarticComplexMap z) = RatFunc.C z
    rw [show φ (quarticComplexMap z) = a (Polynomial.C z) from
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hc) z]
    exact RatFunc.algebraMap_C z
  let x := algebraMap quarticBase quarticPair.Ring Polynomial.X
  let y := quarticPair.X
  have hx : x ≠ 0 := by
    intro h
    apply (Polynomial.X_ne_zero : (Polynomial.X : quarticBase) ≠ 0)
    exact quartic_base_injective (by simpa only [map_zero] using h)
  have hy : y ≠ 0 := by
    intro h
    have hh := congrArg (quarticEvaluation 1 (Or.inl rfl)) h
    change quarticEvaluation 1 (Or.inl rfl) quarticPair.X = _ at hh
    rw [quarticEvaluation_X, map_zero] at hh
    exact one_ne_zero hh
  obtain ⟨z, hz⟩ := rational_quartic_constant (map_ne_zero_iff _ hin |>.2 hx)
    (map_ne_zero_iff _ hin |>.2 hy) (by
      simpa only [map_add, map_pow, map_one] using congrArg φ.hom quartic_relation)
  have h : (Polynomial.X : quarticBase) = Polynomial.C z :=
    quartic_base_injective (hin (hz.trans (hconst z).symm))
  have h1 := congrArg (fun f : quarticBase ↦ f.coeff 1) h
  norm_num at h1

private theorem quarticDimension : topologicalKrullDim quarticScheme.left = 1 := by
  change topologicalKrullDim (PrimeSpectrum quarticPair.Ring) = 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  apply le_antisymm
  · let D := AdjoinRoot quarticPair.f
    let q : D := AdjoinRoot.mk quarticPair.f quarticPair.g
    let L := Localization.Away q
    letI : Module.Finite quarticBase D := (AdjoinRoot.powerBasis' quarticPair.monic_f).finite
    have h₁ : ringKrullDim L ≤ ringKrullDim D := by
      rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
        ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
      exact (PrimeSpectrum.localization_away_isOpenEmbedding L q).isInducing.topologicalKrullDim_le
    have h₂ : ringKrullDim D ≤ ringKrullDim quarticBase :=
      Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap quarticBase D))
        (fun {a b} h ↦ by
          letI : a.asIdeal.IsPrime := a.isPrime
          exact Ideal.IsIntegral.comap_lt_comap h)
    rw [ringKrullDim_eq_of_ringEquiv quarticPair.equivAwayAdjoinRoot.toRingEquiv]
    refine h₁.trans (h₂.trans_eq ?_)
    rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field ℂ, zero_add]
  · let p := PrimeSpectrum.comap (quarticEvaluation 1 (Or.inl rfl)) (⊥ : PrimeSpectrum ℂ)
    have hp : (⊥ : PrimeSpectrum quarticPair.Ring) < p := by
      apply lt_of_le_of_ne bot_le
      intro h
      have hm : quarticPair.X - 1 ∈ p.asIdeal := by
        change quarticEvaluation 1 (Or.inl rfl) (quarticPair.X - 1) ∈ (⊥ : Ideal ℂ)
        rw [map_sub, quarticEvaluation_X, map_one, sub_self]
        exact Ideal.zero_mem _
      rw [← h] at hm
      have he := congrArg (quarticEvaluation (-1) (Or.inr rfl)) (Ideal.mem_bot.mp hm)
      rw [map_sub, quarticEvaluation_X, map_one, map_zero] at he
      norm_num at he
    apply (Order.le_krullDim_iff (n := 1)).2
    refine ⟨⟨1, fun k ↦ if k = 0 then ⊥ else p, ?_⟩, rfl⟩
    intro k
    fin_cases k
    simpa using hp

private theorem affineCurveExample :
    ∃ (C : ComplexScheme) (c d : complexPoint ⟶ C) (u : C ⟶ affineLine),
      IsAffine C.left ∧ IsVariety C ∧ Smooth C.hom ∧
      topologicalKrullDim C.left = 1 ∧ IsIrrational C ∧
      c ≫ u = linePoint 0 ∧ d ≫ u = linePoint 1 := by
  refine ⟨quarticScheme, quarticPoint 1 (Or.inl rfl), quarticPoint (-1) (Or.inr rfl),
    quarticInterpolation, ?_, quarticVariety, quarticSmooth, quarticDimension,
    quarticIrrational, ?_, ?_⟩
  · change IsAffine (Spec (CommRingCat.of quarticPair.Ring))
    infer_instance
  · rw [quarticInterpolation_point]
    simp
  · rw [quarticInterpolation_point]
    congr 1
    norm_num

/- The two projective charts are affine lines by dehomogenization. -/
private abbrev planeRing := MvPolynomial (Fin 2) ℂ
private abbrev planeGrading := MvPolynomial.homogeneousSubmodule (Fin 2) ℂ
private instance : GradedAlgebra planeGrading := MvPolynomial.gradedAlgebra
private abbrev var (i : Fin 2) : planeRing := MvPolynomial.X i
private abbrev chartRing (i : Fin 2) := HomogeneousLocalization.Away planeGrading (var i)

private theorem var_degree (i : Fin 2) : var i ∈ planeGrading 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X ℂ i)

private def chartEval (i : Fin 2) : planeRing →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun j ↦ if j = i then 1 else Polynomial.X)

private theorem chartEval_var (i j : Fin 2) :
    chartEval i (var j) = if j = i then 1 else Polynomial.X := by
  simp [chartEval]

private theorem chartEval_monomial (i : Fin 2) (d : Fin 2 →₀ ℕ) (a : ℂ) :
    chartEval i (MvPolynomial.monomial d a) =
      Polynomial.C a * Polynomial.X ^ d (Equiv.swap 0 1 i) := by
  rw [MvPolynomial.monomial_eq, map_mul]
  simp only [chartEval, MvPolynomial.eval₂Hom_C]
  change _ * chartEval i (d.prod fun n e ↦ var n ^ e) = _
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod, Fin.prod_univ_two,
    map_pow, map_pow, chartEval_var, chartEval_var]
  fin_cases i <;> simp

private theorem chartEval_homogeneous (i : Fin 2) (p : planeRing) (n : ℕ)
    (hp : p ∈ planeGrading n) (h : chartEval i p = 0) : p = 0 := by
  classical
  by_contra hn
  obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr
    (show p.support ≠ ∅ by simpa using hn)
  have hdeg (b : Fin 2 →₀ ℕ) (hb : b ∈ p.support) : b 0 + b 1 = n := by
    have hdg := (MvPolynomial.mem_homogeneousSubmodule _ _).1 hp
      (MvPolynomial.mem_support_iff.mp hb)
    rw [Finsupp.weight_apply] at hdg
    simp only [Pi.one_apply, nsmul_eq_mul, mul_one] at hdg
    rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hdg
  have he (b : Fin 2 →₀ ℕ) (hb : b ∈ p.support)
      (hbd : b (Equiv.swap 0 1 i) = d (Equiv.swap 0 1 i)) : b = d := by
    have hb' := hdeg b hb
    have hd' := hdeg d hd
    have hh : b 0 = d 0 ∧ b 1 = d 1 := by
      fin_cases i
      · have hv : b 1 = d 1 := by simpa using hbd
        exact ⟨by omega, hv⟩
      · have hv : b 0 = d 0 := by simpa using hbd
        exact ⟨hv, by omega⟩
    apply Finsupp.ext
    intro j
    fin_cases j
    · exact hh.1
    · exact hh.2
  have hcoeff : (chartEval i p).coeff (d (Equiv.swap 0 1 i)) = p.coeff d := by
    conv_lhs => rw [MvPolynomial.as_sum p]
    rw [map_sum, Polynomial.finset_sum_coeff]
    rw [Finset.sum_eq_single d]
    · rw [chartEval_monomial, Polynomial.coeff_C_mul_X_pow]
      simp
    · intro b hb hbd
      rw [chartEval_monomial, Polynomial.coeff_C_mul_X_pow]
      simp [show d (Equiv.swap 0 1 i) ≠ b (Equiv.swap 0 1 i) from
        fun e ↦ hbd (he b hb e.symm)]
    · exact fun h ↦ (h hd).elim
  rw [h, Polynomial.coeff_zero] at hcoeff
  exact (MvPolynomial.mem_support_iff.mp hd) hcoeff.symm

private theorem chartEval_powers (i : Fin 2) (z : Submonoid.powers (var i)) :
    chartEval i z = 1 := by
  obtain ⟨n, hn⟩ := z.property
  rw [← hn, map_pow, chartEval_var, if_pos rfl, one_pow]

private def chartLocalizationMap (i : Fin 2) : Localization.Away (var i) →+* Polynomial ℂ :=
  IsLocalization.lift (fun z ↦ by rw [chartEval_powers i z]; exact isUnit_one)

private def chartMap (i : Fin 2) : chartRing i →+* Polynomial ℂ :=
  (chartLocalizationMap i).comp
    { toFun := HomogeneousLocalization.val
      map_zero' := by simp
      map_one' := by simp
      map_add' := by intros; simp
      map_mul' := by intros; simp }

set_option maxHeartbeats 140000 in
private theorem chartMap_mk (i : Fin 2) (n : ℕ) (p : planeRing)
    (hp : p ∈ planeGrading (n • (1 : ℕ))) :
    chartMap i (HomogeneousLocalization.Away.mk planeGrading (var_degree i) n p hp) =
      chartEval i p := by
  rw [chartMap, RingHom.comp_apply]
  change chartLocalizationMap i
    (HomogeneousLocalization.val
      (HomogeneousLocalization.Away.mk planeGrading (var_degree i) n p hp)) = _
  rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk']
  apply (IsLocalization.lift_mk'_spec _ _ _ _).2
  rw [chartEval_powers i, one_mul]

private theorem chartMap_injective (i : Fin 2) : Function.Injective (chartMap i) := by
  apply (injective_iff_map_eq_zero _).2
  intro z hz
  obtain ⟨n, p, hp, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective planeGrading (var_degree i) z
  rw [chartMap_mk] at hz
  have hp' : p ∈ planeGrading n := by simpa using hp
  have hn := chartEval_homogeneous i p n hp' hz
  apply HomogeneousLocalization.val_injective (Submonoid.powers (var i))
  rw [HomogeneousLocalization.Away.val_mk]
  rw [hn, Localization.mk_eq_mk', IsLocalization.mk'_zero]
  simp

private def chartConstant (i : Fin 2) : ℂ →+* chartRing i :=
  (HomogeneousLocalization.fromZeroRingHom planeGrading (Submonoid.powers (var i))).comp
    (algebraMap ℂ (planeGrading 0))

private theorem chartMap_constant (i : Fin 2) (a : ℂ) :
    chartMap i (chartConstant i a) = Polynomial.C a := by
  have ha : MvPolynomial.C a ∈ planeGrading (0 • (1 : ℕ)) :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).2
      (by simpa using MvPolynomial.isHomogeneous_C (Fin 2) a)
  change chartMap i (HomogeneousLocalization.Away.mk planeGrading (var_degree i) 0
    (MvPolynomial.C a) ha) = _
  rw [chartMap_mk]
  simp [chartEval]

private theorem chartMap_surjective (i : Fin 2) : Function.Surjective (chartMap i) := by
  let j := Equiv.swap (0 : Fin 2) 1 i
  have hj : j ≠ i := by fin_cases i <;> decide
  let z := HomogeneousLocalization.Away.mk planeGrading (var_degree i) 1 (var j)
    (by simpa using var_degree j)
  let s := Polynomial.eval₂RingHom (chartConstant i) z
  have hs : (chartMap i).comp s = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro a
      change chartMap i (s (Polynomial.C a)) = Polynomial.C a
      rw [show s (Polynomial.C a) = chartConstant i a from Polynomial.eval₂_C _ _,
        chartMap_constant]
    · change chartMap i (s Polynomial.X) = Polynomial.X
      rw [show s Polynomial.X = z from Polynomial.eval₂_X _ _, chartMap_mk,
        chartEval_var, if_neg hj]
  intro p
  exact ⟨s p, DFunLike.congr_fun hs p⟩

private def chartIso (i : Fin 2) : chartRing i ≃+* Polynomial ℂ :=
  RingEquiv.ofBijective (chartMap i) ⟨chartMap_injective i, chartMap_surjective i⟩

private def projChart (i : Fin 2) : affineLine ⟶ projectiveSpace 1 := by
  let q := (chartIso i).toCommRingCatIso
  refine Over.homMk (Spec.map q.hom ≫ Proj.awayι planeGrading (var i) (var_degree i) (by decide)) ?_
  change (Spec.map q.hom ≫ Proj.awayι planeGrading (var i) (var_degree i) (by decide)) ≫
    (Proj.toSpecZero planeGrading ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (planeGrading 0)))) =
    Spec.map (CommRingCat.ofHom Polynomial.C)
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact chartMap_constant i a

private instance projChart_open (i : Fin 2) : IsOpenImmersion (projChart i).left := by
  let q := (chartIso i).toCommRingCatIso
  haveI : IsIso (Spec.map q.hom) := inferInstance
  change IsOpenImmersion (Spec.map q.hom ≫
    Proj.awayι planeGrading (var i) (var_degree i) (by decide))
  infer_instance

private theorem irrelevant_le_vars :
    (HomogeneousIdeal.irrelevant planeGrading).toIdeal ≤ Ideal.span (Set.range var) := by
  intro p hp
  have h0 := (HomogeneousIdeal.mem_irrelevant_iff planeGrading p).1 hp
  rw [GradedRing.proj_apply] at h0
  have hzero : MvPolynomial.homogeneousComponent 0 p = 0 :=
    (MvPolynomial.decomposition.decompose'_apply p 0).symm.trans h0
  rw [MvPolynomial.homogeneousComponent_zero, MvPolynomial.C_eq_zero] at hzero
  let I : Ideal planeRing := Ideal.span (Set.range var)
  change p ∈ I
  rw [MvPolynomial.as_sum p]
  apply I.sum_mem
  intro b hb
  have hn : b ≠ 0 := by
    intro h
    subst b
    exact (MvPolynomial.mem_support_iff.mp hb) hzero
  have hm (j : Fin 2) : var j ∈ I := Ideal.subset_span (Set.mem_range_self j)
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_two]
  apply I.mul_mem_left
  change var 0 ^ b 0 * var 1 ^ b 1 ∈ I
  by_cases h : b 0 = 0
  · have h' : b 1 ≠ 0 := by
      intro h1
      apply hn
      ext j
      fin_cases j <;> assumption
    exact I.mul_mem_left _ (I.pow_mem_of_mem (hm 1) _ (Nat.pos_of_ne_zero h'))
  · exact I.mul_mem_right _ (I.pow_mem_of_mem (hm 0) _ (Nat.pos_of_ne_zero h))

private theorem projChart_range (i : Fin 2) :
    Set.range (projChart i).left = (Proj.basicOpen planeGrading (var i) : Set (Proj planeGrading)) := by
  let q := (chartIso i).toCommRingCatIso
  let f := Proj.awayι planeGrading (var i) (var_degree i) (by decide)
  haveI : IsIso (Spec.map q.hom) := inferInstance
  change Set.range (Spec.map q.hom ≫ f) = _
  have hs : Function.Surjective (Spec.map q.hom) := by
    intro x
    refine ⟨(asIso (Spec.map q.hom)).inv x, ?_⟩
    change (asIso (Spec.map q.hom)).hom ((asIso (Spec.map q.hom)).inv x) = x
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
    rfl
  have hf : Set.range (Spec.map q.hom ≫ f) = Set.range f := by
    rw [show ⇑(Spec.map q.hom ≫ f) = f ∘ Spec.map q.hom from rfl, Set.range_comp,
      Set.range_eq_univ.mpr hs, Set.image_univ]
  rw [hf]
  exact congrArg SetLike.coe (Proj.opensRange_awayι planeGrading (var i) (var_degree i) (by decide))

private theorem projChart_covers (x : (projectiveSpace 1).left) :
    ∃ i : Fin 2, x ∈ Set.range (projChart i).left := by
  have h := Proj.iSup_basicOpen_eq_top planeGrading var irrelevant_le_vars
  have hx : x ∈ (⨆ i, Proj.basicOpen planeGrading (var i)) := by
    rw [h]
    trivial
  obtain ⟨i, hi⟩ := (TopologicalSpace.Opens.mem_iSup.mp hx)
  exact ⟨i, (projChart_range i).symm ▸ hi⟩

private theorem chart_chain_bound {U Y : Type} [TopologicalSpace U] [TopologicalSpace Y]
    (f : U → Y) (hf : Topology.IsOpenEmbedding f)
    (s : LTSeries (TopologicalSpace.IrreducibleCloseds Y))
    (h : ((s.head : Set Y) ∩ Set.range f).Nonempty) :
    (s.length : WithBot ℕ∞) ≤ topologicalKrullDim U := by
  have hn (k : Fin (s.length + 1)) : ((s k : Set Y) ∩ Set.range f).Nonempty := by
    obtain ⟨x, hx, hr⟩ := h
    exact ⟨x, s.head_le k hx, hr⟩
  let S (k : Fin (s.length + 1)) : TopologicalSpace.IrreducibleCloseds U :=
    ⟨f ⁻¹' (s k : Set Y), by
      refine ⟨?_, ?_⟩
      · obtain ⟨_, hx, u, rfl⟩ := hn k
        exact ⟨u, hx⟩
      · intro A B hA hB h₁ h₂
        obtain ⟨u, hu, huA⟩ := h₁
        obtain ⟨v, hv, hvB⟩ := h₂
        obtain ⟨_, hx, ⟨u', hu', rfl⟩, v', hv', he⟩ :=
          (s k).isIrreducible.2 (f '' A) (f '' B) (hf.isOpenMap A hA)
            (hf.isOpenMap B hB) ⟨f u, hu, u, huA, rfl⟩ ⟨f v, hv, v, hvB, rfl⟩
        exact ⟨u', hx, hu', hf.injective he ▸ hv'⟩, (s k).isClosed.preimage hf.continuous⟩
  let p : LTSeries (TopologicalSpace.IrreducibleCloseds U) :=
    ⟨s.length, S, by
      intro k
      have hk := s.step k
      change s k.castSucc < s k.succ at hk
      change S k.castSucc < S k.succ
      rw [lt_iff_le_not_ge]
      refine ⟨fun _ hx ↦ hk.le hx, ?_⟩
      intro hh
      obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp (not_le_of_gt hk)
      obtain ⟨y, hy, hy', u, rfl⟩ :=
        (s k.succ).isIrreducible.2 ((s k.castSucc : Set Y)ᶜ) (Set.range f)
          (s k.castSucc).isClosed.isOpen_compl hf.isOpen_range
          ⟨x, hx, hx'⟩ (hn k.succ)
      exact hy' (hh hy)⟩
  change (p.length : WithBot ℕ∞) ≤ topologicalKrullDim U
  unfold topologicalKrullDim Order.krullDim
  exact le_iSup (fun q ↦ (q.length : WithBot ℕ∞)) p

private theorem projDimension : topologicalKrullDim (projectiveSpace 1).left ≤ 1 := by
  unfold topologicalKrullDim Order.krullDim
  apply sSup_le
  rintro _ ⟨s, rfl⟩
  obtain ⟨x, hx⟩ := s.head.isIrreducible.1
  obtain ⟨i, hi⟩ := projChart_covers x
  have h := chart_chain_bound (projChart i).left (projChart i).left.isOpenEmbedding s
    ⟨x, hx, hi⟩
  refine h.trans_eq ?_
  change topologicalKrullDim (PrimeSpectrum (Polynomial ℂ)) = 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field ℂ, zero_add]

private theorem projIrreducible : IrreducibleSpace (Proj planeGrading) := by
  let p : ProjectiveSpectrum planeGrading :=
    ⟨⊥, Ideal.isPrime_bot, by
      intro h
      have hp := h (HomogeneousIdeal.mem_irrelevant_of_mem planeGrading (by decide : 0 < (1 : ℕ))
        (var_degree 0))
      exact MvPolynomial.X_ne_zero _ (Ideal.mem_bot.mp hp)⟩
  have hc : closure ({p} : Set (ProjectiveSpectrum planeGrading)) = Set.univ := by
    obtain ⟨s, hs⟩ := (ProjectiveSpectrum.isClosed_iff_zeroLocus planeGrading _).mp
      (isClosed_closure (s := {p}))
    have hp : p ∈ ProjectiveSpectrum.zeroLocus planeGrading s :=
      hs ▸ subset_closure (Set.mem_singleton p)
    rw [hs, Set.eq_univ_iff_forall]
    intro x
    change s ⊆ x.asHomogeneousIdeal.toIdeal
    exact fun z hz ↦ x.asHomogeneousIdeal.toIdeal.zero_mem |>
      (fun h ↦ (Ideal.mem_bot.mp (hp hz)).symm ▸ h)
  have hi : IsIrreducible (Set.univ : Set (ProjectiveSpectrum planeGrading)) :=
    hc ▸ isIrreducible_singleton.closure
  change IrreducibleSpace (ProjectiveSpectrum planeGrading)
  exact (irreducibleSpace_def _).2 hi

private theorem projReduced : AlgebraicGeometry.IsReduced (Proj planeGrading) := by
  let 𝒰 := Proj.affineOpenCoverOfIrrelevantLESpan planeGrading var var_degree
    (fun _ ↦ Nat.zero_lt_one) irrelevant_le_vars
  letI (i : 𝒰.openCover.I₀) : AlgebraicGeometry.IsReduced (𝒰.openCover.X i) := by
    let e := chartIso i
    letI : IsDomain (chartRing i) :=
      Function.Injective.isDomain e e.injective
    change AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (chartRing i)))
    infer_instance
  exact IsReduced.of_openCover _ 𝒰.openCover

private theorem projectiveLineExample :
    ∃ (X : ComplexScheme) (j : affineLine ⟶ X),
      IsIntegral X.left ∧ IsProjective X ∧ IsSeparated X.hom ∧
      IsOpenImmersion j.left ∧ topologicalKrullDim X.left ≤ 1 := by
  letI := projIrreducible
  letI := projReduced
  refine ⟨projectiveSpace 1, projChart 0, ?_, ?_, ?_, inferInstance, projDimension⟩
  · change IsIntegral (Proj planeGrading)
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  · refine ⟨1, 𝟙 _, ?_⟩
    rw [Over.id_left]
    infer_instance
  · change IsSeparated (Proj.toSpecZero planeGrading ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (planeGrading 0))))
    infer_instance

set_option maxHeartbeats 40000 in
private theorem affineLine_variety_dim :
    IsVariety affineLine ∧ topologicalKrullDim affineLine.left = 1 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · change IsIntegral (Spec lineRing)
    infer_instance
  · change IsSeparated (Spec.map (CommRingCat.ofHom Polynomial.C))
    infer_instance
  · change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom Polynomial.C))
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
    exact RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType ℂ (Polynomial ℂ))
  · change QuasiCompact (Spec.map (CommRingCat.ofHom Polynomial.C))
    infer_instance
  · change topologicalKrullDim (PrimeSpectrum (Polynomial ℂ)) = 1
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
      Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field ℂ, zero_add]

set_option maxHeartbeats 40000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168711.main) := by
  intro h
  obtain ⟨C, c, d, u, hA, hC, hsmooth, hCdim, hirr, hc, hd⟩ := affineCurveExample
  obtain ⟨X, j, hX, hproj, hsep, hj, hdim⟩ := projectiveLineExample
  letI := hA
  letI := hC.1
  letI := hC.2.2.1
  letI := hsep
  letI := hj
  let T := affineLine
  let e : C ⨯ T ⟶ X := scaleFamily u ≫ j
  let f : C ⟶ X := u ≫ j
  let t : complexPoint ⟶ T := linePoint 1
  have hc0 : (structureMap T ≫ c).left.appTop (coordinate u) = 0 := by
    rw [← coordinate_comp, Category.assoc, hc, coordinate_comp, coordinate_linePoint]
    simp only [map_zero]
  have hd1 : (structureMap T ≫ d).left.appTop (coordinate u) = 1 := by
    rw [← coordinate_comp, Category.assoc, hd, coordinate_comp, coordinate_linePoint]
    simp only [map_one]
  have hec : markedSection c T ≫ e = structureMap T ≫ (c ≫ f) := by
    have hec' : markedSection c T ≫ scaleFamily u = structureMap T ≫ linePoint 0 := by
      apply coordinate_injective
      rw [marked_scaleFamily, coordinate_lineMap, hc0, zero_mul,
        coordinate_comp, coordinate_linePoint]
      simp only [map_zero]
    change markedSection c T ≫ (scaleFamily u ≫ j) =
      structureMap T ≫ (c ≫ (u ≫ j))
    calc
      _ = (structureMap T ≫ linePoint 0) ≫ j :=
        by simpa only [Category.assoc] using congrArg (fun k ↦ k ≫ j) hec'
      _ = _ := by rw [← hc]; simp only [Category.assoc]
  have hed : markedSection d T ≫ e = j := by
    have hed' : markedSection d T ≫ scaleFamily u = 𝟙 T := by
      apply coordinate_injective
      rw [marked_scaleFamily, coordinate_lineMap, hd1, one_mul]
    change markedSection d T ≫ (scaleFamily u ≫ j) = j
    rw [← Category.assoc, hed', Category.id_comp]
  have hs : parameterSlice C t ≫ e = f := by
    have hs' : parameterSlice C t ≫ scaleFamily u = u := by
      apply coordinate_injective
      rw [coordinate_comp, scaleFamily, coordinate_lineMap, map_mul]
      have h₁ : parameterSlice C t ≫ prod.fst = 𝟙 C := prod.lift_fst _ _
      have h₂ : parameterSlice C t ≫ prod.snd = structureMap C ≫ t := prod.lift_snd _ _
      have ht1 : (structureMap C ≫ t).left.appTop (coordinate (𝟙 affineLine)) = 1 := by
        rw [← coordinate_comp, Category.comp_id, coordinate_comp]
        simp only [t, coordinate_linePoint, map_one]
      simp only [← appTop_apply_comp]
      calc
        _ = (𝟙 C : C ⟶ C).left.appTop (coordinate u) *
            (structureMap C ≫ t).left.appTop (coordinate (𝟙 affineLine)) :=
          congrArg₂ (· * ·)
            (congrArg (fun k : C ⟶ C ↦ k.left.appTop (coordinate u)) h₁)
            (congrArg (fun k : C ⟶ affineLine ↦
              k.left.appTop (coordinate (𝟙 affineLine))) h₂)
        _ = coordinate u := by rw [appTop_apply_id, ht1, mul_one]
    change parameterSlice C t ≫ (scaleFamily u ≫ j) = u ≫ j
    rw [← Category.assoc, hs']
  have hnc : ∃ p q : C.left, f.left p ≠ f.left q := by
    let p : complexPoint.left := (⊥ : PrimeSpectrum ℂ)
    refine ⟨c.left p, d.left p, ?_⟩
    intro hpd
    have h₀ : (c ≫ u).left p = (d ≫ u).left p := by
      apply j.left.isOpenEmbedding.injective
      simpa only [f, Over.comp_left, Scheme.Hom.comp_apply] using hpd
    rw [hc, hd] at h₀
    exact linePoint_neq h₀
  have hh := h C X T hC hsmooth hCdim hirr hX hproj c f hnc
    affineLine_variety_dim.1 affineLine_variety_dim.2 e
    (pointed_of_evaluation hec hed) t hs
  have hle := (topologicalKrullDim_subspace_le X.left (closure (Set.range e.left))).trans hdim
  exact (not_lt_of_ge hle) hh
