import OMAStatements.S_mo_164962

/-
Crux. For every field k, every reduced preconnected scheme X, every finite
morphism q : K ⟶ Spec k, every section s : Spec k ⟶ K of q, and every
morphism a : X ⟶ K, if there exist x : X and t : Spec k with a x = s t,
then a = (a ≫ q) ≫ s.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open OMA.S_mo_164962

universe u

private lemma finite_section_factor {k : Type u} [Field k]
    {X K : Scheme.{u}} [IsReduced X] [PreconnectedSpace X]
    (q : K ⟶ Spec (.of k)) [IsFinite q]
    (s : Spec (.of k) ⟶ K) (hs : s ≫ q = 𝟙 _) (a : X ⟶ K)
    (h : ∃ (x : X) (t : Spec (.of k)), a x = s t) : a = (a ≫ q) ≫ s := by
  -- A finite scheme over a field has an Artinian coordinate ring.
  have : IsAffine K := isAffine_of_isAffineHom q
  letI := q.appTop.hom.toAlgebra
  have : Module.Finite Γ(Spec (.of k), ⊤) Γ(K, ⊤) :=
    RingHom.finite_algebraMap.mp (q.finite_app ⊤ (isAffineOpen_top _))
  have : IsArtinianRing Γ(Spec (.of k), ⊤) :=
    (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.isArtinianRing
  have : IsArtinianRing Γ(K, ⊤) := IsArtinianRing.of_finite Γ(Spec (.of k), ⊤) _
  have : DiscreteTopology K := K.isoSpec.hom.homeomorph.symm.discreteTopology
  -- The pullback of the section has full support in the reduced source.
  obtain ⟨x, t, hxt⟩ := h
  have : IsClosedImmersion s := isClosedImmersion_of_comp_eq_id q s hs
  have : Surjective (pullback.fst a s) := by
    rw [surjective_iff, ← Set.range_eq_univ, Scheme.Pullback.range_fst]
    apply Set.eq_univ_of_forall
    intro y
    exact ⟨t, hxt.symm.trans (PreconnectedSpace.constant ‹_› a.continuous)⟩
  have : IsIso (pullback.fst a s) := isIso_of_isClosedImmersion_of_surjective _
  have hpb := pullback.condition (f := a) (g := s)
  have hq : (pullback.fst a s ≫ a) ≫ q = pullback.snd a s := by
    rw [hpb, Category.assoc, hs, Category.comp_id]
  rw [← cancel_epi (pullback.fst a s)]
  calc
    pullback.fst a s ≫ a = pullback.snd a s ≫ s := hpb
    _ = pullback.fst a s ≫ (a ≫ q) ≫ s := by
      rw [← Category.assoc, ← Category.assoc, hq]

private lemma abelianVariety_integral {k : Type u} [Field k] (A : AbelianVariety k) :
    IsIntegral A.obj.X.left := by
  have : GeometricallyIntegral A.obj.X.hom := A.property.2
  exact GeometricallyIntegral.isIntegral_of_subsingleton A.obj.X.hom

private noncomputable abbrev abelianHom {k : Type u} [Field k] {A B : AbelianVariety k} (f : A ⟶ B) :
    A.obj.X ⟶ B.obj.X := (CommGrp.forget _).map f.hom

private lemma abelianHom_isMonHom {k : Type u} [Field k]
    {A B : AbelianVariety k} (f : A ⟶ B) : IsMonHom (abelianHom f) :=
  f.hom.hom.hom.isMonHom_hom

private lemma abelianHom_injective {k : Type u} [Field k]
    {A B : AbelianVariety k} {f g : A ⟶ B} (h : abelianHom f = abelianHom g) : f = g :=
  ObjectProperty.hom_ext _ ((CommGrp.forget _).map_injective h)

theorem OMA.solution : type_of% @OMA.S_mo_164962.main := by
  intro k _ _ A B f hf
  let S := Spec (CommRingCat.of k)
  have hf₁ : IsFinite (abelianHom f).left := hf.1
  have hf₂ : Surjective (abelianHom f).left := hf.2
  constructor
  · constructor
    intro X g h w
    have : IsIntegral X.obj.X.left := abelianVariety_integral X
    have : IsMonHom (abelianHom f) := abelianHom_isMonHom f
    have : IsMonHom (abelianHom g) := abelianHom_isMonHom g
    have : IsMonHom (abelianHom h) := abelianHom_isMonHom h
    let δ : X.obj.X ⟶ A.obj.X := abelianHom g / abelianHom h
    have hδ : δ ≫ abelianHom f = 1 := by
      dsimp only [δ]
      rw [GrpObj.div_comp]
      change abelianHom (g ≫ f) / abelianHom (h ≫ f) = 1
      rw [w, div_self']
    let eA : S ⟶ A.obj.X.left := η[A.obj.X].left
    let eB : S ⟶ B.obj.X.left := η[B.obj.X].left
    have eAf : eA ≫ (abelianHom f).left = eB :=
      congrArg (fun m : 𝟙_ (Over S) ⟶ B.obj.X => m.left) (IsMonHom.one_hom (abelianHom f))
    have heX : η[X.obj.X].left ≫ δ.left = eA := by
      have he : η[X.obj.X] ≫ δ = η[A.obj.X] := by
        dsimp only [δ]
        rw [GrpObj.comp_div, IsMonHom.one_hom (abelianHom g),
          IsMonHom.one_hom (abelianHom h), div_self', Hom.one_def,
          toUnit_unit, Category.id_comp]
      exact congrArg (fun m : 𝟙_ (Over S) ⟶ A.obj.X => m.left) he
    -- The quotient of the two maps lands in the scheme-theoretic kernel.
    let K := pullback (abelianHom f).left eB
    let q : K ⟶ S := pullback.snd _ _
    have : IsFinite q := inferInstanceAs (IsFinite (pullback.snd (abelianHom f).left eB))
    let s : S ⟶ K := pullback.lift eA (𝟙 S) (by simpa only [Category.id_comp] using eAf)
    let a : X.obj.X.left ⟶ K := pullback.lift δ.left X.obj.X.hom (by
      rw [Hom.one_def] at hδ
      exact congrArg (fun m : X.obj.X ⟶ B.obj.X => m.left) hδ)
    have hs : s ≫ q = 𝟙 S := pullback.lift_snd _ _ _
    have ha : a ≫ q = X.obj.X.hom := pullback.lift_snd _ _ _
    have hs_fst : s ≫ pullback.fst (abelianHom f).left eB = eA := pullback.lift_fst _ _ _
    have ha_fst : a ≫ pullback.fst (abelianHom f).left eB = δ.left := pullback.lift_fst _ _ _
    have hpoint : η[X.obj.X].left ≫ a = s := by
      apply pullback.hom_ext
      · rw [Category.assoc, ha_fst, hs_fst]
        exact heX
      · rw [Category.assoc]
        change η[X.obj.X].left ≫ (a ≫ q) = s ≫ q
        rw [ha, hs]
        exact Over.w η[X.obj.X]
    obtain ⟨t⟩ := (inferInstance : Nonempty S)
    have ht : a (η[X.obj.X].left t) = s t := by
      rw [← Scheme.Hom.comp_apply, hpoint]
    have hconst := finite_section_factor q s hs a ⟨η[X.obj.X].left t, t, ht⟩
    have hleft : δ.left = X.obj.X.hom ≫ eA := calc
      δ.left = a ≫ pullback.fst (abelianHom f).left eB := ha_fst.symm
      _ = X.obj.X.hom ≫ eA := by rw [hconst, ha, Category.assoc, hs_fst]
    have hzero : δ = 1 := by
      apply Over.OverMorphism.ext
      rw [Hom.one_def]
      exact hleft
    exact abelianHom_injective (div_eq_one.mp hzero)
  · constructor
    intro X g h w
    have : IsIntegral B.obj.X.left := abelianVariety_integral B
    have : IsProper X.obj.X.hom := X.property.1
    have hw : (abelianHom f).left ≫ (abelianHom g).left =
        (abelianHom f).left ≫ (abelianHom h).left :=
      congrArg (fun m : A ⟶ X => (abelianHom m).left) w
    apply abelianHom_injective
    apply Over.OverMorphism.ext
    exact ext_of_isDominant_of_isSeparated X.obj.X.hom
      ((abelianHom g).w.trans (abelianHom h).w.symm) (abelianHom f).left hw

