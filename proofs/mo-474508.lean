import OMAStatements.S_mo_474508

open OMA.S_mo_474508
open CategoryTheory Limits Pretriangulated

namespace OMA.P_mo_474508

universe u
variable {R : Type u} [CommRing R]

noncomputable abbrev s := HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0
abbrev q := HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)

lemma singleBound (M : ModuleCat.{u} R) [Module.Finite R M] :
    bounded R (q.obj (s.obj M)) := by
  refine ⟨fun i => ?_, 0, 0, fun i hi => ?_⟩
  · change Module.Finite R ((s.obj M).X i : Type u)
    by_cases h : i = 0
    · subst i
      exact (Module.Finite.equiv_iff
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).toLinearEquiv).2 inferInstance
    · have : Subsingleton ((s.obj M).X i : Type u) :=
        ModuleCat.isZero_iff_subsingleton.mp
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M i h)
      infer_instance
  · exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M i (by omega)

lemma singleProj (M : ModuleCat.{u} R) [Module.Projective R M] :
    termwiseProjective R (q.obj (s.obj M)) := by
  intro i
  change Module.Projective R ((s.obj M).X i : Type u)
  by_cases h : i = 0
  · subst i
    exact Module.Projective.of_equiv
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).toLinearEquiv.symm
  · have : Subsingleton ((s.obj M).X i : Type u) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M i h)
    infer_instance

lemma coneBound {K L : CochainComplex (ModuleCat.{u} R) ℤ} (f : K ⟶ L)
    (hK : bounded R (q.obj K)) (hL : bounded R (q.obj L)) :
    bounded R (q.obj (CochainComplex.mappingCone f)) := by
  obtain ⟨hfK, a, b, hab⟩ := hK
  obtain ⟨hfL, c, d, hcd⟩ := hL
  refine ⟨fun i => ?_, min (a-1) c, max (b-1) d, fun i hi => ?_⟩
  · change Module.Finite R ((CochainComplex.mappingCone f).X i : Type u)
    letI : Module.Finite R (K.X (i+1) : Type u) := hfK (i+1)
    letI : Module.Finite R (L.X i : Type u) := hfL i
    apply (Module.Finite.equiv_iff
      ((HomologicalComplex.homotopyCofiber.XIsoBiprod f i (i+1) rfl) ≪≫
        ModuleCat.biprodIsoProd _ _).toLinearEquiv).2
    change Module.Finite R ((K.X (i+1) : Type u) × (L.X i : Type u))
    infer_instance
  · change IsZero ((CochainComplex.mappingCone f).X i)
    rw [CochainComplex.mappingCone.isZero_X_iff]
    exact ⟨hab _ (by omega), hcd _ (by omega)⟩

lemma killedStalk {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    [Module.Finite R S.X₁] [Module.Finite R S.X₂] [Module.Finite R S.X₃]
    [Module.Projective R S.X₁] [Module.Projective R S.X₂] :
    killed R (q.obj (s.obj S.X₃)) := by
  let f := s.map S.f
  let g := CochainComplex.mappingCone.descShortComplex (S.map s)
  haveI : QuasiIso g := CochainComplex.mappingCone.quasiIso_descShortComplex (hS.map_of_exact s)
  have hb := coneBound g (coneBound f (singleBound S.X₁) (singleBound S.X₂)) (singleBound S.X₃)
  have ha : acyclic R (q.obj (CochainComplex.mappingCone g)) := by
    apply ((acyclic R).trW_iff_of_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished g)).mp
    rw [← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff g).2 ‹QuasiIso g›
  intro P hP hI hgen
  have h₁ : P (q.obj (s.obj S.X₁)) := hgen _ ⟨singleBound _, Or.inr (singleProj _)⟩
  have h₂ : P (q.obj (s.obj S.X₂)) := hgen _ ⟨singleBound _, Or.inr (singleProj _)⟩
  have hc : P (q.obj (CochainComplex.mappingCone f)) :=
    P.ext_of_isTriangulatedClosed₃ _ (HomotopyCategory.mappingCone_triangleh_distinguished f) h₁ h₂
  exact P.ext_of_isTriangulatedClosed₂ _ (HomotopyCategory.mappingCone_triangleh_distinguished g)
    hc (hgen _ ⟨hb, Or.inl ha⟩)

lemma killedMap (M : FGModuleCat.{u} R) (h : killed R (q.obj (s.obj M.obj))) :
    (stalkToSingularity R).map (𝟙 M) = (stalkToSingularity R).map (0 : M ⟶ M) := by
  let F := stalkToSingularity R
  let f : s.obj M.obj ⟶ s.obj M.obj := 0
  have hc : killed R (q.obj (CochainComplex.mappingCone f)) := by
    intro P hP hI hg
    exact P.ext_of_isTriangulatedClosed₃ _ (HomotopyCategory.mappingCone_triangleh_distinguished f)
      (h P hP hI hg) (h P hP hI hg)
  have hinv : IsIso (F.map (0 : M ⟶ M)) := by
    apply (inverted R).Q_inverts
    change (killed R).trW (q.map (s.map ((ModuleCat.isFG R).ι.map (0 : M ⟶ M))))
    rw [Functor.map_zero, Functor.map_zero]
    exact ObjectProperty.trW.mk (killed R) (HomotopyCategory.mappingCone_triangleh_distinguished f) hc
  apply (cancel_mono (F.map (0 : M ⟶ M))).mp
  rw [← F.map_comp, ← F.map_comp, Category.id_comp, zero_comp]

lemma proj_torsion [IsDomain R] (x : R) (hx : x ≠ 0) {P : Type u}
    [AddCommGroup P] [Module R P] [Module.Projective R P] (p : P) (hp : x • p = 0) : p = 0 := by
  obtain ⟨i, hi⟩ := (Module.projective_def (R := R) (P := P)).mp inferInstance
  have hz : x • i p = 0 := by rw [← map_smul, hp, map_zero]
  have hzero : i p = 0 := by
    ext j
    have hh := congrArg (fun z : P →₀ R => z j) hz
    exact (mul_eq_zero.mp (show x * i p j = 0 from hh)).resolve_left hx
  exact hi.injective (by simpa only [map_zero] using hzero)

lemma distinguish [IsDomain R] (x : R) (hx : x ≠ 0) (M : FGModuleCat.{u} R)
    (z : M) (hz : x • z = 0) (hn : z ≠ 0) :
    (CategoryTheory.Quotient.functor (stableRel R)).map (𝟙 M) ≠
      (CategoryTheory.Quotient.functor (stableRel R)).map (0 : M ⟶ M) := by
  intro he
  have hr := (CategoryTheory.Quotient.functor_homRel_eq_compClosure_eqvGen
    (stableRel R) (𝟙 M) (0 : M ⟶ M)).mp he
  have hh : ∀ (a b : M ⟶ M), Relation.EqvGen (@HomRel.CompClosure _ _ (stableRel R) M M) a b →
      a.hom.hom z = b.hom.hom z := by
    intro a b h
    induction h with
    | rel a b h =>
      obtain ⟨U, V, l, f, g, r, P, hP, p, t, ht⟩ := h
      have hp : (f.hom.hom - g.hom.hom) (l.hom.hom z) = 0 := by
        have hpz : x • p.hom.hom (l.hom.hom z) = 0 := by
          rw [← map_smul, ← map_smul, hz, map_zero, map_zero]
        have hzero := proj_torsion x hx _ hpz
        have hh := congrArg (fun k : U ⟶ V => k.hom.hom (l.hom.hom z)) ht
        change (f.hom.hom - g.hom.hom) (l.hom.hom z) =
          t.hom.hom (p.hom.hom (l.hom.hom z)) at hh
        simpa only [hzero, map_zero] using hh
      change r.hom.hom (f.hom.hom (l.hom.hom z)) =
        r.hom.hom (g.hom.hom (l.hom.hom z))
      exact congrArg r.hom.hom (sub_eq_zero.mp hp)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact hn (by simpa using hh _ _ hr)

end OMA.P_mo_474508

open OMA.P_mo_474508

universe u

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474508.main) := by
  intro H
  let k := ULift ℚ
  let R := Polynomial k
  let x : R := Polynomial.X
  have hx : x ≠ 0 := Polynomial.X_ne_zero
  let I : Ideal R := Ideal.span {x}
  let M := FGModuleCat.of R (R ⧸ I)
  let f : R →ₗ[R] R := (LinearMap.id).smulRight x
  let g := (I : Submodule R R).mkQ
  have hfg : g.comp f = 0 := by
    apply LinearMap.ext
    intro y
    change g (y * x) = 0
    exact (Submodule.Quotient.mk_eq_zero _).2 (Ideal.mem_span_singleton'.2 ⟨y, rfl⟩)
  let S := ShortComplex.moduleCatMk f g hfg
  have hS : S.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · apply (ShortComplex.moduleCat_exact_iff S).2
      intro y hy
      change g y = 0 at hy
      change ∃ z : R, z * x = y
      exact Ideal.mem_span_singleton'.1 ((Submodule.Quotient.mk_eq_zero (I : Submodule R R)).1 hy)
    · apply (ModuleCat.mono_iff_injective _).2
      change Function.Injective (fun z : R => z * x)
      exact mul_left_injective₀ hx
    · exact (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _)
  letI : Module.Finite R S.X₁ := by change Module.Finite R R; infer_instance
  letI : Module.Finite R S.X₂ := by change Module.Finite R R; infer_instance
  letI : Module.Finite R S.X₃ := by change Module.Finite R (R ⧸ I); infer_instance
  letI : Module.Projective R S.X₁ := by change Module.Projective R R; infer_instance
  letI : Module.Projective R S.X₂ := by change Module.Projective R R; infer_instance
  have hk := killedStalk hS
  have heq := killedMap M hk
  obtain ⟨e, ⟨n⟩⟩ := H k R
  have he : (CategoryTheory.Quotient.functor (stableRel R) ⋙ e.functor).map (𝟙 M) =
      (CategoryTheory.Quotient.functor (stableRel R) ⋙ e.functor).map (0 : M ⟶ M) := by
    apply (cancel_mono (n.hom.app M)).mp
    rw [n.hom.naturality, n.hom.naturality, heq]
  have hz : x • (g 1) = 0 := by
    rw [← map_smul, smul_eq_mul, mul_one]
    exact (Submodule.Quotient.mk_eq_zero _).2 (Ideal.mem_span_singleton_self _)
  have hn : g 1 ≠ 0 := by
    intro h
    have hm := (Submodule.Quotient.mk_eq_zero _).1 h
    exact Polynomial.not_isUnit_X (Ideal.span_singleton_eq_top.mp ((Ideal.eq_top_iff_one I).mpr hm))
  exact distinguish x hx M (g 1) hz hn (e.functor.map_injective he)
