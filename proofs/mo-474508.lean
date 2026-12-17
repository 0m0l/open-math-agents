import OMAStatements.S_mo_474508

namespace OMA.S_mo_474508

open CategoryTheory Category Limits Pretriangulated

universe v

variable {R : Type v} [CommRing R]

private abbrev Cochains (R : Type v) [CommRing R] := CochainComplex (ModuleCat.{v} R) ℤ

private abbrev homotopyQuotient (R : Type v) [CommRing R] :=
  HomotopyCategory.quotient (ModuleCat.{v} R) (ComplexShape.up ℤ)

private lemma freeCover (M : ModuleCat.{v} R) (hM : Module.Finite R M) :
    ∃ (n : ℕ) (p : (Fin n → R) →ₗ[R] M), Function.Surjective p ∧ (IsZero M → n = 0) := by
  have := hM
  by_cases h : IsZero M
  · have := ModuleCat.isZero_iff_subsingleton.mp h
    exact ⟨0, 0, fun x => ⟨0, Subsingleton.elim _ _⟩, fun _ => rfl⟩
  · obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R M
    exact ⟨n, p, hp, fun hz => (h hz).elim⟩

private noncomputable def diskD (F : ℤ → ModuleCat.{v} R) (i : ℤ) :
    (F i ⊞ F (i - 1)) ⟶ (F (i + 1) ⊞ F ((i + 1) - 1)) :=
  biprod.fst ≫ eqToHom (congrArg F (by omega)) ≫ biprod.inr

private noncomputable def diskCover (F : ℤ → ModuleCat.{v} R) : Cochains R :=
  CochainComplex.of (fun i => F i ⊞ F (i - 1)) (diskD F) (fun i => by simp [diskD])

private noncomputable def diskCoverMap (K : Cochains R) (F : ℤ → ModuleCat.{v} R)
    (p : ∀ i, F i ⟶ K.X i) : diskCover F ⟶ K :=
  CochainComplex.ofHom (fun i => biprod.desc (p i) (p (i - 1) ≫ K.d (i - 1) i)) (by
    intro i
    change biprod.desc (p i) (p (i - 1) ≫ K.d (i - 1) i) ≫ K.d i (i + 1) =
      CochainComplex.of.d _ (diskD F) i (i + 1) ≫
        biprod.desc (p (i + 1)) (p ((i + 1) - 1) ≫ K.d ((i + 1) - 1) (i + 1))
    rw [CochainComplex.of_d]
    apply biprod.hom_ext'
    · simp only [biprod.inl_desc_assoc, diskD, biprod.inl_fst_assoc, biprod.inr_desc, assoc]
      have transport {j : ℤ} (h : i = j) :
          p i ≫ K.d i (i + 1) = eqToHom (congrArg F h) ≫ p j ≫ K.d j (i + 1) := by
        subst j
        simp
      exact transport (by omega)
    · simp [diskD])

private lemma diskCoverMap_epi (K : Cochains R) (F : ℤ → ModuleCat.{v} R)
    (p : ∀ i, F i ⟶ K.X i) (hp : ∀ i, Epi (p i)) (i : ℤ) :
    Epi ((diskCoverMap K F p).f i) := by
  have h : biprod.inl ≫ (diskCoverMap K F p).f i = p i := by
    change biprod.inl ≫ biprod.desc _ _ = _
    simp
  exact epi_of_epi_fac h

private lemma finite_biprod (X Y : ModuleCat.{v} R) (hX : Module.Finite R X)
    (hY : Module.Finite R Y) : Module.Finite R (X ⊞ Y : ModuleCat.{v} R) := by
  have := hX
  have := hY
  exact Module.Finite.equiv (ModuleCat.biprodIsoProd X Y).toLinearEquiv.symm

private lemma bounded_cone {K L : Cochains R} (f : K ⟶ L)
    (hK : bounded R ((homotopyQuotient R).obj K))
    (hL : bounded R ((homotopyQuotient R).obj L)) :
    bounded R ((homotopyQuotient R).obj (CochainComplex.mappingCone f)) := by
  rcases hK with ⟨hK, a, b, hab⟩
  rcases hL with ⟨hL, c, d, hcd⟩
  refine ⟨fun i => ?_, min (a - 1) c, max (b - 1) d, fun i hi => ?_⟩
  · change Module.Finite R ((CochainComplex.mappingCone f).X i)
    let e := HomologicalComplex.homotopyCofiber.XIsoBiprod f i (i + 1) rfl
    exact (Module.Finite.equiv_iff e.toLinearEquiv).2
      (finite_biprod (K.X (i + 1)) (L.X i) (hK (i + 1)) (hL i))
  · change IsZero ((CochainComplex.mappingCone f).X i)
    exact (CochainComplex.mappingCone.isZero_X_iff f i).2
      ⟨hab _ (by omega), hcd _ (by omega)⟩

private noncomputable def kernelComponent {K L : Cochains R} (f : K ⟶ L) (i : ℤ) :
    (kernel f).X i ≅ ModuleCat.of R ((f.f i).hom.ker) :=
  PreservesKernel.iso (HomologicalComplex.eval (ModuleCat.{v} R) (ComplexShape.up ℤ) i) f ≪≫
    ModuleCat.kernelIsoKer (f.f i)

private lemma bounded_kernel {K L : Cochains R} (f : K ⟶ L)
    [IsNoetherianRing R] (h : bounded R ((homotopyQuotient R).obj K)) :
    bounded R ((homotopyQuotient R).obj (kernel f)) := by
  rcases h with ⟨hK, a, b, hab⟩
  refine ⟨fun i => ?_, a, b, fun i hi => ?_⟩
  · change Module.Finite R ((kernel f).X i)
    have : Module.Finite R (K.X i) := hK i
    exact (Module.Finite.equiv_iff (kernelComponent f i).toLinearEquiv).2
      (inferInstanceAs (Module.Finite R ((f.f i).hom.ker : Type v)))
  · change IsZero ((kernel f).X i)
    have hsub := ModuleCat.isZero_iff_subsingleton.mp (hab i hi)
    have hker : Subsingleton ((f.f i).hom.ker : Type v) :=
      ⟨fun x y => Subtype.ext (hsub.elim x.val y.val)⟩
    exact (ModuleCat.isZero_iff_subsingleton.mpr hker).of_iso (kernelComponent f i)

private lemma kernel_projective {K L : Cochains R} (f : K ⟶ L)
    [IsDomain R] [IsPrincipalIdealRing R]
    (hfinite : ∀ i, Module.Finite R (K.X i))
    (hfree : ∀ i, Module.Free R (K.X i)) :
    termwiseProjective R ((homotopyQuotient R).obj (kernel f)) := by
  intro i
  change Module.Projective R ((kernel f).X i)
  have := hfinite i
  have := hfree i
  have : Module.IsTorsionFree R ((f.f i).hom.ker : Type v) :=
    Subtype.val_injective.moduleIsTorsionFree _ (fun _ _ => rfl)
  have : Module.Free R ((kernel f).X i) :=
    Module.Free.of_equiv (kernelComponent f i).toLinearEquiv.symm
  infer_instance

private lemma cone_acyclic {K L : Cochains R} (f : K ⟶ L) [QuasiIso f] :
    acyclic R ((homotopyQuotient R).obj (CochainComplex.mappingCone f)) := by
  have h : HomotopyCategory.quasiIso (ModuleCat R) (ComplexShape.up ℤ) ((homotopyQuotient R).map f) :=
    (HomotopyCategory.quotient_map_mem_quasiIso_iff f).2
      ((HomologicalComplex.mem_quasiIso_iff f).2 inferInstance)
  rw [HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic] at h
  exact ((acyclic R).trW_iff_of_distinguished _
    (HomotopyCategory.mappingCone_triangleh_distinguished f)).mp h

/-- A bounded complex of finitely generated modules over a PID has a short exact
resolution by bounded complexes of finite free modules. -/
private lemma bounded_killed [IsDomain R] [IsPrincipalIdealRing R]
    (K : Cochains R) (hK : bounded R ((homotopyQuotient R).obj K)) :
    killed R ((homotopyQuotient R).obj K) := by
  intro P hP hIso hGen
  classical
  choose n p hp hz using fun i => freeCover (K.X i) (hK.1 i)
  let F : ℤ → ModuleCat.{v} R := fun i => ModuleCat.of R (Fin (n i) → R)
  let f : diskCover F ⟶ K := diskCoverMap K F (fun i => ModuleCat.ofHom (p i))
  have hfree (i : ℤ) : Module.Free R ((diskCover F).X i) :=
    Module.Free.of_equiv (ModuleCat.biprodIsoProd (F i) (F (i - 1))).toLinearEquiv.symm
  have hfinite (i : ℤ) : Module.Finite R ((diskCover F).X i) :=
    finite_biprod (F i) (F (i - 1)) inferInstance inferInstance
  obtain ⟨a, b, hab⟩ := hK.2
  have Fzero (i : ℤ) (h : i < a ∨ b < i) : IsZero (F i) := by
    apply ModuleCat.isZero_iff_subsingleton.mpr
    change Subsingleton (Fin (n i) → R)
    rw [hz i (hab _ h)]
    infer_instance
  have hBound : bounded R ((homotopyQuotient R).obj (diskCover F)) := by
    refine ⟨hfinite, a, b + 1, fun i hi => ?_⟩
    exact (biprod_isZero_iff (F i) (F (i - 1))).2
      ⟨Fzero i (by omega), Fzero (i - 1) (by omega)⟩
  have : Epi f := HomologicalComplex.epi_of_epi_f _ (fun i =>
    diskCoverMap_epi K F _ (fun j => (ModuleCat.epi_iff_surjective _).2 (hp j)) i)
  let S := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have hS : S.ShortExact := ⟨ShortComplex.exact_kernel f⟩
  have hkerBound := bounded_kernel f hBound
  have h₁ : P ((homotopyQuotient R).obj (kernel f)) := hGen _ ⟨hkerBound, Or.inr
    (kernel_projective f hfinite hfree)⟩
  have h₂ : P ((homotopyQuotient R).obj (diskCover F)) := hGen _ ⟨hBound, Or.inr (fun i => by
    change Module.Projective R ((diskCover F).X i)
    have := hfree i
    exact Module.Projective.of_free)⟩
  have h₃ : P ((homotopyQuotient R).obj (CochainComplex.mappingCone S.f)) :=
    P.ext_of_isTriangulatedClosed₃ _ (HomotopyCategory.mappingCone_triangleh_distinguished S.f)
      h₁ h₂
  let g := CochainComplex.mappingCone.descShortComplex S
  have : QuasiIso g := CochainComplex.mappingCone.quasiIso_descShortComplex hS
  have h₄ : P ((homotopyQuotient R).obj (CochainComplex.mappingCone g)) := hGen _
    ⟨bounded_cone g (bounded_cone S.f hkerBound hBound) hK, Or.inl (cone_acyclic g)⟩
  exact P.ext_of_isTriangulatedClosed₂ _
    (HomotopyCategory.mappingCone_triangleh_distinguished g) h₃ h₄

private lemma inverted_pid [IsDomain R] [IsPrincipalIdealRing R]
    {X Y : BoundedHomotopy R} (f : X ⟶ Y) : inverted R f := by
  change (killed R).trW f.hom
  obtain ⟨φ, hφ⟩ := (homotopyQuotient R).map_surjective f.hom
  rw [← hφ]
  exact ⟨_, _, _, HomotopyCategory.mappingCone_triangleh_distinguished φ,
    bounded_killed _ (bounded_cone φ X.property Y.property)⟩

/-- Over a PID all arrows are inverted. Postcomposition by a zero arrow identifies
the numerators of any two left fractions with a common denominator. -/
private lemma hom_subsingleton_singularity [IsDomain R] [IsPrincipalIdealRing R]
    (X Y : Singularity R) : Subsingleton (X ⟶ Y) := by
  let W := inverted R
  let Q := W.Q
  have : W.HasLeftCalculusOfFractions :=
    { id_mem := fun _ => inverted_pid _
      comp_mem := fun _ _ _ _ => inverted_pid _
      exists_leftFraction := fun {X Y} φ =>
        ⟨MorphismProperty.LeftFraction.mk (Y' := Y) 0 0 (inverted_pid _), by simp⟩
      ext := fun {_ _ Y} _ _ _ _ _ => ⟨Y, 0, inverted_pid _, by simp⟩ }
  obtain ⟨X, ⟨eX⟩⟩ := (Localization.essSurj Q W).mem_essImage X
  obtain ⟨Y, ⟨eY⟩⟩ := (Localization.essSurj Q W).mem_essImage Y
  refine ⟨fun f g => ?_⟩
  have eq : eX.hom ≫ f ≫ eY.inv = eX.hom ≫ g ≫ eY.inv := by
    obtain ⟨φ, hf, hg⟩ := Localization.exists_leftFraction₂ Q W
      (eX.hom ≫ f ≫ eY.inv) (eX.hom ≫ g ≫ eY.inv)
    rw [hf, hg]
    have hm : Q.map φ.f = Q.map φ.f' := by
      have : IsIso (Q.map (0 : φ.Y' ⟶ φ.Y')) :=
        Localization.inverts Q W _ (inverted_pid _)
      apply (cancel_mono (Q.map (0 : φ.Y' ⟶ φ.Y'))).1
      rw [← Q.map_comp, ← Q.map_comp, comp_zero, comp_zero]
    change Q.map φ.f ≫ _ = Q.map φ.f' ≫ _
    rw [hm]
  exact (cancel_epi eX.hom).1 ((cancel_mono eY.inv).1 (by simpa only [assoc] using eq))

private lemma projective_torsionFree [IsDomain R] (P : FGModuleCat R)
    (hP : Module.Projective R P) : Module.IsTorsionFree R P := by
  obtain ⟨s, hs⟩ := hP.out
  exact (Function.LeftInverse.injective hs).moduleIsTorsionFree s (fun _ _ => map_smul _ _ _)

/-- Elements killed by a fixed scalar detect the residue module in the stable category. -/
private def annihilated (r : R) : FGModuleCat.{v} R ⥤ Type v where
  obj M := {x : M // r • x = 0}
  map f := TypeCat.ofHom fun x =>
    ⟨f.hom.hom x.val, by rw [← map_smul, x.property, map_zero]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma annihilated_respects [IsDomain R] {r : R} (hr : r ≠ 0)
    (X Y : FGModuleCat R) (f g : X ⟶ Y) (h : stableRel R f g) :
    (annihilated r).map f = (annihilated r).map g := by
  obtain ⟨P, hP, a, b, hfg⟩ := h
  have := projective_torsionFree P hP
  apply ConcreteCategory.hom_ext
  intro x
  change {x : X // r • x = 0} at x
  apply Subtype.ext
  change f.hom.hom x.val = g.hom.hom x.val
  have ha : a.hom.hom x.val = 0 := by
    have hreg : IsRegular r := isRegular_iff_ne_zero.mpr hr
    apply (hreg.isSMulRegular : IsSMulRegular P r)
    change r • a.hom.hom x.val = r • (0 : P)
    rw [← map_smul, x.property, map_zero, smul_zero]
  have hz := congrArg (fun t : X ⟶ Y => t.hom.hom x.val) hfg
  change f.hom.hom x.val - g.hom.hom x.val = b.hom.hom (a.hom.hom x.val) at hz
  exact sub_eq_zero.mp (by simpa only [ha, map_zero] using hz)

private lemma not_equivalent [IsDomain R] [IsPrincipalIdealRing R] {r : R}
    (hr : r ≠ 0) (hunit : ¬ IsUnit r) :
    ¬ Nonempty (Singularity R ≌ Stable R) := by
  rintro ⟨e⟩
  let I : Ideal R := Ideal.span {r}
  have : Nontrivial (R ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (fun h => hunit (Ideal.span_singleton_eq_top.mp h))
  let M := FGModuleCat.of R (R ⧸ I)
  let F := CategoryTheory.Quotient.functor (stableRel R)
  let G := CategoryTheory.Quotient.lift (stableRel R) (annihilated r) (annihilated_respects hr)
  have hX : r • (1 : R ⧸ I) = 0 := by
    rw [Algebra.smul_def, mul_one]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton r))
  have h := (hom_subsingleton_singularity (e.inverse.obj (F.obj M)) _).elim
    (e.inverse.map (F.map (𝟙 M))) (e.inverse.map (F.map (0 : M ⟶ M)))
  have he := e.inverse.map_injective h
  let x : {x : R ⧸ I // r • x = 0} := ⟨1, hX⟩
  have he' := congrArg (fun t : F.obj M ⟶ F.obj M =>
    (G.map t) (show G.obj (F.obj M) from x)) he
  have hval : (1 : R ⧸ I) = 0 := congrArg Subtype.val he'
  exact one_ne_zero hval

end OMA.S_mo_474508

open OMA.S_mo_474508 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474508.main) := by
  intro h
  let k := ULift (ZMod 2)
  obtain ⟨e, _⟩ := h k (Polynomial k)
  exact not_equivalent (Polynomial.X_ne_zero (R := k)) Polynomial.not_isUnit_X ⟨e.symm⟩
