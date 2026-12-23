import OMAStatements.S_mo_299885

open CategoryTheory Limits AlgebraicGeometry OMA.S_mo_299885

noncomputable section
namespace OMAH

noncomputable local instance lineGrading' (R : Type*) [CommRing R] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) R) :=
  MvPolynomial.gradedAlgebra

abbrev P := MvPolynomial (Fin 2) R
abbrev 𝒜 := projectiveLineGrading R

lemma y_deg : (MvPolynomial.X 1 : P) ∈ 𝒜 1 := MvPolynomial.isHomogeneous_X R 1

abbrev AwY := HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 1 : P)

noncomputable def evP {T : Type} [CommRing T] (φ : R →+* T) (s : T) : P →+* T :=
  MvPolynomial.eval₂Hom φ ![s, 1]

noncomputable def ev {T : Type} [CommRing T] (φ : R →+* T) (s : T) : AwY →+* T :=
  (IsLocalization.Away.lift (S := Localization.Away (MvPolynomial.X 1 : P)) (MvPolynomial.X 1 : P)
    (g := evP φ s) (by simp [evP])).comp (algebraMap AwY (Localization.Away (MvPolynomial.X 1 : P)))

lemma ev_apply_val {T : Type} [CommRing T] (φ : R →+* T) (s : T) (a : AwY) :
    ev φ s a = IsLocalization.Away.lift (S := Localization.Away (MvPolynomial.X 1 : P)) (MvPolynomial.X 1 : P)
    (g := evP φ s) (by simp [evP]) a.val := rfl

abbrev Loc := Localization.Away (MvPolynomial.X 1 : P)

lemma liftL_natural {T T' : Type} [CommRing T] [CommRing T'] (φ : R →+* T) (s : T) (g : T →+* T') :
    g.comp (IsLocalization.Away.lift (S := Loc) (MvPolynomial.X 1 : P) (g := evP φ s) (by simp [evP])) =
    IsLocalization.Away.lift (S := Loc) (MvPolynomial.X 1 : P) (g := evP (g.comp φ) (g s)) (by simp [evP]) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (MvPolynomial.X 1 : P))
  rw [RingHom.comp_assoc, IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp]
  apply MvPolynomial.ringHom_ext
  · intro r; simp [evP]
  · intro i; fin_cases i <;> simp [evP]

lemma ev_natural {T T' : Type} [CommRing T] [CommRing T'] (φ : R →+* T) (s : T) (g : T →+* T') :
    g.comp (ev φ s) = ev (g.comp φ) (g s) := by
  unfold ev; rw [← RingHom.comp_assoc, liftL_natural]

lemma x_deg : (MvPolynomial.X 0 : P) ∈ 𝒜 (1 • 1) := by
  simpa using MvPolynomial.isHomogeneous_X R 0

def u : AwY := HomogeneousLocalization.Away.mk 𝒜 y_deg 1 (MvPolynomial.X 0) x_deg

lemma ev_u {T : Type} [CommRing T] (φ : R →+* T) (s : T) : ev φ s u = s := by
  rw [ev_apply_val, u, HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk',
    IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
  simp [evP]

lemma fromZero_val (c : 𝒜 0) :
    (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (MvPolynomial.X 1 : P)) c).val =
      algebraMap P Loc c := by
  rw [← Localization.mk_one_eq_algebraMap]; rfl

lemma ev_fromZero {T : Type} [CommRing T] (φ : R →+* T) (s : T) :
    (ev φ s).comp ((HomogeneousLocalization.fromZeroRingHom 𝒜 _).comp (lineConstants R).toRingHom) = φ := by
  ext r
  rw [RingHom.comp_apply, RingHom.comp_apply, ev_apply_val, fromZero_val, IsLocalization.Away.lift_eq]
  show MvPolynomial.eval₂ φ ![s, 1] (MvPolynomial.C r) = φ r
  simp


abbrev S2 := R × R

def ιY : Spec (.of AwY) ⟶ Proj 𝒜 := Proj.awayι 𝒜 (MvPolynomial.X 1 : P) y_deg one_pos

lemma struct_eq {T : Type} [CommRing T] (φ : R →+* T) (s : T) :
    Spec.map (CommRingCat.ofHom (ev φ s)) ≫ ιY ≫ projectiveLineOver R =
      Spec.map (CommRingCat.ofHom φ) := by
  unfold projectiveLineOver ιY
  rw [← Category.assoc (Proj.awayι _ _ _ _), Proj.awayι_toSpecZero, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext1
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
  exact ev_fromZero φ s

lemma ev_surj : Function.Surjective (ev (algebraMap R S2) ((0 : R), (1 : R))) := by
  rintro ⟨a, b⟩
  refine ⟨HomogeneousLocalization.fromZeroRingHom 𝒜 _ (lineConstants R a) +
    HomogeneousLocalization.fromZeroRingHom 𝒜 _ (lineConstants R (b - a)) * u, ?_⟩
  have h := fun r => congrArg (fun f => f r) (ev_fromZero (algebraMap R S2) ((0 : R), (1 : R)))
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [map_add, map_mul, h, h, ev_u]
  ext <;> simp

def iX : Spec (.of S2) ⟶ Proj 𝒜 :=
  Spec.map (CommRingCat.ofHom (ev (algebraMap R S2) ((0 : R), (1 : R)))) ≫ ιY

instance : IsClosedImmersion iX := by
  haveI : IsClosedImmersion (Spec.map (CommRingCat.ofHom (ev (algebraMap R S2) ((0 : R), (1 : R))))) :=
    IsClosedImmersion.spec_of_surjective _ ev_surj
  haveI : IsPreimmersion iX := by unfold iX ιY; infer_instance
  haveI : IsFinite (iX ≫ projectiveLineOver R) := by
    rw [iX, Category.assoc, struct_eq, IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  haveI : UniversallyClosed iX := UniversallyClosed.of_comp_of_isSeparated iX (projectiveLineOver R)
  exact IsClosedImmersion.of_isPreimmersion _ iX.isClosedMap.isClosed_range


instance basePrime (p : Base) : (PrimeSpectrum.asIdeal (R := CommRingCat.of R) p).IsPrime :=
  PrimeSpectrum.isPrime (R := CommRingCat.of R) p

def ρ (p : Base) : R →+* Base.residueField p :=
  (Scheme.Spec.residueFieldIso (.of R) p).inv.hom.comp
    (algebraMap (CommRingCat.of R) (PrimeSpectrum.asIdeal (R := CommRingCat.of R) p).ResidueField)

lemma ρ_spec (p : Base) : Spec.map (CommRingCat.ofHom (ρ p)) = Base.fromSpecResidueField p := by
  rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField, ← Spec.map_comp]
  rfl

lemma ρ_generic_inj : Function.Injective (ρ generic) := by
  have h1 : Function.Injective (algebraMap (CommRingCat.of R)
      (PrimeSpectrum.asIdeal (R := CommRingCat.of R) generic).ResidueField) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    rw [Ideal.algebraMap_residueField_eq_zero] at ha
    exact ha
  have h2 : Function.Injective (Scheme.Spec.residueFieldIso (.of R) generic).inv.hom :=
    ((Scheme.Spec.residueFieldIso (.of R) generic).commRingCatIsoToRingEquiv.symm).injective
  exact h2.comp h1

lemma ρ_special_X : ρ special PowerSeries.X = 0 := by
  have : algebraMap (CommRingCat.of R) (PrimeSpectrum.asIdeal (R := CommRingCat.of R) special).ResidueField PowerSeries.X = 0 := by
    rw [Ideal.algebraMap_residueField_eq_zero]
    show PowerSeries.X ∈ IsLocalRing.maximalIdeal R
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]
    simp
  simp [ρ, this]

lemma tensor_key {P' : Scheme} (p1 : P' ⟶ Spec (.of S2)) (p2 : P' ⟶ Spec (Base.residueField special))
    (h : p1 ≫ Spec.map (CommRingCat.ofHom (algebraMap R S2)) = p2 ≫ Spec.map (CommRingCat.ofHom (ρ special))) :
    p1 ≫ Spec.map (CommRingCat.ofHom (ev (algebraMap R S2) ((0 : R), PowerSeries.X))) =
      p2 ≫ Spec.map (CommRingCat.ofHom (ev (ρ special) 0)) := by
  letI : Algebra R (Base.residueField special) := (ρ special).toAlgebra
  let l : P' ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap R S2)))
      (Spec.map (CommRingCat.ofHom (algebraMap R (Base.residueField special)))) := pullback.lift p1 p2 h
  have hp1 : p1 = l ≫ pullback.fst _ _ := (pullback.lift_fst _ _ _).symm
  have hp2 : p2 = l ≫ pullback.snd _ _ := (pullback.lift_snd _ _ _).symm
  rw [hp1, hp2, ← pullbackSpecIso_hom_fst, ← pullbackSpecIso_hom_snd]
  simp only [Category.assoc]
  congr 2
  refine (Spec.map_comp _ _).symm.trans ((congrArg Spec.map ?_).trans (Spec.map_comp _ _))
  ext1
  change (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := S2)
      (B := Base.residueField special)).comp (ev (algebraMap R S2) ((0 : R), PowerSeries.X)) =
    (Algebra.TensorProduct.includeRight (R := R) (A := S2) (B := Base.residueField special) :
      Base.residueField special →+* _).comp (ev (ρ special) 0)
  rw [ev_natural, ev_natural]
  have hA : (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := S2) (B := Base.residueField special)).comp
      (algebraMap R S2) = (Algebra.TensorProduct.includeRight (R := R) (A := S2)
        (B := Base.residueField special) : Base.residueField special →+* _).comp (ρ special) := by
    ext r
    exact ((Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := S2)
      (B := Base.residueField special)).commutes r).trans
      ((Algebra.TensorProduct.includeRight (R := R) (A := S2)
        (B := Base.residueField special)).commutes r).symm
  have h0 : ((0 : R), (PowerSeries.X : R)) = algebraMap R S2 PowerSeries.X * ((0 : R), (1 : R)) := by
    ext <;> simp
  have hX : Algebra.TensorProduct.includeLeftRingHom (R := R) (A := S2) (B := Base.residueField special)
      ((0 : R), (PowerSeries.X : R)) = 0 := by
    rw [h0, map_mul, ← RingHom.comp_apply, hA, RingHom.comp_apply, ρ_special_X, map_zero, zero_mul]
  rw [hX, map_zero]
  congr 1

def fX : Spec (.of S2) ⟶ Proj 𝒜 :=
  Spec.map (CommRingCat.ofHom (ev (algebraMap R S2) ((0 : R), PowerSeries.X))) ≫ ιY

lemma gX : iX ≫ projectiveLineOver R = Spec.map (CommRingCat.ofHom (algebraMap R S2)) := by
  rw [iX, Category.assoc, struct_eq]

lemma wX : fX ≫ (𝟙 _ ≫ projectiveLineOver R) = iX ≫ projectiveLineOver R := by
  rw [Category.id_comp, fX, Category.assoc, struct_eq, gX]

lemma secX_cond (p : Base) (ψ : S2 →+* Base.residueField p) (hψ : ψ.comp (algebraMap R S2) = ρ p) :
    Spec.map (CommRingCat.ofHom ψ) ≫ (iX ≫ projectiveLineOver R) =
      𝟙 _ ≫ Base.fromSpecResidueField p := by
  rw [gX, ← ρ_spec, ← Spec.map_comp, Category.id_comp, ← hψ]
  rfl

def secX (p : Base) (ψ : S2 →+* Base.residueField p) (hψ : ψ.comp (algebraMap R S2) = ρ p) :
    Spec (Base.residueField p) ⟶ (iX ≫ projectiveLineOver R).fiber p :=
  pullback.lift _ _ (secX_cond p ψ hψ)

lemma secX_snd (p : Base) (ψ : S2 →+* Base.residueField p) (hψ : ψ.comp (algebraMap R S2) = ρ p) :
    secX p ψ hψ ≫ (iX ≫ projectiveLineOver R).fiberToSpecResidueField p = 𝟙 _ :=
  pullback.lift_snd _ _ _

lemma secX_fst (p : Base) (ψ : S2 →+* Base.residueField p) (hψ : ψ.comp (algebraMap R S2) = ρ p) :
    secX p ψ hψ ≫ (iX ≫ projectiveLineOver R).fiberι p = Spec.map (CommRingCat.ofHom ψ) :=
  pullback.lift_fst _ _ _

instance : IsOpenImmersion ιY := by unfold ιY; infer_instance

lemma fiberMap_fst (p : Base) :
    fiberMap wX p ≫ (𝟙 _ ≫ projectiveLineOver R).fiberι p =
      (iX ≫ projectiveLineOver R).fiberι p ≫ fX :=
  pullback.lift_fst _ _ _

lemma fiberMap_snd (p : Base) :
    fiberMap wX p ≫ (𝟙 _ ≫ projectiveLineOver R).fiberToSpecResidueField p =
      (iX ≫ projectiveLineOver R).fiberToSpecResidueField p :=
  pullback.lift_snd _ _ _

lemma gen_ne (ψ1 ψ2 : S2 →+* Base.residueField generic) (h1 : ψ1.comp (algebraMap R S2) = ρ generic)
    (h2 : ψ2.comp (algebraMap R S2) = ρ generic)
    (hne : ψ1 ((0 : R), PowerSeries.X) ≠ ψ2 ((0 : R), PowerSeries.X)) :
    secX generic ψ1 h1 ≫ fiberMap wX generic ≠ secX generic ψ2 h2 ≫ fiberMap wX generic := by
  intro h
  have h' := congrArg (· ≫ (𝟙 _ ≫ projectiveLineOver R).fiberι generic) h
  simp only [Category.assoc, fiberMap_fst] at h'
  rw [← Category.assoc, ← Category.assoc, secX_fst, secX_fst, fX, ← Category.assoc, ← Category.assoc,
    cancel_mono, ← Spec.map_comp, ← Spec.map_comp] at h'
  have h3 := congrArg (fun φ => φ.hom u) (Spec.map_injective h')
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, ev_u] at h3
  exact hne h3

lemma secY_cond :
    (Spec.map (CommRingCat.ofHom (ev (ρ special) 0)) ≫ ιY) ≫ (𝟙 _ ≫ projectiveLineOver R) =
      𝟙 _ ≫ Base.fromSpecResidueField special := by
  rw [Category.id_comp, Category.id_comp, Category.assoc, struct_eq, ρ_spec]

def secY : Spec (Base.residueField special) ⟶ (𝟙 _ ≫ projectiveLineOver R).fiber special :=
  pullback.lift _ _ secY_cond

lemma special_eq : fiberMap wX special =
    (iX ≫ projectiveLineOver R).fiberToSpecResidueField special ≫ secY := by
  apply pullback.hom_ext
  · refine (fiberMap_fst special).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg _ (pullback.lift_fst _ _ _).symm)
    rw [fX, ← Category.assoc, ← Category.assoc]
    congr 1
    apply tensor_key
    have := (iX ≫ projectiveLineOver R).fiber_fac special
    rw [← ρ_spec] at this
    exact (congrArg _ gX.symm).trans this
  · refine (fiberMap_snd special).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg _ (pullback.lift_snd _ _ _).symm)
    rw [Category.comp_id]

end OMAH
end

theorem OMA.solution : type_of% @OMA.S_mo_299885.main := by
  refine ⟨inferInstance, _, _, OMAH.iX, 𝟙 _, OMAH.fX, inferInstance, inferInstance, OMAH.wX, ?_, ?_⟩
  · refine ⟨OMAH.secX generic ((OMAH.ρ generic).comp (RingHom.fst R R)) ?_,
      OMAH.secX generic ((OMAH.ρ generic).comp (RingHom.snd R R)) ?_,
      OMAH.secX_snd _ _ _, OMAH.secX_snd _ _ _, OMAH.gen_ne _ _ _ _ ?_⟩
    · ext r; simp
    · ext r; simp
    · simp only [RingHom.comp_apply, RingHom.coe_fst, RingHom.coe_snd, map_zero]
      intro h
      exact PowerSeries.X_ne_zero (OMAH.ρ_generic_inj ((map_zero _).trans h)).symm
  · exact ⟨OMAH.secY, pullback.lift_snd _ _ _, OMAH.special_eq⟩
