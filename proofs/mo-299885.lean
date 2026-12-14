import OMAStatements.S_mo_299885

open OMA.S_mo_299885

namespace OMA.P_mo_299885

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

abbrev 𝒜 := projectiveLineGrading R

local instance : GradedAlgebra 𝒜 := MvPolynomial.gradedAlgebra

abbrev X0 : MvPolynomial (Fin 2) R := MvPolynomial.X 0

abbrev X1 : MvPolynomial (Fin 2) R := MvPolynomial.X 1

lemma hX0 : X0 ∈ 𝒜 1 := MvPolynomial.isHomogeneous_X R 0

lemma hX1 : X1 ∈ 𝒜 1 := MvPolynomial.isHomogeneous_X R 1

abbrev A0 := HomogeneousLocalization.Away 𝒜 X0

def u : Spec (.of A0) ⟶ Proj 𝒜 :=
  Proj.awayι 𝒜 X0 hX0 Nat.zero_lt_one

def ev (r : R) : MvPolynomial (Fin 2) R →+* R :=
  MvPolynomial.eval ![1, r]

lemma ev_X0 (r : R) : ev r X0 = 1 := by
  simp [ev, X0]

lemma ev_X1 (r : R) : ev r X1 = r := by
  simp [ev, X1]

lemma ev_C (r a : R) : ev r (MvPolynomial.C a) = a := by
  simp [ev]

def locEval (r : R) : Localization.Away X0 →+* R :=
  IsLocalization.Away.lift (x := X0) (g := ev r) (by rw [ev_X0]; exact isUnit_one)

lemma locEval_algebraMap (r : R) (p : MvPolynomial (Fin 2) R) :
    locEval r (algebraMap (MvPolynomial (Fin 2) R) (Localization.Away X0) p) = ev r p :=
  IsLocalization.Away.lift_eq (x := X0) (g := ev r) (by rw [ev_X0]; exact isUnit_one) p

def phi (r : R) : A0 →+* R :=
  (locEval r).comp (algebraMap A0 (Localization.Away X0))

lemma phi_fromZero (r a : R) :
    phi r (HomogeneousLocalization.fromZeroRingHom 𝒜 (.powers X0) (lineConstants R a)) = a := by
  change locEval r (Localization.mk (MvPolynomial.C a) 1) = a
  rw [Localization.mk_one_eq_algebraMap, locEval_algebraMap, ev_C]

def T : A0 :=
  HomogeneousLocalization.mk ⟨1, ⟨X1, hX1⟩, ⟨X0, hX0⟩, ⟨1, pow_one X0⟩⟩

lemma phi_T (r : R) : phi r T = r := by
  have hmul : (algebraMap A0 (Localization.Away X0) T) *
      algebraMap (MvPolynomial (Fin 2) R) (Localization.Away X0) X0 =
      algebraMap (MvPolynomial (Fin 2) R) (Localization.Away X0) X1 := by
    change Localization.mk X1 (⟨X0, Submonoid.mem_powers X0⟩ : Submonoid.powers X0) *
      Localization.mk X0 1 = Localization.mk X1 1
    rw [Localization.mk_mul, mul_one, Localization.mk_eq_mk_iff]
    refine Localization.r_iff_exists.mpr ⟨1, ?_⟩
    simp [mul_comm]
  have h1 := congrArg (locEval r) hmul
  rw [map_mul, locEval_algebraMap, locEval_algebraMap, ev_X0, ev_X1, mul_one] at h1
  exact h1

lemma constantCoeff_phi_X_eq (z : A0) :
    PowerSeries.constantCoeff (phi PowerSeries.X z) =
    PowerSeries.constantCoeff (phi 0 z) := by
  have hloc : PowerSeries.constantCoeff.comp (locEval PowerSeries.X) =
      PowerSeries.constantCoeff.comp (locEval 0) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers X0)
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [RingHom.comp_apply, locEval_algebraMap, ev_C]
    · intro i
      fin_cases i
      · simp [RingHom.comp_apply, locEval_algebraMap, ev]
      · simp [RingHom.comp_apply, locEval_algebraMap, ev]
  exact RingHom.congr_fun hloc (algebraMap A0 (Localization.Away X0) z)

def sigma (r : R) : Base ⟶ Proj 𝒜 :=
  Spec.map (CommRingCat.ofHom (phi r)) ≫ u

lemma sigma_comp_p (r : R) : sigma r ≫ projectiveLineOver R = 𝟙 Base := by
  rw [sigma, u, projectiveLineOver, Category.assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  have hhom : CommRingCat.ofHom (lineConstants R).toRingHom ≫
      CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom 𝒜 (.powers X0)) ≫
      CommRingCat.ofHom (phi r) = 𝟙 (CommRingCat.of R) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact phi_fromZero r a
  rw [Category.assoc, hhom, Spec.map_id]

lemma isSeparated_p : IsSeparated (projectiveLineOver R) := by
  rw [projectiveLineOver]
  haveI : IsIso (CommRingCat.ofHom (lineConstants R).toRingHom) := by
    exact (lineConstants R).toCommRingCatIso.isIso_hom
  infer_instance

lemma isClosedImmersion_sigma (r : R) : IsClosedImmersion (sigma r) := by
  haveI : IsSeparated (projectiveLineOver R) := isSeparated_p
  haveI h1 : IsClosedImmersion
      (pullback.lift (𝟙 Base) (sigma r) (Category.id_comp (sigma r ≫ projectiveLineOver R))) :=
    inferInstance
  haveI h2 : IsIso (sigma r ≫ projectiveLineOver R) := by
    rw [sigma_comp_p]
    infer_instance
  have h3 : sigma r =
      pullback.lift (𝟙 Base) (sigma r) (Category.id_comp (sigma r ≫ projectiveLineOver R)) ≫
      pullback.snd (sigma r ≫ projectiveLineOver R) (projectiveLineOver R) :=
    (pullback.lift_snd _ _ _).symm
  rw [h3]
  infer_instance

def phi01 : A0 →+* R × R := (phi 0).prod (phi 1)

def phi0X : A0 →+* R × R := (phi 0).prod (phi PowerSeries.X)

def phi00 : A0 →+* R × R := (phi 0).prod (phi 0)

def diagR : R →+* R × R := (RingHom.id R).prod (RingHom.id R)

def iX : Spec (.of (R × R)) ⟶ Proj 𝒜 :=
  Spec.map (CommRingCat.ofHom phi01) ≫ u

def fMap : Spec (.of (R × R)) ⟶ Proj 𝒜 :=
  Spec.map (CommRingCat.ofHom phi0X) ≫ u

lemma phi_prod_comp_p (r1 r2 : R) :
    Spec.map (CommRingCat.ofHom ((phi r1).prod (phi r2))) ≫ u ≫ projectiveLineOver R =
    Spec.map (CommRingCat.ofHom diagR) := by
  rw [u, projectiveLineOver, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  apply Prod.ext
  · exact phi_fromZero r1 a
  · exact phi_fromZero r2 a

lemma iX_comp_p : iX ≫ projectiveLineOver R = Spec.map (CommRingCat.ofHom diagR) := by
  rw [iX, Category.assoc]
  exact phi_prod_comp_p 0 1

lemma fMap_comp_p : fMap ≫ projectiveLineOver R = Spec.map (CommRingCat.ofHom diagR) := by
  rw [fMap, Category.assoc]
  exact phi_prod_comp_p 0 PowerSeries.X

lemma phi01_surjective : Function.Surjective phi01 := by
  intro ⟨a, b⟩
  refine ⟨HomogeneousLocalization.fromZeroRingHom 𝒜 (.powers X0) (lineConstants R a) +
    HomogeneousLocalization.fromZeroRingHom 𝒜 (.powers X0) (lineConstants R (b - a)) * T, ?_⟩
  ext
  · simp [phi01, phi_fromZero, phi_T]
  · simp [phi01, phi_fromZero, phi_T]

lemma fst_comp_iX :
    Spec.map (CommRingCat.ofHom (RingHom.fst R R)) ≫ iX = sigma 0 := by
  rw [iX, sigma, ← Category.assoc, ← Spec.map_comp]
  congr 2

lemma snd_comp_iX :
    Spec.map (CommRingCat.ofHom (RingHom.snd R R)) ≫ iX = sigma 1 := by
  rw [iX, sigma, ← Category.assoc, ← Spec.map_comp]
  congr 2

lemma fst_comp_fMap :
    Spec.map (CommRingCat.ofHom (RingHom.fst R R)) ≫ fMap = sigma 0 := by
  rw [fMap, sigma, ← Category.assoc, ← Spec.map_comp]
  congr 2

lemma snd_comp_fMap :
    Spec.map (CommRingCat.ofHom (RingHom.snd R R)) ≫ fMap = sigma PowerSeries.X := by
  rw [fMap, sigma, ← Category.assoc, ← Spec.map_comp]
  congr 2

lemma primeSpectrum_prod_cover (q : PrimeSpectrum (R × R)) :
    (∃ p : PrimeSpectrum R, PrimeSpectrum.comap (RingHom.fst R R) p = q) ∨
    (∃ p : PrimeSpectrum R, PrimeSpectrum.comap (RingHom.snd R R) p = q) := by
  have hmul : ((1 : R), (0 : R)) * ((0 : R), (1 : R)) ∈ q.asIdeal := by
    have : ((1 : R), (0 : R)) * ((0 : R), (1 : R)) = (0 : R × R) := by ext <;> simp
    rw [this]
    exact q.asIdeal.zero_mem
  rcases q.isPrime.mem_or_mem hmul with h10 | h01
  · right
    let J : Ideal R :=
      { carrier := {y : R | (0, y) ∈ q.asIdeal}
        add_mem' := fun {a b} ha hb => by
          simpa using q.asIdeal.add_mem ha hb
        zero_mem' := q.asIdeal.zero_mem
        smul_mem' := fun c {y} hy => by
          have := q.asIdeal.mul_mem_left (0, c) hy
          simpa using this }
    have hmem : ∀ z : R × R, z ∈ q.asIdeal ↔ z.2 ∈ J := by
      intro ⟨x, y⟩
      constructor
      · intro hz
        have h1 : (x, 0) ∈ q.asIdeal := by
          have := q.asIdeal.mul_mem_left (x, 0) h10
          simpa using this
        have h2 := q.asIdeal.sub_mem hz h1
        simpa [J] using h2
      · intro hy
        have h1 : (x, 0) ∈ q.asIdeal := by
          have := q.asIdeal.mul_mem_left (x, 0) h10
          simpa using this
        have h2 := q.asIdeal.add_mem h1 hy
        simpa using h2
    have hprime : J.IsPrime := by
      refine ⟨?_, ?_⟩
      · intro htop
        have h01 : ((0 : R), (1 : R)) ∈ q.asIdeal := by
          have : (1 : R) ∈ J := htop ▸ Submodule.mem_top
          exact this
        have h11 : ((1 : R), (1 : R)) ∈ q.asIdeal := by
          simpa using q.asIdeal.add_mem h10 h01
        exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h11 isUnit_one)
      · intro a b hab
        have : ((0 : R), a) * ((0 : R), b) ∈ q.asIdeal := by
          simpa [J] using hab
        exact q.isPrime.mem_or_mem this
    refine ⟨⟨J, hprime⟩, ?_⟩
    ext z
    exact (hmem z).symm
  · left
    let J : Ideal R :=
      { carrier := {x : R | (x, 0) ∈ q.asIdeal}
        add_mem' := fun {a b} ha hb => by
          simpa using q.asIdeal.add_mem ha hb
        zero_mem' := q.asIdeal.zero_mem
        smul_mem' := fun c {x} hx => by
          have := q.asIdeal.mul_mem_left (c, 0) hx
          simpa using this }
    have hmem : ∀ z : R × R, z ∈ q.asIdeal ↔ z.1 ∈ J := by
      intro ⟨x, y⟩
      constructor
      · intro hz
        have h1 : (0, y) ∈ q.asIdeal := by
          have := q.asIdeal.mul_mem_left (0, y) h01
          simpa using this
        have h2 := q.asIdeal.sub_mem hz h1
        simpa [J] using h2
      · intro hx
        have h1 : (0, y) ∈ q.asIdeal := by
          have := q.asIdeal.mul_mem_left (0, y) h01
          simpa using this
        have h2 := q.asIdeal.add_mem hx h1
        simpa using h2
    have hprime : J.IsPrime := by
      refine ⟨?_, ?_⟩
      · intro htop
        have h10 : ((1 : R), (0 : R)) ∈ q.asIdeal := by
          have : (1 : R) ∈ J := htop ▸ Submodule.mem_top
          exact this
        have h11 : ((1 : R), (1 : R)) ∈ q.asIdeal := by
          simpa using q.asIdeal.add_mem h10 h01
        exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h11 isUnit_one)
      · intro a b hab
        have : (a, (0 : R)) * (b, (0 : R)) ∈ q.asIdeal := by
          simpa [J] using hab
        exact q.isPrime.mem_or_mem this
    refine ⟨⟨J, hprime⟩, ?_⟩
    ext z
    exact (hmem z).symm

lemma range_iX_eq : Set.range iX = Set.range (sigma 0) ∪ Set.range (sigma 1) := by
  ext y
  constructor
  · rintro ⟨q, rfl⟩
    rcases primeSpectrum_prod_cover q with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · left
      let p' : Base := p
      refine ⟨p', ?_⟩
      rw [← fst_comp_iX, Scheme.Hom.comp_apply]
      rfl
    · right
      let p' : Base := p
      refine ⟨p', ?_⟩
      rw [← snd_comp_iX, Scheme.Hom.comp_apply]
      rfl
  · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · rw [← fst_comp_iX, Scheme.Hom.comp_apply]
      exact ⟨_, rfl⟩
    · rw [← snd_comp_iX, Scheme.Hom.comp_apply]
      exact ⟨_, rfl⟩

lemma isClosedImmersion_iX : IsClosedImmersion iX := by
  haveI : IsClosedImmersion (Spec.map (CommRingCat.ofHom phi01)) :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom phi01) phi01_surjective
  haveI : IsOpenImmersion u := by
    unfold u
    infer_instance
  haveI : IsPreimmersion iX := IsPreimmersion.comp _ _
  apply IsClosedImmersion.of_isPreimmersion
  rw [range_iX_eq]
  haveI := isClosedImmersion_sigma 0
  haveI := isClosedImmersion_sigma 1
  exact (sigma 0).isClosedEmbedding.isClosed_range.union
    (sigma 1).isClosedEmbedding.isClosed_range

lemma diagR_comp_fst : (RingHom.fst R R).comp diagR = RingHom.id R := rfl

lemma diagR_comp_snd : (RingHom.snd R R).comp diagR = RingHom.id R := rfl

lemma fst_comp_g :
    Spec.map (CommRingCat.ofHom (RingHom.fst R R)) ≫ (iX ≫ projectiveLineOver R) = 𝟙 Base := by
  rw [iX_comp_p, ← Spec.map_comp]
  have h : CommRingCat.ofHom diagR ≫ CommRingCat.ofHom (RingHom.fst R R) = 𝟙 _ := rfl
  rw [h, Spec.map_id]

lemma snd_comp_g :
    Spec.map (CommRingCat.ofHom (RingHom.snd R R)) ≫ (iX ≫ projectiveLineOver R) = 𝟙 Base := by
  rw [iX_comp_p, ← Spec.map_comp]
  have h : CommRingCat.ofHom diagR ≫ CommRingCat.ofHom (RingHom.snd R R) = 𝟙 _ := rfl
  rw [h, Spec.map_id]

lemma X_mem_special : (PowerSeries.X : R) ∈ special.asIdeal := by
  change (PowerSeries.X : R) ∈ IsLocalRing.maximalIdeal R
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have h0 : IsUnit (PowerSeries.constantCoeff (PowerSeries.X : R)) :=
    hu.map PowerSeries.constantCoeff
  simp at h0

lemma fromSpecResidueField_special_appTop_X :
    ((Scheme.ΓSpecIso (.of R)).inv ≫ (Base.fromSpecResidueField special).appTop)
      (PowerSeries.X : R) = 0 := by
  haveI : special.asIdeal.IsPrime := special.isPrime
  rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField, Scheme.Hom.comp_appTop]
  rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  change ((Scheme.ΓSpecIso (.of special.asIdeal.ResidueField)).inv ≫
    (Spec.map (Scheme.Spec.residueFieldIso (.of R) special).inv).appTop)
    (algebraMap R special.asIdeal.ResidueField PowerSeries.X) = 0
  rw [Ideal.algebraMap_residueField_eq_zero.mpr X_mem_special, map_zero]

lemma fiber_special_phi0X_eq_phi00 :
    (iX ≫ projectiveLineOver R).fiberι special ≫ Spec.map (CommRingCat.ofHom phi0X) =
    (iX ≫ projectiveLineOver R).fiberι special ≫ Spec.map (CommRingCat.ofHom phi00) := by
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (.of A0)).inv]
  have hnat : ∀ (ψ : A0 →+* R × R),
      (Scheme.ΓSpecIso (.of A0)).inv ≫
        ((iX ≫ projectiveLineOver R).fiberι special ≫ Spec.map (CommRingCat.ofHom ψ)).appTop =
      CommRingCat.ofHom ψ ≫ (Scheme.ΓSpecIso (.of (R × R))).inv ≫
        ((iX ≫ projectiveLineOver R).fiberι special).appTop := by
    intro ψ
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  rw [hnat phi0X, hnat phi00]
  ext z
  set α := (Scheme.ΓSpecIso (.of (R × R))).inv ≫
    ((iX ≫ projectiveLineOver R).fiberι special).appTop
  change α (phi0X z) = α (phi00 z)
  have hcc : PowerSeries.constantCoeff (phi PowerSeries.X z - phi 0 z) = 0 := by
    rw [map_sub, constantCoeff_phi_X_eq, sub_self]
  obtain ⟨d, hd⟩ := PowerSeries.X_dvd_iff.mpr hcc
  have hdiff : phi0X z - phi00 z = diagR PowerSeries.X * (0, d) := by
    ext
    · simp [phi0X, phi00, diagR]
    · simp [phi0X, phi00, diagR, hd]
  have hdiagX : α (diagR PowerSeries.X) = 0 := by
    have hfac := (iX ≫ projectiveLineOver R).fiber_fac special
    have happ := congrArg Scheme.Hom.appTop hfac
    have hL : (Scheme.ΓSpecIso (.of R)).inv ≫
        ((iX ≫ projectiveLineOver R).fiberι special ≫ (iX ≫ projectiveLineOver R)).appTop =
        CommRingCat.ofHom diagR ≫ α := by
      have happDiag : (iX ≫ projectiveLineOver R).appTop =
          (Spec.map (CommRingCat.ofHom diagR)).appTop :=
        congrArg Scheme.Hom.appTop iX_comp_p
      rw [Scheme.Hom.comp_appTop, happDiag, ← Category.assoc,
        ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
    have hR : (Scheme.ΓSpecIso (.of R)).inv ≫
        ((iX ≫ projectiveLineOver R).fiberToSpecResidueField special ≫
          Base.fromSpecResidueField special).appTop =
        ((Scheme.ΓSpecIso (.of R)).inv ≫ (Base.fromSpecResidueField special).appTop) ≫
          ((iX ≫ projectiveLineOver R).fiberToSpecResidueField special).appTop := by
      rw [Scheme.Hom.comp_appTop, Category.assoc]
    have hEq := congrArg ((Scheme.ΓSpecIso (.of R)).inv ≫ ·) happ
    rw [hL, hR] at hEq
    have hval := congrArg (fun f => f (PowerSeries.X : R)) hEq
    change α (diagR PowerSeries.X) =
      ((iX ≫ projectiveLineOver R).fiberToSpecResidueField special).appTop
        (((Scheme.ΓSpecIso (.of R)).inv ≫ (Base.fromSpecResidueField special).appTop)
          (PowerSeries.X : R)) at hval
    rw [hval, fromSpecResidueField_special_appTop_X, map_zero]
  apply sub_eq_zero.mp
  rw [← map_sub, hdiff, map_mul, hdiagX, zero_mul]

theorem solution_aux : ProjectiveSpecializationCounterexample := by
  refine ⟨inferInstance, Spec (.of (R × R)), Proj 𝒜, iX, 𝟙 (Proj 𝒜), fMap,
    isClosedImmersion_iX, inferInstance, ?_, ?_, ?_⟩
  · rw [Category.id_comp, fMap_comp_p, iX_comp_p]
  · let g := iX ≫ projectiveLineOver R
    let h := 𝟙 (Proj 𝒜) ≫ projectiveLineOver R
    have w : fMap ≫ h = g := by
      dsimp only [g, h]
      rw [Category.id_comp, fMap_comp_p, iX_comp_p]
    let a : Spec (Base.residueField generic) ⟶ g.fiber generic :=
      pullback.lift (Base.fromSpecResidueField generic ≫
        Spec.map (CommRingCat.ofHom (RingHom.fst R R))) (𝟙 _)
        (by rw [Category.assoc, fst_comp_g, Category.comp_id, Category.id_comp])
    let b : Spec (Base.residueField generic) ⟶ g.fiber generic :=
      pullback.lift (Base.fromSpecResidueField generic ≫
        Spec.map (CommRingCat.ofHom (RingHom.snd R R))) (𝟙 _)
        (by rw [Category.assoc, snd_comp_g, Category.comp_id, Category.id_comp])
    refine ⟨a, b, pullback.lift_snd _ _ _, pullback.lift_snd _ _ _, ?_⟩
    intro hab
    have h1 := congrArg (· ≫ h.fiberι generic) hab
    rw [Category.assoc, Category.assoc] at h1
    have hfm : fiberMap w generic ≫ h.fiberι generic = g.fiberι generic ≫ fMap :=
      pullback.lift_fst _ _ _
    rw [hfm, ← Category.assoc, ← Category.assoc] at h1
    have ha : a ≫ g.fiberι generic = Base.fromSpecResidueField generic ≫
        Spec.map (CommRingCat.ofHom (RingHom.fst R R)) := pullback.lift_fst _ _ _
    have hb : b ≫ g.fiberι generic = Base.fromSpecResidueField generic ≫
        Spec.map (CommRingCat.ofHom (RingHom.snd R R)) := pullback.lift_fst _ _ _
    rw [ha, hb, Category.assoc, Category.assoc, fst_comp_fMap, snd_comp_fMap] at h1
    dsimp only [sigma] at h1
    rw [← Category.assoc, ← Category.assoc] at h1
    haveI : IsOpenImmersion u := by
      unfold u
      infer_instance
    have h2 : Base.fromSpecResidueField generic ≫ Spec.map (CommRingCat.ofHom (phi 0)) =
        Base.fromSpecResidueField generic ≫ Spec.map (CommRingCat.ofHom (phi PowerSeries.X)) :=
      (cancel_mono u).mp h1
    haveI : generic.asIdeal.IsPrime := generic.isPrime
    rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField,
      Category.assoc, Category.assoc] at h2
    have h3 : Spec.map (CommRingCat.ofHom (algebraMap R generic.asIdeal.ResidueField)) ≫
        Spec.map (CommRingCat.ofHom (phi 0)) =
        Spec.map (CommRingCat.ofHom (algebraMap R generic.asIdeal.ResidueField)) ≫
        Spec.map (CommRingCat.ofHom (phi PowerSeries.X)) :=
      (cancel_epi (Spec.map (Scheme.Spec.residueFieldIso (.of R) generic).inv)).mp h2
    rw [← Spec.map_comp, ← Spec.map_comp] at h3
    have h4 := Spec.map_inj.mp h3
    have h5 := congrArg (fun k => k T) h4
    change algebraMap R generic.asIdeal.ResidueField (phi 0 T) =
      algebraMap R generic.asIdeal.ResidueField (phi PowerSeries.X T) at h5
    rw [phi_T, phi_T, map_zero] at h5
    have h6 : (PowerSeries.X : R) ∈ generic.asIdeal :=
      Ideal.algebraMap_residueField_eq_zero.mp h5.symm
    have h7 : (PowerSeries.X : R) = 0 := h6
    have h8 := congrArg (PowerSeries.coeff 1) h7
    simp at h8
  · let g := iX ≫ projectiveLineOver R
    let h := 𝟙 (Proj 𝒜) ≫ projectiveLineOver R
    have w : fMap ≫ h = g := by
      dsimp only [g, h]
      rw [Category.id_comp, fMap_comp_p, iX_comp_p]
    let c : Spec (Base.residueField special) ⟶ h.fiber special :=
      pullback.lift (Base.fromSpecResidueField special ≫ sigma 0) (𝟙 _)
        (by
          dsimp only [h]
          rw [Category.id_comp, Category.assoc, sigma_comp_p, Category.comp_id, Category.id_comp])
    refine ⟨c, pullback.lift_snd _ _ _, ?_⟩
    apply pullback.hom_ext
    · have hL : fiberMap w special ≫ h.fiberι special =
          g.fiberι special ≫ fMap := pullback.lift_fst _ _ _
      have hR : (g.fiberToSpecResidueField special ≫ c) ≫ h.fiberι special =
          g.fiberToSpecResidueField special ≫ Base.fromSpecResidueField special ≫ sigma 0 := by
        rw [Category.assoc]
        exact congrArg (g.fiberToSpecResidueField special ≫ ·) (pullback.lift_fst _ _ _)
      refine hL.trans (Eq.trans ?_ hR.symm)
      have hgsig : g ≫ sigma 0 = Spec.map (CommRingCat.ofHom phi00) ≫ u := by
        dsimp only [g, sigma]
        rw [iX_comp_p, ← Category.assoc, ← Spec.map_comp]
        have hprod : CommRingCat.ofHom (phi 0) ≫ CommRingCat.ofHom diagR =
            CommRingCat.ofHom phi00 := by
          ext z <;> rfl
        rw [hprod]
      rw [← Category.assoc, ← g.fiber_fac special, Category.assoc, hgsig]
      dsimp only [fMap]
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ u) fiber_special_phi0X_eq_phi00
    · have hL : fiberMap w special ≫ h.fiberToSpecResidueField special =
          g.fiberToSpecResidueField special := pullback.lift_snd _ _ _
      have hR : (g.fiberToSpecResidueField special ≫ c) ≫ h.fiberToSpecResidueField special =
          g.fiberToSpecResidueField special := by
        rw [Category.assoc]
        exact (congrArg (g.fiberToSpecResidueField special ≫ ·) (pullback.lift_snd _ _ _)).trans
          (Category.comp_id _)
      exact hL.trans hR.symm

end

end OMA.P_mo_299885

theorem OMA.solution : type_of% @OMA.S_mo_299885.main :=
  OMA.P_mo_299885.solution_aux
