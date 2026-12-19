import OMAStatements.S_mo_373620

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial

namespace OMA.S_mo_373620.Proof

abbrev P2 := MvPolynomial (Fin 2) ℂ
abbrev P3 := MvPolynomial (Fin 3) ℂ

/-- Involution `(s, t) ↦ (-s, -t)` on `ℂ[s, t]`. -/
def invAlg : P2 ≃ₐ[ℂ] P2 :=
  AlgEquiv.ofAlgHom
    (aeval (fun i => -X i)) (aeval (fun i => -X i))
    (by ext i; simp) (by ext i; simp)

@[simp] lemma invAlg_X (i : Fin 2) : invAlg (X i) = -X i := by simp [invAlg]

/-- Subalgebra `A = ℂ[s², t², st] ⊆ ℂ[s, t]` of even-degree polynomials. -/
def A : Subalgebra ℂ P2 := AlgHom.equalizer invAlg.toAlgHom (AlgHom.id ℂ P2)

lemma mem_A_iff {p : P2} : p ∈ A ↔ invAlg p = p := Iff.rfl

def az : A := ⟨X 0 * X 1, by simp [mem_A_iff]⟩
def ax : A := ⟨X 0 ^ 2, by simp [mem_A_iff]⟩
def ay : A := ⟨X 1 ^ 2, by simp [mem_A_iff]⟩

lemma ax_ne_zero : ax ≠ 0 := fun h => pow_ne_zero 2 (X_ne_zero 0) (congrArg Subtype.val h)
lemma ay_ne_zero : ay ≠ 0 := fun h => pow_ne_zero 2 (X_ne_zero 1) (congrArg Subtype.val h)

lemma A_isIntegrallyClosed : IsIntegrallyClosed A := by
  have : IsIntegrallyClosed P2 := UniqueFactorizationMonoid.instIsIntegrallyClosed
  rw [isIntegrallyClosed_iff (FractionRing A)]
  intro α hα
  have hinj : Function.Injective ((algebraMap P2 (FractionRing P2)).comp (algebraMap A P2)) :=
    (IsFractionRing.injective P2 (FractionRing P2)).comp Subtype.coe_injective
  let ι : FractionRing A →+* FractionRing P2 := IsFractionRing.lift hinj
  have hι_inj : Function.Injective ι := ι.injective
  have hι_alg (a : A) : ι (algebraMap A (FractionRing A) a) = algebraMap P2 (FractionRing P2) a.1 :=
    IsFractionRing.lift_algebraMap hinj a
  have hα' : IsIntegral P2 (ι α) := by
    obtain ⟨p, hp, hpe⟩ := hα
    refine ⟨p.map (algebraMap A P2), hp.map (algebraMap A P2), ?_⟩
    have hcomp : ι.comp (algebraMap A (FractionRing A)) =
        (algebraMap P2 (FractionRing P2)).comp (algebraMap A P2) := by
      ext a; exact hι_alg a
    rw [Polynomial.eval₂_map, ← hcomp, ← Polynomial.hom_eval₂]
    simpa using congrArg ι hpe
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hα'
  have hinj2 : Function.Injective ((algebraMap P2 (FractionRing P2)).comp invAlg.toRingHom) :=
    (IsFractionRing.injective P2 (FractionRing P2)).comp invAlg.injective
  let σL : FractionRing P2 →+* FractionRing P2 := IsFractionRing.lift hinj2
  have hσL_alg (p : P2) :
      σL (algebraMap P2 (FractionRing P2) p) = algebraMap P2 (FractionRing P2) (invAlg p) :=
    IsFractionRing.lift_algebraMap hinj2 p
  have hσL_fix : σL (ι α) = ι α := by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) α
    have ha : invAlg a.1 = a.1 := a.2
    have hb' : invAlg b.1 = b.1 := b.2
    simp only [map_div₀, hι_alg, hσL_alg, ha, hb']
  have hr_mem : r ∈ A := by
    apply IsFractionRing.injective P2 (FractionRing P2)
    change algebraMap P2 (FractionRing P2) (invAlg r) = algebraMap P2 (FractionRing P2) r
    rw [← hσL_alg, hr, hσL_fix, ← hr]
  refine ⟨⟨r, hr_mem⟩, hι_inj ?_⟩
  rw [hι_alg, hr]

def q3 : P3 := X 0 ^ 2 - X 1 * X 2
def J : Ideal P3 := Ideal.span {q3}

lemma not_formallySmooth_quot : ¬ Algebra.FormallySmooth ℂ (P3 ⧸ J) := by
  intro hfs
  let B := P3 ⧸ (J ^ 2)
  let mk2 : P3 →ₐ[ℂ] B := Ideal.Quotient.mkₐ ℂ (J ^ 2)
  let I : Ideal B := J.map mk2.toRingHom
  have hI2 : I ^ 2 = ⊥ := by
    rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]
    intro x hx; exact (Ideal.Quotient.eq_zero_iff_mem).mpr hx
  let f : P3 ⧸ J →ₐ[ℂ] B ⧸ I :=
    Ideal.Quotient.liftₐ J ((Ideal.Quotient.mkₐ ℂ I).comp mk2) fun x hx => by
      simp only [AlgHom.coe_comp, Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ hx
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.comp_surjective ℂ (P3 ⧸ J) I hI2 f
  have hlift (i : Fin 3) : ∃ u : P3, g (Ideal.Quotient.mkₐ ℂ J (X i)) = mk2 (X i + u * q3) := by
    have hmem : g (Ideal.Quotient.mkₐ ℂ J (X i)) - mk2 (X i) ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      exact AlgHom.congr_fun hg (Ideal.Quotient.mkₐ ℂ J (X i))
    obtain ⟨d, hd, hdeq⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hmem
    rw [J, Ideal.mem_span_singleton] at hd
    obtain ⟨u, rfl⟩ := hd
    refine ⟨u, ?_⟩
    have hadd := eq_add_of_sub_eq' hdeq.symm
    change g (Ideal.Quotient.mkₐ ℂ J (X i)) = mk2 (X i) + mk2 (q3 * u) at hadd
    rw [hadd, mul_comm, map_add]
  obtain ⟨u0, hu0⟩ := hlift 0; obtain ⟨u1, hu1⟩ := hlift 1; obtain ⟨u2, hu2⟩ := hlift 2
  have hzero : g (Ideal.Quotient.mkₐ ℂ J q3) = 0 := by
    have : Ideal.Quotient.mkₐ ℂ J q3 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [this, map_zero]
  have hmemJ2 : (X 0 + u0 * q3) ^ 2 - (X 1 + u1 * q3) * (X 2 + u2 * q3) ∈ J ^ 2 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change mk2 ((X 0 + u0 * q3) ^ 2 - (X 1 + u1 * q3) * (X 2 + u2 * q3)) = 0
    simp only [map_sub, map_pow, map_mul, ← hu0, ← hu1, ← hu2]
    simpa [q3] using hzero
  have hJ2 : J ^ 2 = Ideal.span {q3 ^ 2} := by rw [J, Ideal.span_singleton_pow]
  rw [hJ2, Ideal.mem_span_singleton] at hmemJ2
  obtain ⟨v, hv⟩ := hmemJ2
  have hq3_ne : q3 ≠ 0 := fun h0 => by simpa [q3] using congrArg (MvPolynomial.eval ![1, 0, 0]) h0
  have h1 : 1 + 2 * u0 * X 0 - u1 * X 2 - u2 * X 1 + (u0 ^ 2 - u1 * u2) * q3 = q3 * v := by
    apply mul_left_cancel₀ hq3_ne
    calc q3 * (1 + 2 * u0 * X 0 - u1 * X 2 - u2 * X 1 + (u0 ^ 2 - u1 * u2) * q3)
        = (X 0 + u0 * q3) ^ 2 - (X 1 + u1 * q3) * (X 2 + u2 * q3) := by dsimp [q3]; ring
      _ = q3 ^ 2 * v := hv
      _ = q3 * (q3 * v) := by ring
  have hev := congrArg (MvPolynomial.eval (0 : Fin 3 → ℂ)) h1
  simp [q3] at hev

def toA : P3 →ₐ[ℂ] A := MvPolynomial.aeval ![az, ax, ay]

@[simp] lemma toA_X0 : toA (X 0) = az := by simp [toA]
@[simp] lemma toA_X1 : toA (X 1) = ax := by simp [toA]
@[simp] lemma toA_X2 : toA (X 2) = ay := by simp [toA]
@[simp] lemma toA_C (c : ℂ) : (toA (C c)).1 = C c := by simp [toA]

lemma J_le_ker_toA : J ≤ RingHom.ker toA.toRingHom := by
  rw [J, Ideal.span_le, Set.singleton_subset_iff]
  apply Subtype.ext; simp [toA, q3, az, ax, ay]; ring

def barToA : (P3 ⧸ J) →ₐ[ℂ] A := Ideal.Quotient.liftₐ J toA J_le_ker_toA

lemma invAlg_monomial (d : Fin 2 →₀ ℕ) (c : ℂ) :
    invAlg (monomial d c) = ((-1 : ℂ) ^ (d 0 + d 1)) • monomial d c := by
  rw [monomial_eq]
  have hprod : (d.prod fun i e => (X i : P2) ^ e) = X 0 ^ d 0 * X 1 ^ d 1 := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_two]
  rw [hprod, map_mul, map_mul, ← algebraMap_eq, AlgEquiv.commutes, algebraMap_eq,
    map_pow, map_pow, invAlg_X, invAlg_X, neg_pow (X 0 : P2) (d 0), neg_pow (X 1 : P2) (d 1)]
  simp only [Algebra.smul_def, algebraMap_eq, map_pow, map_neg, map_one]
  ring

lemma coeff_invAlg (p : P2) (d : Fin 2 →₀ ℕ) :
    coeff d (invAlg p) = (-1 : ℂ) ^ (d 0 + d 1) * coeff d p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, coeff_add, hp, hq, mul_add]
  | monomial d' c =>
    simp only [invAlg_monomial, coeff_smul, smul_eq_mul, coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · simp

lemma toA_surjective : Function.Surjective toA := by
  intro ⟨p, hp⟩
  have heven : ∀ d ∈ p.support, Even (d 0 + d 1) := by
    intro d hd
    have hcoeff := congrArg (coeff d) (show invAlg p = p from hp)
    rw [coeff_invAlg] at hcoeff
    have hne : coeff d p ≠ 0 := mem_support_iff.mp hd
    have h1 : (-1 : ℂ) ^ (d 0 + d 1) = 1 := mul_right_cancel₀ hne (by simpa using hcoeff)
    exact (neg_one_pow_eq_one_iff_even (by norm_num)).mp h1
  have hterm : ∀ d ∈ p.support, ∃ q : P3, (toA q).1 = monomial d (coeff d p) := by
    intro d hd
    have hev := heven d hd
    by_cases h0 : Even (d 0)
    · obtain ⟨k0, hk0⟩ := h0
      have h1 : Even (d 1) := by
        obtain ⟨k, hk⟩ := hev
        refine ⟨k - k0, ?_⟩; omega
      obtain ⟨k1, hk1⟩ := h1
      refine ⟨C (coeff d p) * (X 1 ^ k0 * X 2 ^ k1), ?_⟩
      rw [monomial_eq,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Fin.prod_univ_two, hk0, hk1]
      simp only [map_mul, map_pow, toA_X1, toA_X2, Subalgebra.coe_mul, Subalgebra.coe_pow,
        toA_C, ax, ay]
      ring
    · set k0 := d 0 / 2
      set k1 := d 1 / 2
      have h0' : d 0 = 2 * k0 + 1 := by
        rw [Nat.even_iff] at h0; omega
      have h1' : d 1 = 2 * k1 + 1 := by
        obtain ⟨k, hk⟩ := hev; omega
      refine ⟨C (coeff d p) * (X 1 ^ k0 * X 2 ^ k1 * X 0), ?_⟩
      rw [monomial_eq,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Fin.prod_univ_two, h0', h1']
      simp only [map_mul, map_pow, toA_X0, toA_X1, toA_X2, Subalgebra.coe_mul, Subalgebra.coe_pow,
        toA_C, ax, ay, az]
      ring
  choose f hf using hterm
  refine ⟨∑ d ∈ p.support.attach, f d.1 d.2, ?_⟩
  apply Subtype.ext
  rw [map_sum, AddSubmonoidClass.coe_finsetSum]
  change (∑ d ∈ p.support.attach, (toA (f d.1 d.2)).1) = p
  conv_rhs => rw [p.as_sum]
  rw [← Finset.sum_attach p.support]
  exact Finset.sum_congr rfl fun d _ => hf d.1 d.2

lemma ker_toA_le_J : RingHom.ker toA.toRingHom ≤ J := by
  intro p hp
  let e : P3 ≃ₐ[ℂ] Polynomial P2 := MvPolynomial.finSuccEquiv ℂ 2
  let g2 : Polynomial P2 := Polynomial.X ^ 2 - Polynomial.C (X 0 * X 1)
  have hg2 : g2.Monic := Polynomial.monic_X_pow_sub_C _ (by norm_num)
  let r := e p %ₘ g2
  have heq : e p = r + g2 * (e p /ₘ g2) := (Polynomial.modByMonic_add_div (e p) g2).symm
  have hr_deg : r.natDegree < 2 := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · have hg2_deg : g2.degree = (2 : ℕ) :=
        Polynomial.degree_X_pow_sub_C (by norm_num : (0 : ℕ) < 2) (X 0 * X 1)
      have hlt : r.degree < (2 : ℕ) := hg2_deg ▸ Polynomial.degree_modByMonic_lt (e p) hg2
      rw [Polynomial.degree_eq_natDegree hr0] at hlt
      exact WithBot.coe_lt_coe.mp hlt
  let φ2 : P2 →ₐ[ℂ] P2 := aeval ![X 0 ^ 2, X 1 ^ 2]
  have heX0 : e (X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
  have heX1 : e (X 1) = Polynomial.C (X 0) := MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 2))
  have heX2 : e (X 2) = Polynomial.C (X 1) := MvPolynomial.finSuccEquiv_X_succ (j := (1 : Fin 2))
  have heval (u : P3) : Polynomial.eval₂ φ2.toRingHom (X 0 * X 1) (e u) = (toA u).1 := by
    induction u using MvPolynomial.induction_on with
    | C c =>
      rw [toA_C, ← algebraMap_eq, AlgEquiv.commutes,
        IsScalarTower.algebraMap_apply ℂ P2 (Polynomial P2), Polynomial.algebraMap_eq,
        Polynomial.eval₂_C]
      exact AlgHom.commutes φ2 c
    | add u v hu hv =>
      rw [map_add, Polynomial.eval₂_add, hu, hv, map_add, Subalgebra.coe_add]
    | mul_X u i hu =>
      rw [map_mul, Polynomial.eval₂_mul, hu, map_mul, Subalgebra.coe_mul]
      apply congr_arg ((toA u).1 * ·)
      fin_cases i
      · change Polynomial.eval₂ φ2.toRingHom (X 0 * X 1) (e (X 0)) = (toA (X 0)).1
        rw [heX0, Polynomial.eval₂_X, toA_X0]; rfl
      · change Polynomial.eval₂ φ2.toRingHom (X 0 * X 1) (e (X 1)) = (toA (X 1)).1
        rw [heX1, Polynomial.eval₂_C, toA_X1]; change φ2 (X 0) = X 0 ^ 2; simp [φ2]
      · change Polynomial.eval₂ φ2.toRingHom (X 0 * X 1) (e (X 2)) = (toA (X 2)).1
        rw [heX2, Polynomial.eval₂_C, toA_X2]; change φ2 (X 1) = X 1 ^ 2; simp [φ2]
  have heval_g2 : Polynomial.eval₂ φ2.toRingHom (X 0 * X 1) g2 = 0 := by
    simp [g2, φ2]; ring
  have hr0 : φ2 (r.coeff 0) + φ2 (r.coeff 1) * (X 0 * X 1) = 0 := by
    have h1 := congrArg (Polynomial.eval₂ φ2.toRingHom (X 0 * X 1)) heq
    rw [heval, show (toA p).1 = 0 from congrArg Subtype.val hp, Polynomial.eval₂_add,
      Polynomial.eval₂_mul, heval_g2, zero_mul, add_zero] at h1
    have hr_sum : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
      rw [Polynomial.as_sum_range_C_mul_X_pow r]
      have : r.natDegree + 1 ≤ 2 := hr_deg
      interval_cases h : r.natDegree <;> simp [Finset.sum_range_succ]
    rw [hr_sum, Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X] at h1
    exact h1.symm
  have hφ2_mon (d : Fin 2 →₀ ℕ) (c : ℂ) :
      φ2 (monomial d c) = monomial (d.mapRange (2 * ·) (by simp)) c := by
    rw [monomial_eq, monomial_eq,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [φ2, map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      algebraMap_eq, Finsupp.mapRange_apply]
    ring
  have hcoeff_φ2 (a : P2) (d : Fin 2 →₀ ℕ) :
      coeff (d.mapRange (2 * ·) (by simp)) (φ2 a) = coeff d a := by
    induction a using MvPolynomial.induction_on' with
    | add u v hu hv => simp [map_add, coeff_add, hu, hv]
    | monomial d' c =>
      rw [hφ2_mon, coeff_monomial, coeff_monomial]
      by_cases h : d' = d
      · subst h; simp
      · have hne : d'.mapRange (2 * ·) (by simp) ≠ d.mapRange (2 * ·) (by simp) := by
          intro hmap; apply h; ext i; have := Finsupp.ext_iff.mp hmap i; simp at this; omega
        simp [h, hne]
  have hcoeff_φ2_odd (a : P2) (d : Fin 2 →₀ ℕ) :
      coeff (d.mapRange (2 * ·) (by simp)) (φ2 a * (X 0 * X 1)) = 0 := by
    induction a using MvPolynomial.induction_on' with
    | add u v hu hv => simp [map_add, add_mul, coeff_add, hu, hv]
    | monomial d' c =>
      rw [hφ2_mon, show (X 0 * X 1 : P2) = monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 by
        rw [monomial_eq,
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
          Fin.prod_univ_two]; simp]
      rw [monomial_mul, coeff_monomial]
      split_ifs with h1
      · exfalso; have := Finsupp.ext_iff.mp h1 0; simp at this; omega
      · rfl
  have ha0 : r.coeff 0 = 0 := by
    ext d
    have := congrArg (coeff (d.mapRange (2 * ·) (by simp))) hr0
    rw [coeff_add, hcoeff_φ2, hcoeff_φ2_odd, add_zero, coeff_zero] at this
    exact this
  have ha1 : r.coeff 1 = 0 := by
    have hmul : φ2 (r.coeff 1) * (X 0 * X 1) = 0 := by
      simpa [ha0] using hr0
    have h1 : φ2 (r.coeff 1) = 0 := (mul_eq_zero.mp hmul).resolve_right
      (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1))
    ext d
    have := congrArg (coeff (d.mapRange (2 * ·) (by simp))) h1
    rwa [hcoeff_φ2, coeff_zero] at this
  have hr_zero : r = 0 := by
    rw [Polynomial.as_sum_range_C_mul_X_pow r]
    have : r.natDegree + 1 ≤ 2 := hr_deg
    interval_cases h : r.natDegree <;> simp [Finset.sum_range_succ, ha0, ha1]
  have hdvd : g2 ∣ e p := ⟨e p /ₘ g2, by conv_lhs => rw [heq, hr_zero, zero_add]⟩
  obtain ⟨q, hq⟩ := hdvd
  have hq3 : e q3 = g2 := by
    simp only [q3, map_sub, map_pow, map_mul, heX0, heX1, heX2, g2]
  rw [← hq3, ← e.apply_symm_apply q, ← map_mul] at hq
  have hp_eq : p = q3 * e.symm q := e.injective hq
  rw [hp_eq, J, Ideal.mem_span_singleton]
  exact ⟨e.symm q, rfl⟩

def quotEquivA : (P3 ⧸ J) ≃ₐ[ℂ] A :=
  AlgEquiv.ofBijective barToA
    ⟨by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (ker_toA_le_J hx),
     fun y => let ⟨x, hx⟩ := toA_surjective y; ⟨Ideal.Quotient.mk J x, hx⟩⟩

lemma not_smooth_A : ¬ Algebra.Smooth ℂ A := fun _ =>
  not_formallySmooth_quot (Algebra.FormallySmooth.of_equiv quotEquivA.symm)

lemma smooth_P2 : Algebra.Smooth ℂ P2 := ⟨inferInstance, inferInstance⟩

def loc_away_equiv_x : Localization.Away ax ≃ₐ[ℂ] Localization.Away (X 0 : P2) := by
  let φ : P2 →ₐ[ℂ] Localization.Away ax :=
    aeval ![algebraMap A _ ax, algebraMap A _ az]
  have hux : IsUnit (φ (X 0)) := by
    simpa [φ] using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away ax) ax
  let Φ : Localization.Away (X 0 : P2) →ₐ[ℂ] Localization.Away ax :=
    IsLocalization.Away.liftAlgHom (X 0 : P2) hux
  let inv0 := IsLocalization.Away.invSelf (S := Localization.Away (X 0 : P2)) (X 0 : P2)
  let ψ3 : P3 →ₐ[ℂ] Localization.Away (X 0 : P2) :=
    aeval ![algebraMap P2 _ (X 1), algebraMap P2 _ (X 0), algebraMap P2 _ (X 1) ^ 2 * inv0]
  have hJψ : J ≤ RingHom.ker ψ3.toRingHom := by
    rw [J, Ideal.span_le, Set.singleton_subset_iff]
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, q3,
      map_sub, map_pow, map_mul, ψ3, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hmul : algebraMap P2 (Localization.Away (X 0 : P2)) (X 0) * inv0 = 1 :=
      IsLocalization.Away.mul_invSelf (X 0 : P2)
    linear_combination -(algebraMap P2 (Localization.Away (X 0 : P2)) (X 1) ^ 2) * hmul
  let ψ : A →ₐ[ℂ] Localization.Away (X 0 : P2) :=
    (Ideal.Quotient.liftₐ J ψ3 hJψ).comp quotEquivA.symm.toAlgHom
  have hax_eq : quotEquivA.symm ax = Ideal.Quotient.mk J (X 1) := by
    apply quotEquivA.injective
    rw [AlgEquiv.apply_symm_apply]
    change ax = toA (X 1)
    exact toA_X1.symm
  have haz_eq : quotEquivA.symm az = Ideal.Quotient.mk J (X 0) := by
    apply quotEquivA.injective
    rw [AlgEquiv.apply_symm_apply]
    change az = toA (X 0)
    exact toA_X0.symm
  have hay_eq : quotEquivA.symm ay = Ideal.Quotient.mk J (X 2) := by
    apply quotEquivA.injective
    rw [AlgEquiv.apply_symm_apply]
    change ay = toA (X 2)
    exact toA_X2.symm
  have hψ_ax : ψ ax = algebraMap P2 _ (X 0) := by
    change Ideal.Quotient.liftₐ J ψ3 hJψ (quotEquivA.symm ax) = _
    rw [hax_eq]; change ψ3 (X 1) = _; simp [ψ3]
  have hψ_az : ψ az = algebraMap P2 _ (X 1) := by
    change Ideal.Quotient.liftₐ J ψ3 hJψ (quotEquivA.symm az) = _
    rw [haz_eq]; change ψ3 (X 0) = _; simp [ψ3]
  have hψ_ay : ψ ay = algebraMap P2 _ (X 1) ^ 2 * inv0 := by
    change Ideal.Quotient.liftₐ J ψ3 hJψ (quotEquivA.symm ay) = _
    rw [hay_eq]; change ψ3 (X 2) = _; simp [ψ3]
  have hux2 : IsUnit (ψ ax) := by
    rw [hψ_ax]
    exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (X 0 : P2)) (X 0 : P2)
  let Ψ : Localization.Away ax →ₐ[ℂ] Localization.Away (X 0 : P2) :=
    IsLocalization.Away.liftAlgHom ax hux2
  have hΦ_map (p : P2) : Φ (algebraMap P2 _ p) = φ p :=
    IsLocalization.Away.lift_eq (X 0 : P2) hux p
  have hΨ_map (a : A) : Ψ (algebraMap A _ a) = ψ a :=
    IsLocalization.Away.lift_eq ax hux2 a
  refine AlgEquiv.ofAlgHom Ψ Φ ?_ ?_
  · apply IsLocalization.algHom_ext (Submonoid.powers (X 0 : P2))
    ext i
    change Ψ (Φ (algebraMap P2 _ (X i))) = algebraMap P2 _ (X i)
    rw [hΦ_map]
    fin_cases i
    · change Ψ (φ (X 0)) = algebraMap P2 _ (X 0)
      rw [show φ (X 0) = algebraMap A _ ax by simp [φ], hΨ_map, hψ_ax]
    · change Ψ (φ (X 1)) = algebraMap P2 _ (X 1)
      rw [show φ (X 1) = algebraMap A _ az by simp [φ], hΨ_map, hψ_az]
  · apply IsLocalization.algHom_ext (Submonoid.powers ax)
    apply AlgHom.ext; intro a
    obtain ⟨p, rfl⟩ := toA_surjective a
    have hcomp :
        ((Φ.comp Ψ).comp (IsScalarTower.toAlgHom ℂ A (Localization.Away ax))).comp toA =
          (IsScalarTower.toAlgHom ℂ A (Localization.Away ax)).comp toA := by
      ext i
      change Φ (Ψ (algebraMap A _ (toA (X i)))) = algebraMap A _ (toA (X i))
      rw [hΨ_map]
      fin_cases i
      · change Φ (ψ (toA (X 0))) = algebraMap A _ (toA (X 0))
        rw [toA_X0, hψ_az, hΦ_map]; simp [φ]
      · change Φ (ψ (toA (X 1))) = algebraMap A _ (toA (X 1))
        rw [toA_X1, hψ_ax, hΦ_map]; simp [φ]
      · change Φ (ψ (toA (X 2))) = algebraMap A _ (toA (X 2))
        rw [toA_X2, hψ_ay, map_mul, map_pow, hΦ_map]
        have hφ1 : φ (X 1) = algebraMap A (Localization.Away ax) az := by simp [φ]
        rw [hφ1]
        have hrel : az ^ 2 = ax * ay := Subtype.ext (by simp [az, ax, ay]; ring)
        have hmul0 : algebraMap P2 (Localization.Away (X 0 : P2)) (X 0) * inv0 = 1 :=
          IsLocalization.Away.mul_invSelf (X 0 : P2)
        have hΦinv : algebraMap A (Localization.Away ax) ax * Φ inv0 = 1 := by
          have h1 := congrArg Φ hmul0
          rw [map_mul, map_one, hΦ_map] at h1
          simpa [φ] using h1
        have hunit : IsUnit (algebraMap A (Localization.Away ax) ax) :=
          IsLocalization.Away.algebraMap_isUnit ax
        apply hunit.mul_left_cancel
        rw [mul_left_comm, hΦinv, mul_one, ← map_pow, hrel, map_mul]
    exact AlgHom.congr_fun hcomp p

/-- Swap automorphism `(s, t) ↦ (t, s)` of `P2`, restricting to `A`. -/
def swapP2 : P2 ≃ₐ[ℂ] P2 :=
  AlgEquiv.ofAlgHom
    (aeval ![X 1, X 0]) (aeval ![X 1, X 0])
    (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)

lemma swapP2_comm_invAlg (p : P2) : invAlg (swapP2 p) = swapP2 (invAlg p) := by
  have h : invAlg.toAlgHom.comp swapP2.toAlgHom = swapP2.toAlgHom.comp invAlg.toAlgHom := by
    ext i; fin_cases i <;> simp [swapP2]
  exact AlgHom.congr_fun h p

lemma swapP2_swapP2 (p : P2) : swapP2 (swapP2 p) = p :=
  AlgEquiv.apply_symm_apply swapP2 p

def swapA : A ≃ₐ[ℂ] A :=
  AlgEquiv.ofAlgHom
    { toFun := fun a => ⟨swapP2 a.1, by rw [mem_A_iff, swapP2_comm_invAlg, show invAlg a.1 = a.1 from a.2]⟩
      map_one' := Subtype.ext (map_one swapP2)
      map_mul' := fun _ _ => Subtype.ext (map_mul swapP2 _ _)
      map_zero' := Subtype.ext (map_zero swapP2)
      map_add' := fun _ _ => Subtype.ext (map_add swapP2 _ _)
      commutes' := fun c => Subtype.ext (swapP2.commutes c) }
    { toFun := fun a => ⟨swapP2 a.1, by rw [mem_A_iff, swapP2_comm_invAlg, show invAlg a.1 = a.1 from a.2]⟩
      map_one' := Subtype.ext (map_one swapP2)
      map_mul' := fun _ _ => Subtype.ext (map_mul swapP2 _ _)
      map_zero' := Subtype.ext (map_zero swapP2)
      map_add' := fun _ _ => Subtype.ext (map_add swapP2 _ _)
      commutes' := fun c => Subtype.ext (swapP2.commutes c) }
    (AlgHom.ext fun a => Subtype.ext (swapP2_swapP2 a.1))
    (AlgHom.ext fun a => Subtype.ext (swapP2_swapP2 a.1))

lemma swapA_ax : swapA ax = ay := Subtype.ext (by simp [swapA, swapP2, ax, ay])
lemma swapA_ay : swapA ay = ax := Subtype.ext (by simp [swapA, swapP2, ax, ay])
lemma swapA_swapA (a : A) : swapA (swapA a) = a := Subtype.ext (swapP2_swapP2 a.1)

def loc_away_equiv_y_x : Localization.Away ay ≃ₐ[ℂ] Localization.Away ax := by
  have huy : IsUnit (((IsScalarTower.toAlgHom ℂ A (Localization.Away ax)).comp swapA.toAlgHom) ay) := by
    simpa [swapA_ay] using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away ax) ax
  have hux : IsUnit (((IsScalarTower.toAlgHom ℂ A (Localization.Away ay)).comp swapA.toAlgHom) ax) := by
    simpa [swapA_ax] using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away ay) ay
  let F : Localization.Away ay →ₐ[ℂ] Localization.Away ax :=
    IsLocalization.Away.liftAlgHom ay huy
  let G : Localization.Away ax →ₐ[ℂ] Localization.Away ay :=
    IsLocalization.Away.liftAlgHom ax hux
  have hF_map (a : A) : F (algebraMap A _ a) = algebraMap A _ (swapA a) :=
    IsLocalization.Away.lift_eq ay huy a
  have hG_map (a : A) : G (algebraMap A _ a) = algebraMap A _ (swapA a) :=
    IsLocalization.Away.lift_eq ax hux a
  refine AlgEquiv.ofAlgHom F G ?_ ?_
  · apply IsLocalization.algHom_ext (Submonoid.powers ax)
    apply AlgHom.ext; intro a
    change F (G (algebraMap A _ a)) = algebraMap A _ a
    rw [hG_map, hF_map, swapA_swapA]
  · apply IsLocalization.algHom_ext (Submonoid.powers ay)
    apply AlgHom.ext; intro a
    change G (F (algebraMap A _ a)) = algebraMap A _ a
    rw [hF_map, hG_map, swapA_swapA]

lemma smooth_loc_ax : Algebra.Smooth ℂ (Localization.Away ax) := by
  have : Algebra.Smooth ℂ P2 := smooth_P2
  have : Algebra.Smooth P2 (Localization.Away (X 0 : P2)) :=
    Algebra.Smooth.of_isLocalization_Away (X 0 : P2)
  have : Algebra.Smooth ℂ (Localization.Away (X 0 : P2)) :=
    Algebra.Smooth.comp ℂ P2 (Localization.Away (X 0 : P2))
  exact Algebra.Smooth.of_equiv loc_away_equiv_x.symm

lemma smooth_loc_ay : Algebra.Smooth ℂ (Localization.Away ay) := by
  have : Algebra.Smooth ℂ (Localization.Away ax) := smooth_loc_ax
  exact Algebra.Smooth.of_equiv loc_away_equiv_y_x.symm

lemma finiteType_A : Algebra.FiniteType ℂ A :=
  Algebra.FiniteType.of_surjective toA toA_surjective

abbrev W : Scheme.{0} := Spec (CommRingCat.of A)

abbrev wToSpec : W ⟶ Spec (CommRingCat.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ A))

lemma hW_finiteType : LocallyOfFiniteType wToSpec := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr finiteType_A

def hW : IsVariety ℂ W where
  toSpec := wToSpec
  integral := inferInstance
  separated := inferInstance
  finiteType := hW_finiteType
  quasiCompact := inferInstance

abbrev Ux : W.Opens := PrimeSpectrum.basicOpen ax
abbrev Uy : W.Opens := PrimeSpectrum.basicOpen ay
abbrev U : W.Opens := Ux ⊔ Uy
abbrev V : Scheme.{0} := U.toScheme
abbrev fV : V ⟶ W := U.ι
abbrev vToSpec : V ⟶ Spec (CommRingCat.of ℂ) := fV ≫ wToSpec

lemma nonempty_U : Nonempty U := by
  refine ⟨⟨⟨⊥, Ideal.isPrime_bot⟩, Or.inl ?_⟩⟩
  change ax ∉ (⊥ : Ideal A)
  rw [Ideal.mem_bot]
  exact ax_ne_zero

lemma compactSpace_V : CompactSpace V := by
  rw [← isCompact_univ_iff]
  have hcomp : IsCompact (U : Set W) :=
    (PrimeSpectrum.isCompact_basicOpen ax).union (PrimeSpectrum.isCompact_basicOpen ay)
  exact isCompact_iff_isCompact_univ.mp hcomp

lemma quasiCompact_fV : QuasiCompact fV := by
  have := compactSpace_V
  infer_instance

lemma quasiCompact_vToSpec : QuasiCompact vToSpec := by
  have := quasiCompact_fV
  have := hW.quasiCompact
  infer_instance

lemma isIntegral_V : IsIntegral V := by
  have := nonempty_U
  infer_instance

def hV : IsVariety ℂ V where
  toSpec := vToSpec
  integral := isIntegral_V
  separated := inferInstance
  finiteType := by
    have := hW_finiteType
    infer_instance
  quasiCompact := quasiCompact_vToSpec

abbrev basicOpenW (a : A) : W.Opens := PrimeSpectrum.basicOpen a

lemma smooth_basicOpen {a : A} (hsm : Algebra.Smooth ℂ (Localization.Away a)) :
    Smooth ((basicOpenW a).ι ≫ wToSpec) := by
  let Ua : W.Opens := basicOpenW a
  let fLoc : Spec (CommRingCat.of (Localization.Away a)) ⟶ W :=
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a)))
  have hLoc_eq : fLoc ≫ wToSpec = Spec.map (CommRingCat.ofHom (algebraMap ℂ (Localization.Away a))) := by
    dsimp [fLoc, wToSpec]
    rw [← Spec.map_comp]
    rfl
  have hspec : Smooth (fLoc ≫ wToSpec) := by
    rw [hLoc_eq, HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr hsm
  have hrange : Set.range Ua.ι = Set.range fLoc := by
    rw [Ua.range_ι]
    have h1 := congrArg SetLike.coe
      (Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of A) a)
    simpa [fLoc, Ua, basicOpenW, Scheme.Hom.opensRange] using h1.symm
  let e := IsOpenImmersion.isoOfRangeEq Ua.ι fLoc hrange
  have hfac : Ua.ι = e.hom ≫ fLoc := (IsOpenImmersion.lift_fac fLoc Ua.ι (le_of_eq hrange)).symm
  change Smooth (Ua.ι ≫ wToSpec)
  rw [hfac, Category.assoc]
  exact MorphismProperty.comp_mem _ _ _ inferInstance hspec

lemma smooth_vToSpec : Smooth vToSpec := by
  let Vx : V.Opens := fV ⁻¹ᵁ Ux
  let Vy : V.Opens := fV ⁻¹ᵁ Uy
  have hsup : (⨆ b : Bool, if b then Vx else Vy) = ⊤ := by
    apply le_antisymm le_top
    intro x _
    rw [TopologicalSpace.Opens.mem_iSup]
    rcases x.2 with hx | hy
    · exact ⟨true, hx⟩
    · exact ⟨false, hy⟩
  have : IsZariskiLocalAtSource @Smooth.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Smooth.{0})
    (fun b : Bool => if b then Vx else Vy) hsup]
  intro b
  cases b
  · change Smooth (Vy.ι ≫ vToSpec)
    have hrange : Set.range (Vy.ι ≫ fV) = Set.range Uy.ι := by
      ext w
      simp only [Scheme.Hom.comp_apply, Set.mem_range, Vy, Uy]
      constructor
      · rintro ⟨⟨⟨w', hw'⟩, hw'y⟩, rfl⟩; exact ⟨⟨w', hw'y⟩, rfl⟩
      · rintro ⟨⟨w', hw'y⟩, rfl⟩; exact ⟨⟨⟨w', Or.inr hw'y⟩, hw'y⟩, rfl⟩
    let e := IsOpenImmersion.isoOfRangeEq (Vy.ι ≫ fV) Uy.ι hrange
    have hsmUy : Smooth (Uy.ι ≫ wToSpec) := smooth_basicOpen smooth_loc_ay
    have hfac : Vy.ι ≫ vToSpec = e.hom ≫ Uy.ι ≫ wToSpec :=
      calc Vy.ι ≫ vToSpec = (Vy.ι ≫ fV) ≫ wToSpec := (Category.assoc _ _ _).symm
        _ = (e.hom ≫ Uy.ι) ≫ wToSpec := by
              rw [show e.hom ≫ Uy.ι = Vy.ι ≫ fV from
                IsOpenImmersion.lift_fac Uy.ι (Vy.ι ≫ fV) (le_of_eq hrange)]
        _ = e.hom ≫ Uy.ι ≫ wToSpec := Category.assoc _ _ _
    rw [hfac]
    exact MorphismProperty.comp_mem _ _ _ inferInstance hsmUy
  · change Smooth (Vx.ι ≫ vToSpec)
    have hrange : Set.range (Vx.ι ≫ fV) = Set.range Ux.ι := by
      ext w
      simp only [Scheme.Hom.comp_apply, Set.mem_range, Vx, Ux]
      constructor
      · rintro ⟨⟨⟨w', hw'⟩, hw'x⟩, rfl⟩; exact ⟨⟨w', hw'x⟩, rfl⟩
      · rintro ⟨⟨w', hw'x⟩, rfl⟩; exact ⟨⟨⟨w', Or.inl hw'x⟩, hw'x⟩, rfl⟩
    let e := IsOpenImmersion.isoOfRangeEq (Vx.ι ≫ fV) Ux.ι hrange
    have hsmUx : Smooth (Ux.ι ≫ wToSpec) := smooth_basicOpen smooth_loc_ax
    have hfac : Vx.ι ≫ vToSpec = e.hom ≫ Ux.ι ≫ wToSpec :=
      calc Vx.ι ≫ vToSpec = (Vx.ι ≫ fV) ≫ wToSpec := (Category.assoc _ _ _).symm
        _ = (e.hom ≫ Ux.ι) ≫ wToSpec := by
              rw [show e.hom ≫ Ux.ι = Vx.ι ≫ fV from
                IsOpenImmersion.lift_fac Ux.ι (Vx.ι ≫ fV) (le_of_eq hrange)]
        _ = e.hom ≫ Ux.ι ≫ wToSpec := Category.assoc _ _ _
    rw [hfac]
    exact MorphismProperty.comp_mem _ _ _ inferInstance hsmUx

lemma bijective_of_isIso_comp_ringEquiv {R1 R2 R3 R4 : Type}
    [CommRing R1] [CommRing R2] [CommRing R3] [CommRing R4]
    (e1 : R1 ≃+* R2) (f : R2 →+* R3) (e2 : R3 ≃+* R4)
    (h : IsIso (CommRingCat.ofHom e1.toRingHom ≫ CommRingCat.ofHom f ≫ CommRingCat.ofHom e2.toRingHom)) :
    Function.Bijective f := by
  have h1 : IsIso (CommRingCat.ofHom e1.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr e1.bijective
  have h2 : IsIso (CommRingCat.ofHom e2.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr e2.bijective
  have hmid : IsIso (CommRingCat.ofHom f ≫ CommRingCat.ofHom e2.toRingHom) :=
    @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h1 h
  have hf : IsIso (CommRingCat.ofHom f) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h2 hmid
  exact (ConcreteCategory.isIso_iff_bijective (CommRingCat.ofHom f)).mp hf

lemma no_smooth_factorization
    (V₀ : V.Opens) (hV₀ : Nonempty V₀)
    (X' : Scheme.{0}) (hX' : IsVariety ℂ X')
    (i : V₀.toScheme ⟶ X') (g : X' ⟶ W)
    (hSm : Smooth hX'.toSpec) (hi : IsOpenImmersion i) (hg : IsFinite g)
    (hfac : i ≫ g = V₀.ι ≫ fV) (hgW : g ≫ wToSpec = hX'.toSpec) : False := by
  have : IsIntegral X' := hX'.integral
  have : IsAffine X' := isAffine_of_isAffineHom g
  have : IsIntegral V := isIntegral_V
  let φ : CommRingCat.of A ⟶ Γ(X', ⊤) := (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ g.appTop
  have hg_spec : X'.isoSpec.inv ≫ g = Spec.map φ := by
    have hnat := Scheme.toSpecΓ_naturality g
    calc X'.isoSpec.inv ≫ g
        = X'.isoSpec.inv ≫ (g ≫ W.isoSpec.hom) ≫ W.isoSpec.inv := by simp
      _ = X'.isoSpec.inv ≫ (X'.isoSpec.hom ≫ Spec.map g.appTop) ≫ W.isoSpec.inv := by
            rw [show W.isoSpec.hom = W.toSpecΓ from rfl,
              show X'.isoSpec.hom = X'.toSpecΓ from rfl, hnat]
      _ = Spec.map g.appTop ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv := by
            rw [← Category.assoc, ← Category.assoc, X'.isoSpec.inv_hom_id, Category.id_comp,
              Scheme.isoSpec_Spec_inv]
      _ = Spec.map φ := by rw [← Spec.map_comp]
  have hfin_φ : φ.hom.Finite := by
    have : IsFinite (Spec.map φ) := by rw [← hg_spec]; infer_instance
    exact (IsFinite.SpecMap_iff φ).mp this
  have hint_φ : φ.hom.IsIntegral :=
    (RingHom.finite_iff_isIntegral_and_finiteType.mp hfin_φ).1
  let j : V₀.toScheme ⟶ W := V₀.ι ≫ fV
  have hj_open : IsOpenImmersion j := inferInstance
  have : Nonempty V₀.toScheme := hV₀
  have : IsIntegral V₀.toScheme := inferInstance
  let η₀ : V₀.toScheme := genericPoint V₀.toScheme
  have hηX' : i η₀ = genericPoint X' := genericPoint_eq_of_isOpenImmersion i
  have hηW : j η₀ = genericPoint W := genericPoint_eq_of_isOpenImmersion j
  have hgη : g (genericPoint X') = genericPoint W := by
    rw [← hηX', ← Scheme.Hom.comp_apply, hfac, hηW]
  have hstalk_iso : IsIso (g.stalkMap (genericPoint X')) := by
    have h1 : g.stalkMap (i η₀) ≫ i.stalkMap η₀ =
        (W.presheaf.stalkCongr (.of_eq (congrArg (fun k => k η₀) hfac))).hom ≫ j.stalkMap η₀ := by
      rw [← Scheme.Hom.stalkMap_comp]
      exact Scheme.Hom.stalkMap_congr_hom (i ≫ g) j hfac η₀
    have hi_st : IsIso (i.stalkMap η₀) := (IsOpenImmersion.iff_isIso_stalkMap.mp hi).2 η₀
    have hj_st : IsIso (j.stalkMap η₀) := (IsOpenImmersion.iff_isIso_stalkMap.mp hj_open).2 η₀
    have h2 : IsIso (g.stalkMap (i η₀) ≫ i.stalkMap η₀) := by
      rw [h1]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) hj_st
    have h3 : IsIso (g.stalkMap (i η₀)) :=
      @IsIso.of_isIso_comp_right _ _ _ _ _ (g.stalkMap (i η₀)) (i.stalkMap η₀) hi_st h2
    rwa [hηX'] at h3
  let pX : PrimeSpectrum Γ(X', ⊤) := genericPoint (Spec Γ(X', ⊤))
  let pW : PrimeSpectrum (CommRingCat.of A) := genericPoint W
  have hpX_bot : pX = (⊥ : PrimeSpectrum Γ(X', ⊤)) := genericPoint_eq_bot_of_affine Γ(X', ⊤)
  have hpW_bot : pW = (⊥ : PrimeSpectrum (CommRingCat.of A)) :=
    genericPoint_eq_bot_of_affine (CommRingCat.of A)
  have hiso_η : X'.isoSpec.inv pX = genericPoint X' :=
    genericPoint_eq_of_isOpenImmersion X'.isoSpec.inv
  have hSpec_base : (Spec.map φ) pX = pW := by
    have h2 := congrArg (fun (k : Spec Γ(X', ⊤) ⟶ W) => k pX) hg_spec
    rw [Scheme.Hom.comp_apply, hiso_η, hgη] at h2
    exact h2.symm
  have hker : RingHom.ker φ.hom = ⊥ := by
    have h1 := congrArg PrimeSpectrum.asIdeal hSpec_base
    change (PrimeSpectrum.comap φ.hom pX).asIdeal = pW.asIdeal at h1
    rw [hpX_bot, hpW_bot] at h1
    exact h1
  have hinj_φ : Function.Injective φ.hom := (RingHom.injective_iff_ker_eq_bot _).mpr hker
  have hSpec_stalk : IsIso ((Spec.map φ).stalkMap pX) := by
    have h1 : (X'.isoSpec.inv ≫ g).stalkMap pX =
        (W.presheaf.stalkCongr (.of_eq (congrArg (fun k => k pX) hg_spec))).hom ≫
          (Spec.map φ).stalkMap pX :=
      Scheme.Hom.stalkMap_congr_hom (X'.isoSpec.inv ≫ g) (Spec.map φ) hg_spec pX
    have hg_st : IsIso (g.stalkMap (X'.isoSpec.inv pX)) := by rwa [hiso_η]
    have hinv_st : IsIso (X'.isoSpec.inv.stalkMap pX) :=
      ((isIso_iff_isIso_stalkMap X'.isoSpec.inv).mp inferInstance).2 pX
    have h2 : IsIso ((X'.isoSpec.inv ≫ g).stalkMap pX) := by
      rw [Scheme.Hom.stalkMap_comp]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ hg_st hinv_st
    rw [h1] at h2
    exact IsIso.of_isIso_comp_left
      (W.presheaf.stalkCongr (.of_eq (congrArg (fun k => k pX) hg_spec))).hom
      ((Spec.map φ).stalkMap pX)
  let pA : PrimeSpectrum (CommRingCat.of A) := PrimeSpectrum.comap φ.hom pX
  let locA := Localization.AtPrime pA.asIdeal
  let locB := Localization.AtPrime pX.asIdeal
  let Lφ : locA →+* locB := Localization.localRingHom pA.asIdeal pX.asIdeal φ.hom rfl
  have hLφ_bij : Function.Bijective Lφ := by
    have hIso : IsIso ((Spec.sheafedSpaceMap φ).hom.stalkMap pX) := hSpec_stalk
    rw [← localRingHom_comp_stalkIso φ pX] at hIso
    exact bijective_of_isIso_comp_ringEquiv _ _ _ hIso
  have hbotA : pA.asIdeal.primeCompl = nonZeroDivisors A := by
    ext x
    have hpA_bot : pA.asIdeal = ⊥ := by
      change (PrimeSpectrum.comap φ.hom pX).asIdeal = ⊥
      rw [hpX_bot]
      exact hker
    change x ∉ pA.asIdeal ↔ x ∈ nonZeroDivisors A
    rw [hpA_bot, Ideal.mem_bot, mem_nonZeroDivisors_iff_ne_zero]
  have hfracA : IsFractionRing A locA := by
    rw [IsFractionRing, ← hbotA]; infer_instance
  have hbotB : pX.asIdeal.primeCompl = nonZeroDivisors Γ(X', ⊤) := by
    ext x
    have hpX_id : pX.asIdeal = ⊥ := by rw [hpX_bot]; rfl
    change x ∉ pX.asIdeal ↔ x ∈ nonZeroDivisors Γ(X', ⊤)
    rw [hpX_id, Ideal.mem_bot, mem_nonZeroDivisors_iff_ne_zero]
  have hfracB : IsFractionRing Γ(X', ⊤) locB := by
    rw [IsFractionRing, ← hbotB]; infer_instance
  have hsurj_φ : Function.Surjective φ.hom := by
    intro b
    obtain ⟨α, hα⟩ := hLφ_bij.2 (algebraMap Γ(X', ⊤) locB b)
    obtain ⟨P, hPmonic, hPb⟩ := hint_φ b
    have hPα : Polynomial.aeval α P = 0 := by
      apply hLφ_bij.1
      rw [map_zero]
      have h1 : Lφ (Polynomial.aeval α P) =
          Polynomial.eval₂ (Lφ.comp (algebraMap A locA)) (Lφ α) P :=
        Polynomial.hom_eval₂ P (algebraMap A locA) Lφ α
      rw [h1, hα]
      have hcomm : Lφ.comp (algebraMap A locA) = (algebraMap Γ(X', ⊤) locB).comp φ.hom := by
        ext a
        exact Localization.localRingHom_to_map pA.asIdeal pX.asIdeal φ.hom rfl a
      rw [hcomm, ← Polynomial.hom_eval₂ P φ.hom (algebraMap Γ(X', ⊤) locB) b, hPb, map_zero]
    have hint_α : IsIntegral A α := ⟨P, hPmonic, hPα⟩
    obtain ⟨a, ha⟩ := (isIntegrallyClosed_iff locA).mp A_isIntegrallyClosed hint_α
    refine ⟨a, ?_⟩
    apply IsFractionRing.injective Γ(X', ⊤) locB
    have h1 := congrArg Lφ ha
    rw [hα] at h1
    rw [← Localization.localRingHom_to_map pA.asIdeal pX.asIdeal φ.hom rfl a]
    exact h1
  let eAB : A ≃+* Γ(X', ⊤) := RingEquiv.ofBijective φ.hom ⟨hinj_φ, hsurj_φ⟩
  let ψℂ : CommRingCat.of ℂ ⟶ Γ(X', ⊤) := CommRingCat.ofHom (algebraMap ℂ A) ≫ φ
  have hψ_spec : X'.isoSpec.inv ≫ hX'.toSpec = Spec.map ψℂ := by
    rw [← hgW, ← Category.assoc, hg_spec, ← Spec.map_comp]
  have hψ_sm : RingHom.Smooth ψℂ.hom := by
    have : Smooth (Spec.map ψℂ) := by rw [← hψ_spec]; infer_instance
    rwa [HasRingHomProperty.Spec_iff (P := @Smooth)] at this
  let : Algebra ℂ Γ(X', ⊤) := ψℂ.hom.toAlgebra
  have hsmB : Algebra.Smooth ℂ Γ(X', ⊤) := hψ_sm
  let eAlg : A ≃ₐ[ℂ] Γ(X', ⊤) :=
    { eAB with commutes' := fun c => rfl }
  exact not_smooth_A (Algebra.Smooth.of_equiv eAlg.symm)

end OMA.S_mo_373620.Proof

open OMA.S_mo_373620 OMA.S_mo_373620.Proof AlgebraicGeometry CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373620.main) := by
  intro h
  have : Smooth hV.toSpec := smooth_vToSpec
  have : QuasiCompact fV := quasiCompact_fV
  rcases h with h1 | h2
  · obtain ⟨X', hX', i, g, hSm, hi, hg, hfac, hgW, _⟩ := h1 ℂ V W hV hW fV rfl
    have : Nonempty (⊤ : V.Opens) := by
      obtain ⟨v⟩ := nonempty_U
      exact ⟨⟨v, trivial⟩⟩
    exact no_smooth_factorization ⊤ inferInstance X' hX'
      ((Scheme.topIso V).hom ≫ i) g hSm inferInstance hg
      (by simp [hfac]) hgW
  · obtain ⟨V₀, hV₀, X', hX', i, g, hSm, hi, hg, hfac, hgW, _⟩ := h2 ℂ V W hV hW fV rfl
    exact no_smooth_factorization V₀ hV₀ X' hX' i g hSm hi hg hfac hgW
