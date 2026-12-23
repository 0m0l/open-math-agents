import OMAStatements.S_mo_429231

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open OMA.S_mo_429231
open scoped Topology

namespace OMA.Disproof_mo_429231

private abbrev R : Type := MvPolynomial (Fin (1 + 1)) ℂ
private abbrev 𝒜 : ℕ → Submodule ℂ R := MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) ℂ
private noncomputable local instance : GradedAlgebra 𝒜 := MvPolynomial.gradedAlgebra
private noncomputable abbrev P1 : Scheme.{0} := projC 1
private noncomputable abbrev sP1 : P1 ⟶ baseC := projCStruct 1

private lemma X_mem_one (i : Fin 2) : (X i : R) ∈ 𝒜 1 :=
  MvPolynomial.isHomogeneous_X ℂ i

private lemma zero_lt_one' : 0 < 1 := Nat.zero_lt_one

/-- The canonical isomorphism `ℂ ≃+* 𝒜 0`. -/
private noncomputable def zeroGradeEquiv : ℂ ≃+* 𝒜 0 where
  toFun c := ⟨C c, MvPolynomial.isHomogeneous_C (Fin 2) c⟩
  invFun f := MvPolynomial.coeff 0 f.1
  left_inv c := by simp
  right_inv f := by
    ext d
    by_cases hd : d = 0
    · subst hd; simp
    · have hf0 : f.1.IsHomogeneous 0 := f.2
      have hcoeff : coeff d f.1 = 0 := by
        by_contra hc
        have hdeg := hf0 hc
        have hsum : d.sum (fun _ e => e) = 0 := by
          simpa [Finsupp.weight_apply, Finsupp.sum] using hdeg
        apply hd
        ext i
        have hi : d i ≤ d.sum (fun _ e => e) := by
          rw [Finsupp.sum]
          by_cases hmem : i ∈ d.support
          · exact Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _) hmem
          · simp [Finsupp.notMem_support_iff.mp hmem]
        exact Nat.eq_zero_of_le_zero (hi.trans_eq hsum)
      simp [coeff_C, Ne.symm hd, hcoeff]
  map_mul' a b := by ext; simp
  map_add' a b := by ext; simp

private lemma awayι_X_struct (i : Fin 2) :
    Proj.awayι 𝒜 (X i) (X_mem_one i) zero_lt_one' ≫ sP1 =
      Spec.map (CommRingCat.ofHom
        ((fromZeroRingHom 𝒜 (Submonoid.powers (X i))).comp (algebraMap ℂ (𝒜 0)))) := by
  change Proj.awayι 𝒜 (X i) (X_mem_one i) zero_lt_one' ≫
      Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (𝒜 0))) = _
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

/-- Evaluation of a polynomial `p ∈ ℂ[x₀, x₁]` at `(a, b) : ℂ × ℂ` as a ring hom. -/
private noncomputable def evalPair (a b : ℂ) : R →+* ℂ :=
  MvPolynomial.eval ![a, b]

/-- The element `X 0 / X 1` in `Away 𝒜 (X 1)`. -/
private noncomputable def zCoord : Away 𝒜 (X 1) :=
  HomogeneousLocalization.mk
    { deg := 1
      num := ⟨X 0, X_mem_one 0⟩
      den := ⟨X 1, X_mem_one 1⟩
      den_mem := ⟨1, by simp⟩ }

/-- The element `X 1 / X 0` in `Away 𝒜 (X 0)`. -/
private noncomputable def wCoord : Away 𝒜 (X 0) :=
  HomogeneousLocalization.mk
    { deg := 1
      num := ⟨X 1, X_mem_one 1⟩
      den := ⟨X 0, X_mem_one 0⟩
      den_mem := ⟨1, by simp⟩ }

/-- A homogeneous polynomial of degree `d` in `ℂ[x₀, x₁]` equals `X₁^d * p(X₀/X₁)`. -/
private noncomputable def dehomog (i : Fin 2) : R →+* Polynomial ℂ :=
  if i = 1 then MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 1]
  else MvPolynomial.eval₂Hom Polynomial.C ![1, Polynomial.X]

private lemma dehomog_one_X0 : dehomog 1 (X 0) = Polynomial.X := by
  simp [dehomog]

private lemma dehomog_one_X1 : dehomog 1 (X 1) = 1 := by
  simp [dehomog]

private lemma dehomog_zero_X0 : dehomog 0 (X 0) = 1 := by
  simp [dehomog]

private lemma dehomog_zero_X1 : dehomog 0 (X 1) = Polynomial.X := by
  simp [dehomog]

private lemma dehomog_one_C (c : ℂ) : dehomog 1 (C c) = Polynomial.C c := by
  simp [dehomog]

private lemma dehomog_zero_C (c : ℂ) : dehomog 0 (C c) = Polynomial.C c := by
  simp [dehomog]

private lemma dehomog_eq_one_on_powers (i : Fin 2) (s : Submonoid.powers (X i : R)) :
    IsUnit (dehomog i s.1) := by
  rcases s.2 with ⟨k, hk⟩
  rw [← hk, map_pow]
  fin_cases i
  · change IsUnit (dehomog 0 (X 0) ^ k)
    rw [dehomog_zero_X0]; simp
  · change IsUnit (dehomog 1 (X 1) ^ k)
    rw [dehomog_one_X1]; simp

/-- The ring homomorphism `Away 𝒜 (X i) →+* ℂ[T]`. -/
private noncomputable def awayToPoly (i : Fin 2) : Away 𝒜 (X i) →+* Polynomial ℂ where
  toFun x := IsLocalization.lift (M := Submonoid.powers (X i : R))
    (g := dehomog i) (dehomog_eq_one_on_powers i) x.val
  map_one' := by simp
  map_mul' x y := by simp
  map_zero' := by simp
  map_add' x y := by simp

/-- The ring homomorphism `ℂ[T] →+* Away 𝒜 (X 1)` sending `T ↦ X 0 / X 1`. -/
private noncomputable def polyToAway1 : Polynomial ℂ →+* Away 𝒜 (X 1) :=
  Polynomial.eval₂RingHom
    ((fromZeroRingHom 𝒜 (Submonoid.powers (X 1 : R))).comp (algebraMap ℂ (𝒜 0)))
    zCoord

/-- The ring homomorphism `ℂ[T] →+* Away 𝒜 (X 0)` sending `T ↦ X 1 / X 0`. -/
private noncomputable def polyToAway0 : Polynomial ℂ →+* Away 𝒜 (X 0) :=
  Polynomial.eval₂RingHom
    ((fromZeroRingHom 𝒜 (Submonoid.powers (X 0 : R))).comp (algebraMap ℂ (𝒜 0)))
    wCoord

private lemma polyToAway1_awayToPoly1_homog {n : ℕ} {a : R} (ha : a ∈ 𝒜 n) :
    polyToAway1 (dehomog 1 a) =
      HomogeneousLocalization.mk
        { deg := n
          num := ⟨a, ha⟩
          den := ⟨X 1 ^ n, by simpa using SetLike.pow_mem_graded n (X_mem_one 1)⟩
          den_mem := (⟨n, rfl⟩ : (X 1 : R) ^ n ∈ Submonoid.powers (X 1 : R)) } := by
  have hsum : a = ∑ d ∈ a.support, monomial d (coeff d a) := a.as_sum
  have hdeg : ∀ d ∈ a.support, d 0 + d 1 = n := by
    intro d hd
    have hmem : coeff d a ≠ 0 := mem_support_iff.mp hd
    have hh := ha hmem
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hh
  apply HomogeneousLocalization.val_injective
  have hval : (polyToAway1 (dehomog 1 a)).val =
      Localization.mk a (⟨X 1 ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (X 1 : R)) := by
    have hval_sum : ∀ (s : Finset (Fin (1 + 1) →₀ ℕ)) (f : (Fin (1 + 1) →₀ ℕ) → Away 𝒜 (X 1)),
        (∑ x ∈ s, f x).val = ∑ x ∈ s, (f x).val := by
      intro s f
      classical
      induction s using Finset.induction with
      | empty => simp
      | @insert x s hx ih => simp [Finset.sum_insert hx, val_add, ih]
    conv_lhs => rw [hsum]
    conv_rhs => rw [hsum]
    rw [map_sum, map_sum, hval_sum, Localization.mk_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hd_eq : d 0 + d 1 = n := hdeg d hd
    have hmon : monomial d (coeff d a) = C (coeff d a) * X 0 ^ d 0 * X 1 ^ d 1 := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
      ring
    rw [hmon]
    simp only [map_mul, map_pow, dehomog_one_C, dehomog_one_X0, dehomog_one_X1, one_pow, mul_one,
      polyToAway1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.eval₂_X, RingHom.comp_apply, val_mul, val_pow]
    have hc : (fromZeroRingHom 𝒜 (Submonoid.powers (X 1 : R)) (algebraMap ℂ (𝒜 0) (coeff d a))).val =
        Localization.mk (C (coeff d a)) 1 := rfl
    have hz : zCoord.val =
        Localization.mk (X 0) (⟨X 1, ⟨1, pow_one _⟩⟩ : Submonoid.powers (X 1 : R)) := rfl
    rw [hc, hz, Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, SubmonoidClass.coe_pow, ← hd_eq, pow_add]
    ring
  exact hval

private lemma polyToAway0_awayToPoly0_homog {n : ℕ} {a : R} (ha : a ∈ 𝒜 n) :
    polyToAway0 (dehomog 0 a) =
      HomogeneousLocalization.mk
        { deg := n
          num := ⟨a, ha⟩
          den := ⟨X 0 ^ n, by simpa using SetLike.pow_mem_graded n (X_mem_one 0)⟩
          den_mem := (⟨n, rfl⟩ : (X 0 : R) ^ n ∈ Submonoid.powers (X 0 : R)) } := by
  have hsum : a = ∑ d ∈ a.support, monomial d (coeff d a) := a.as_sum
  have hdeg : ∀ d ∈ a.support, d 0 + d 1 = n := by
    intro d hd
    have hmem : coeff d a ≠ 0 := mem_support_iff.mp hd
    have hh := ha hmem
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hh
  apply HomogeneousLocalization.val_injective
  have hval : (polyToAway0 (dehomog 0 a)).val =
      Localization.mk a (⟨X 0 ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (X 0 : R)) := by
    have hval_sum : ∀ (s : Finset (Fin (1 + 1) →₀ ℕ)) (f : (Fin (1 + 1) →₀ ℕ) → Away 𝒜 (X 0)),
        (∑ x ∈ s, f x).val = ∑ x ∈ s, (f x).val := by
      intro s f
      classical
      induction s using Finset.induction with
      | empty => simp
      | @insert x s hx ih => simp [Finset.sum_insert hx, val_add, ih]
    conv_lhs => rw [hsum]
    conv_rhs => rw [hsum]
    rw [map_sum, map_sum, hval_sum, Localization.mk_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hd_eq : d 0 + d 1 = n := hdeg d hd
    have hmon : monomial d (coeff d a) = C (coeff d a) * X 0 ^ d 0 * X 1 ^ d 1 := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
      ring
    rw [hmon]
    simp only [map_mul, map_pow, dehomog_zero_C, dehomog_zero_X0, dehomog_zero_X1, one_pow, mul_one,
      polyToAway0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.eval₂_X, RingHom.comp_apply, val_mul, val_pow]
    have hc : (fromZeroRingHom 𝒜 (Submonoid.powers (X 0 : R)) (algebraMap ℂ (𝒜 0) (coeff d a))).val =
        Localization.mk (C (coeff d a)) 1 := rfl
    have hw : wCoord.val =
        Localization.mk (X 1) (⟨X 0, ⟨1, pow_one _⟩⟩ : Submonoid.powers (X 0 : R)) := rfl
    rw [hc, hw, Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, SubmonoidClass.coe_pow, ← hd_eq, pow_add]
    ring
  exact hval

/-- `Away 𝒜 (X 1) ≃+* ℂ[T]` sending `X 0 / X 1 ↦ T`. -/
private noncomputable def away1EquivPoly : Away 𝒜 (X 1) ≃+* Polynomial ℂ :=
  RingEquiv.ofRingHom (awayToPoly 1) polyToAway1
    (by
      apply Polynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, RingHom.id_apply, polyToAway1,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, awayToPoly,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
        change IsLocalization.lift (M := Submonoid.powers (X 1 : R))
            (dehomog_eq_one_on_powers 1)
            (Localization.mk (C c) (1 : Submonoid.powers (X 1 : R))) = Polynomial.C c
        rw [Localization.mk_one_eq_algebraMap,
          IsLocalization.lift_eq (S := Localization (Submonoid.powers (X 1 : R)))
            (dehomog_eq_one_on_powers 1),
          dehomog_one_C]
      · simp only [RingHom.comp_apply, RingHom.id_apply, polyToAway1,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, awayToPoly,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, zCoord, val_mk]
        rw [Localization.mk_eq_mk', IsLocalization.lift_mk'_spec, dehomog_one_X0, dehomog_one_X1,
          one_mul])
    (by
      ext x
      obtain ⟨n, a, ha, rfl⟩ := x.mk_surjective _ (X_mem_one 1)
      have ha' : a ∈ 𝒜 n := by simpa using ha
      simp only [RingHom.comp_apply, RingHom.id_apply, awayToPoly,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      have hden : dehomog 1 (X 1 ^ n) = 1 := by rw [map_pow, dehomog_one_X1, one_pow]
      let p : Submonoid.powers (X 1 : R) := ⟨X 1 ^ n, ⟨n, rfl⟩⟩
      have hlift : IsLocalization.lift (M := Submonoid.powers (X 1 : R))
          (dehomog_eq_one_on_powers 1) (Localization.mk a p) =
          dehomog 1 a := by
        rw [Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
        simp [p, hden]
      change (polyToAway1 (IsLocalization.lift (M := Submonoid.powers (X 1 : R))
          (dehomog_eq_one_on_powers 1) (Localization.mk a p))).val =
        Localization.mk a p
      rw [hlift]
      exact congrArg HomogeneousLocalization.val (polyToAway1_awayToPoly1_homog ha'))

/-- `Away 𝒜 (X 0) ≃+* ℂ[T]` sending `X 1 / X 0 ↦ T`. -/
private noncomputable def away0EquivPoly : Away 𝒜 (X 0) ≃+* Polynomial ℂ :=
  RingEquiv.ofRingHom (awayToPoly 0) polyToAway0
    (by
      apply Polynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, RingHom.id_apply, polyToAway0,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, awayToPoly,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
        change IsLocalization.lift (M := Submonoid.powers (X 0 : R))
            (dehomog_eq_one_on_powers 0)
            (Localization.mk (C c) (1 : Submonoid.powers (X 0 : R))) = Polynomial.C c
        rw [Localization.mk_one_eq_algebraMap,
          IsLocalization.lift_eq (S := Localization (Submonoid.powers (X 0 : R)))
            (dehomog_eq_one_on_powers 0),
          dehomog_zero_C]
      · simp only [RingHom.comp_apply, RingHom.id_apply, polyToAway0,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, awayToPoly,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, wCoord, val_mk]
        rw [Localization.mk_eq_mk', IsLocalization.lift_mk'_spec, dehomog_zero_X1, dehomog_zero_X0,
          one_mul])
    (by
      ext x
      obtain ⟨n, a, ha, rfl⟩ := x.mk_surjective _ (X_mem_one 0)
      have ha' : a ∈ 𝒜 n := by simpa using ha
      simp only [RingHom.comp_apply, RingHom.id_apply, awayToPoly,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      have hden : dehomog 0 (X 0 ^ n) = 1 := by rw [map_pow, dehomog_zero_X0, one_pow]
      let p : Submonoid.powers (X 0 : R) := ⟨X 0 ^ n, ⟨n, rfl⟩⟩
      have hlift : IsLocalization.lift (M := Submonoid.powers (X 0 : R))
          (dehomog_eq_one_on_powers 0) (Localization.mk a p) =
          dehomog 0 a := by
        rw [Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
        simp [p, hden]
      change (polyToAway0 (IsLocalization.lift (M := Submonoid.powers (X 0 : R))
          (dehomog_eq_one_on_powers 0) (Localization.mk a p))).val =
        Localization.mk a p
      rw [hlift]
      exact congrArg HomogeneousLocalization.val (polyToAway0_awayToPoly0_homog ha'))

private lemma away1EquivPoly_symm_eq : away1EquivPoly.symm.toRingHom = polyToAway1 := rfl
private lemma away0EquivPoly_symm_eq : away0EquivPoly.symm.toRingHom = polyToAway0 := rfl

private lemma isDomain_away (i : Fin 2) : IsDomain (Away 𝒜 (X i)) := by
  fin_cases i
  · exact away0EquivPoly.toMulEquiv.isDomain (Polynomial ℂ)
  · exact away1EquivPoly.toMulEquiv.isDomain (Polynomial ℂ)

/-- The irrelevant ideal of `ℂ[x₀, x₁]` is generated by `X 0` and `X 1`. -/
private lemma irrelevant_le_span_X :
    (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ Ideal.span (Set.range (fun i : Fin 2 => (X i : R))) := by
  intro f hf
  rw [f.as_sum]
  refine Ideal.sum_mem _ fun d hd => ?_
  have hmem : coeff d f ≠ 0 := mem_support_iff.mp hd
  by_cases hd0 : d = 0
  · subst hd0
    have : coeff 0 f = 0 := by
      have hf0 : GradedRing.proj 𝒜 0 f = 0 := hf
      have hc : coeff 0 (GradedRing.proj 𝒜 0 f) = coeff 0 f := by
        have hproj : GradedRing.proj 𝒜 0 f = monomial 0 (coeff 0 f) := by
          conv_lhs => rw [f.as_sum]
          rw [map_sum, Finset.sum_eq_single (0 : Fin (1 + 1) →₀ ℕ)]
          · rw [GradedRing.proj_apply]
            have h0 : (monomial (0 : Fin (1 + 1) →₀ ℕ) (coeff 0 f)) ∈ 𝒜 0 := by
              exact MvPolynomial.isHomogeneous_monomial (coeff 0 f) rfl
            exact DirectSum.decompose_of_mem_same 𝒜 h0
          · intro d _ hd0'
            have hsum_pos : 0 < d.sum (fun _ e => e) := by
              by_contra h
              push Not at h
              apply hd0'
              ext j
              have hj : d j ≤ d.sum (fun _ e => e) := by
                rw [Finsupp.sum]
                by_cases hmem' : j ∈ d.support
                · exact Finset.single_le_sum (f := fun k => d k) (fun _ _ => Nat.zero_le _) hmem'
                · simp [Finsupp.notMem_support_iff.mp hmem']
              exact Nat.eq_zero_of_le_zero (hj.trans h)
            have hdeg_pos : d.degree ≠ 0 := by
              intro hd0''
              have hs : d 0 = 0 ∧ d 1 = 0 := by
                simpa [Finsupp.degree_eq_sum] using hd0''
              exact hd0' (by ext j; fin_cases j <;> [exact hs.1; exact hs.2])
            rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne 𝒜
              (MvPolynomial.isHomogeneous_monomial (coeff d f) (rfl : d.degree = d.degree))
              hdeg_pos]
          · intro h0
            simp [notMem_support_iff.mp h0]
        rw [hproj, coeff_monomial]
        simp
      rw [← hc, hf0, coeff_zero]
    exact absurd this hmem
  · have ⟨i, hi⟩ : ∃ i : Fin 2, 0 < d i := by
      by_contra! h
      apply hd0
      ext i
      exact Nat.eq_zero_of_le_zero (h i)
    have hdiv : X i ∣ monomial d (coeff d f) := by
      rw [MvPolynomial.monomial_eq]
      refine dvd_mul_of_dvd_right ?_ _
      exact (dvd_pow_self (X i) hi.ne').trans
        (Finset.dvd_prod_of_mem (fun j => (X j : R) ^ d j) (Finsupp.mem_support_iff.mpr hi.ne'))
    rcases hdiv with ⟨q, hq⟩
    rw [hq]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- The standard 2-chart affine open cover of `ℙ¹_ℂ`. -/
private noncomputable def p1Cover : P1.AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan 𝒜 (fun i : Fin 2 => (X i : R))
    X_mem_one (fun _ => zero_lt_one') irrelevant_le_span_X

/-- `ℙ¹_ℂ` is a complex projective variety. -/
private lemma isProjVariety_P1 : IsProjVariety P1 sP1 := by
  refine ⟨?_, 1, 𝟙 P1, inferInstance, Category.id_comp sP1⟩
  have : ∀ i : p1Cover.openCover.I₀, IsReduced (p1Cover.openCover.X i) := fun i => by
    haveI : IsDomain (Away 𝒜 (X (show Fin 2 from i))) := isDomain_away i
    exact (inferInstance : IsReduced (Spec (.of (Away 𝒜 (X (show Fin 2 from i))))))
  have : IsReduced P1 := IsReduced.of_openCover (X := P1) p1Cover.openCover
  let p₀ : ProjectiveSpectrum 𝒜 :=
    { asHomogeneousIdeal := ⊥
      isPrime := Ideal.isPrime_bot
      not_irrelevant_le := fun h => by
        have hx0 : (X 0 : R) ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal := by
          change GradedRing.proj 𝒜 0 (X 0) = 0
          rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 (X_mem_one 0) (by decide)]
        exact MvPolynomial.X_ne_zero (0 : Fin 2) (h hx0) }
  have : IrreducibleSpace P1 :=
    { isPreirreducible_univ :=
        isPreirreducible_iff_isClosed_union_isClosed.mpr fun Z₁ Z₂ hZ₁ hZ₂ hcover => by
          have hsub : ∀ Z : Set (ProjectiveSpectrum 𝒜), IsClosed Z → p₀ ∈ Z → Set.univ ⊆ Z := by
            intro Z hZ hpZ x _
            by_contra hxZ
            have hU : IsOpen Zᶜ := hZ.isOpen_compl
            obtain ⟨_, ⟨f, rfl⟩, hfx, hsubU⟩ :=
              (ProjectiveSpectrum.isTopologicalBasis_basic_opens 𝒜).mem_nhds_iff.mp
                (hU.mem_nhds hxZ)
            have hfp₀ : p₀ ∈ ProjectiveSpectrum.basicOpen 𝒜 f := by
              change f ∉ (⊥ : HomogeneousIdeal 𝒜)
              intro hf0
              have hf_eq : f = 0 := hf0
              subst hf_eq
              exact hfx (Ideal.zero_mem _)
            exact hsubU hfp₀ hpZ
          rcases hcover (Set.mem_univ p₀) with h1 | h2
          · left; exact hsub Z₁ hZ₁ h1
          · right; exact hsub Z₂ hZ₂ h2
      toNonempty := ⟨p₀⟩ }
  exact AlgebraicGeometry.isIntegral_of_irreducibleSpace_of_isReduced P1

/-! ### Section 2: Automorphisms, `ZMod 2`-action, and quotient map `π` -/

private lemma eval₂Hom_mem_graded (f : Fin (1 + 1) → R) (hf : ∀ i, f i ∈ 𝒜 1)
    {n : ℕ} {a : R} (ha : a ∈ 𝒜 n) :
    MvPolynomial.eval₂Hom C f a ∈ 𝒜 n := by
  rw [a.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hmem : coeff d a ≠ 0 := mem_support_iff.mp hd
  have hdeg : d 0 + d 1 = n := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using ha hmem
  rw [MvPolynomial.monomial_eq, map_mul, eval₂Hom_C]
  have hprod : MvPolynomial.eval₂Hom C f (d.prod fun i e => X i ^ e) ∈ 𝒜 (d 0 + d 1) := by
    rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    rw [map_mul, map_pow, map_pow, eval₂Hom_X', eval₂Hom_X']
    exact SetLike.mul_mem_graded
      (by simpa using SetLike.pow_mem_graded (d 0) (hf 0))
      (by simpa using SetLike.pow_mem_graded (d 1) (hf 1))
  rw [hdeg] at hprod
  have hC : C (coeff d a) ∈ 𝒜 0 := MvPolynomial.isHomogeneous_C (Fin (1 + 1)) (coeff d a)
  simpa using SetLike.mul_mem_graded hC hprod

/-- The graded ring hom `x₀ ↦ -x₀, x₁ ↦ x₁`. -/
private noncomputable def negGradedHom : 𝒜 →+*ᵍ 𝒜 where
  toRingHom := MvPolynomial.eval₂Hom C ![-X 0, X 1]
  map_mem {n a} ha := eval₂Hom_mem_graded ![-X 0, X 1]
    (fun i => by
      fin_cases i
      · exact Submodule.neg_mem _ (X_mem_one 0)
      · exact X_mem_one 1) ha

private lemma negGradedHom_comp_self :
    negGradedHom.comp negGradedHom = GradedRingHom.id 𝒜 := by
  apply DFunLike.coe_injective
  funext p
  change (MvPolynomial.eval₂Hom C ![-X 0, X 1]).comp (MvPolynomial.eval₂Hom C ![-X 0, X 1]) p =
    RingHom.id R p
  refine congrArg (fun φ : R →+* R => φ p) ?_
  apply MvPolynomial.ringHom_ext
  · intro c; simp
  · intro i; fin_cases i <;> simp

private lemma irrelevant_le_map_neg :
    HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant 𝒜).map negGradedHom := by
  intro p hp
  have hpp : negGradedHom (negGradedHom p) = p :=
    congrArg (fun φ : 𝒜 →+*ᵍ 𝒜 => φ p) negGradedHom_comp_self
  rw [← hpp]
  refine Ideal.mem_map_of_mem _ ?_
  change GradedRing.proj 𝒜 0 (negGradedHom p) = 0
  have hp0 : GradedRing.proj 𝒜 0 p = 0 := hp
  have hcomm : GradedRing.proj 𝒜 0 (negGradedHom p) = negGradedHom (GradedRing.proj 𝒜 0 p) := by
    conv_lhs => rw [p.as_sum]
    conv_rhs => rw [p.as_sum]
    rw [map_sum, map_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro d _
    have hmem : monomial d (coeff d p) ∈ 𝒜 d.degree :=
      MvPolynomial.isHomogeneous_monomial (coeff d p) rfl
    have hmem' : negGradedHom (monomial d (coeff d p)) ∈ 𝒜 d.degree :=
      negGradedHom.map_mem hmem
    by_cases h0 : d.degree = 0
    · rw [h0] at hmem hmem'
      rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hmem',
          GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hmem]
    · rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 hmem' h0,
          GradedRing.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 hmem h0, map_zero]
  rw [hcomm, hp0, map_zero]

/-- The graded ring hom `x₀ ↦ x₀ + t x₁, x₁ ↦ x₁`. -/
private noncomputable def transGradedHom (t : ℂ) : 𝒜 →+*ᵍ 𝒜 where
  toRingHom := MvPolynomial.eval₂Hom C ![X 0 + C t * X 1, X 1]
  map_mem {n a} ha := eval₂Hom_mem_graded ![X 0 + C t * X 1, X 1]
    (fun i => by
      fin_cases i
      · refine Submodule.add_mem _ (X_mem_one 0) ?_
        simpa using SetLike.mul_mem_graded
          (MvPolynomial.isHomogeneous_C (Fin (1 + 1)) t) (X_mem_one 1)
      · exact X_mem_one 1) ha

private lemma transGradedHom_zero :
    transGradedHom 0 = GradedRingHom.id 𝒜 := by
  apply DFunLike.coe_injective
  funext p
  change MvPolynomial.eval₂Hom C ![X 0 + C 0 * X 1, X 1] p = RingHom.id R p
  refine congrArg (fun φ : R →+* R => φ p) ?_
  apply MvPolynomial.ringHom_ext
  · intro c; simp
  · intro i; fin_cases i <;> simp

private lemma transGradedHom_comp (s t : ℂ) :
    (transGradedHom s).comp (transGradedHom t) = transGradedHom (s + t) := by
  apply DFunLike.coe_injective
  funext p
  change (MvPolynomial.eval₂Hom C ![X 0 + C s * X 1, X 1]).comp
      (MvPolynomial.eval₂Hom C ![X 0 + C t * X 1, X 1]) p =
      MvPolynomial.eval₂Hom C ![X 0 + C (s + t) * X 1, X 1] p
  refine congrArg (fun φ : R →+* R => φ p) ?_
  apply MvPolynomial.ringHom_ext
  · intro c; simp
  · intro i; fin_cases i <;> simp [map_add]; ring

private lemma irrelevant_le_map_trans (t : ℂ) :
    HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant 𝒜).map (transGradedHom t) := by
  intro p hp
  have hpp : transGradedHom t (transGradedHom (-t) p) = p := by
    have hc := transGradedHom_comp t (-t)
    rw [add_neg_cancel, transGradedHom_zero] at hc
    exact congrArg (fun φ : 𝒜 →+*ᵍ 𝒜 => φ p) hc
  rw [← hpp]
  refine Ideal.mem_map_of_mem _ ?_
  change GradedRing.proj 𝒜 0 (transGradedHom (-t) p) = 0
  have hp0 : GradedRing.proj 𝒜 0 p = 0 := hp
  have hcomm : GradedRing.proj 𝒜 0 (transGradedHom (-t) p) =
      transGradedHom (-t) (GradedRing.proj 𝒜 0 p) := by
    conv_lhs => rw [p.as_sum]
    conv_rhs => rw [p.as_sum]
    rw [map_sum, map_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro d _
    have hmem : monomial d (coeff d p) ∈ 𝒜 d.degree :=
      MvPolynomial.isHomogeneous_monomial (coeff d p) rfl
    have hmem' : transGradedHom (-t) (monomial d (coeff d p)) ∈ 𝒜 d.degree :=
      (transGradedHom (-t)).map_mem hmem
    by_cases h0 : d.degree = 0
    · rw [h0] at hmem hmem'
      rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hmem',
          GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hmem]
    · rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 hmem' h0,
          GradedRing.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 hmem h0, map_zero]
  rw [hcomm, hp0, map_zero]

/-- For any homogeneous `a ∈ 𝒜 m` of positive degree, `awayι a ≫ sP1` is the canonical map. -/
private lemma awayι_comp_sP1 {m : ℕ} (a : R) (ha : a ∈ 𝒜 m) (hm : 0 < m) :
    Proj.awayι 𝒜 a ha hm ≫ sP1 =
      Spec.map (CommRingCat.ofHom
        ((fromZeroRingHom 𝒜 (Submonoid.powers a)).comp (algebraMap ℂ (𝒜 0)))) := by
  change Proj.awayι 𝒜 a ha hm ≫
      Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (𝒜 0))) = _
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

/-- Helper: `Proj.map f hf` respects equality of graded ring homs. -/
private lemma projMap_eq_of_eq {f g : 𝒜 →+*ᵍ 𝒜}
    {hf : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant 𝒜).map f}
    {hg : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant 𝒜).map g}
    (h : f = g) : Proj.map f hf = Proj.map g hg := by
  subst h; rfl

/-- Helper: any graded ring endomorphism fixing constants induces a `ℂ`-morphism on `ℙ¹_ℂ`. -/
private lemma projMap_comp_sP1 (f : 𝒜 →+*ᵍ 𝒜)
    (hf : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (hC : ∀ c : ℂ, f (C c) = C c) :
    Proj.map f hf ≫ sP1 = sP1 := by
  refine (Proj.mapAffineOpenCover f hf).openCover.hom_ext _ _ fun s => ?_
  let s' : Σ i : PNat, 𝒜 i := s
  have hs : Proj.awayι 𝒜 (f s'.2.1) (f.map_mem s'.2.2) s'.1.2 ≫ Proj.map f hf ≫ sP1 =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map f s'.2.1)) ≫
        Proj.awayι 𝒜 s'.2.1 s'.2.2 s'.1.2 ≫ sP1 :=
    Proj.awayι_comp_map_assoc f hf s'.1.2 s'.2.1 s'.2.2 sP1
  refine hs.trans ?_
  have h1 := awayι_comp_sP1 s'.2.1 s'.2.2 s'.1.2
  have h2 := awayι_comp_sP1 (f s'.2.1) (f.map_mem s'.2.2) s'.1.2
  refine (congrArg (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map f s'.2.1)) ≫ ·) h1).trans ?_
  refine (?_ : _ = _).trans h2.symm
  refine (Spec.map_comp _ _).symm.trans ?_
  congr 1
  apply CommRingCat.hom_ext
  ext c
  change (HomogeneousLocalization.Away.map f s'.2.1
      (fromZeroRingHom 𝒜 _ (algebraMap ℂ (𝒜 0) c))).val =
    (fromZeroRingHom 𝒜 _ (algebraMap ℂ (𝒜 0) c)).val
  have hL : (HomogeneousLocalization.Away.map f s'.2.1
      (fromZeroRingHom 𝒜 _ (algebraMap ℂ (𝒜 0) c))).val =
      Localization.mk (f (C c)) (1 : Submonoid.powers (f s'.2.1)) := by
    change (HomogeneousLocalization.map f _ (HomogeneousLocalization.mk
      { deg := 0, num := algebraMap ℂ (𝒜 0) c, den := 1, den_mem := Submonoid.one_mem _ })).val = _
    rw [HomogeneousLocalization.map_mk]
    simp [HomogeneousLocalization.val_mk, map_one]
    rfl
  rw [hL, hC c]
  rfl

/-- The involution `[x₀ : x₁] ↦ [-x₀ : x₁]` on `ℙ¹_ℂ`. -/
private noncomputable def invMor : OverCMor sP1 sP1 :=
  ⟨Proj.map negGradedHom irrelevant_le_map_neg,
    projMap_comp_sP1 negGradedHom irrelevant_le_map_neg fun c => by simp [negGradedHom]⟩

private lemma invMor_comp_self : invMor.1 ≫ invMor.1 = 𝟙 P1 := by
  change Proj.map negGradedHom irrelevant_le_map_neg ≫
      Proj.map negGradedHom irrelevant_le_map_neg = 𝟙 (Proj 𝒜)
  rw [← Proj.map_comp]
  exact (projMap_eq_of_eq negGradedHom_comp_self).trans (Proj.map_id (𝒜 := 𝒜))

/-- The translation `[x₀ : x₁] ↦ [x₀ + t x₁ : x₁]` on `ℙ¹_ℂ`. -/
private noncomputable def transMor (t : ℂ) : OverCMor sP1 sP1 :=
  ⟨Proj.map (transGradedHom t) (irrelevant_le_map_trans t),
    projMap_comp_sP1 (transGradedHom t) (irrelevant_le_map_trans t) fun c => by
      simp [transGradedHom]⟩

private lemma transMor_zero : (transMor 0).1 = 𝟙 P1 := by
  change Proj.map (transGradedHom 0) (irrelevant_le_map_trans 0) = 𝟙 (Proj 𝒜)
  exact (projMap_eq_of_eq transGradedHom_zero).trans (Proj.map_id (𝒜 := 𝒜))

private lemma transMor_comp (s t : ℂ) : (transMor s).1 ≫ (transMor t).1 = (transMor (s + t)).1 := by
  change Proj.map (transGradedHom s) (irrelevant_le_map_trans s) ≫
      Proj.map (transGradedHom t) (irrelevant_le_map_trans t) =
    Proj.map (transGradedHom (s + t)) (irrelevant_le_map_trans (s + t))
  rw [← Proj.map_comp]
  exact projMap_eq_of_eq (transGradedHom_comp s t)

private instance isIso_transMor (t : ℂ) : IsIso (transMor t).1 :=
  ⟨⟨(transMor (-t)).1,
    by rw [transMor_comp, add_neg_cancel, transMor_zero],
    by rw [transMor_comp, neg_add_cancel, transMor_zero]⟩⟩

/-- The `ZMod 2`-action on `ℙ¹_ℂ` generated by `invMor`. -/
private noncomputable def z2Action : FinGroupAction (Multiplicative (ZMod 2)) sP1 where
  onElem g := if g = 1 then ⟨𝟙 P1, Category.id_comp sP1⟩ else invMor
  onElem_one := by simp
  onElem_mul a b := by
    have ha : a = 1 ∨ a = Multiplicative.ofAdd (1 : ZMod 2) := by
      have h : Multiplicative.toAdd a = 0 ∨ Multiplicative.toAdd a = 1 := by
        generalize Multiplicative.toAdd a = x
        fin_cases x
        · left; rfl
        · right; rfl
      rcases h with h | h
      · left; exact Multiplicative.toAdd.injective h
      · right; exact Multiplicative.toAdd.injective h
    have hb : b = 1 ∨ b = Multiplicative.ofAdd (1 : ZMod 2) := by
      have h : Multiplicative.toAdd b = 0 ∨ Multiplicative.toAdd b = 1 := by
        generalize Multiplicative.toAdd b = x
        fin_cases x
        · left; rfl
        · right; rfl
      rcases h with h | h
      · left; exact Multiplicative.toAdd.injective h
      · right; exact Multiplicative.toAdd.injective h
    have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : Multiplicative (ZMod 2)) := by
      intro h
      have := congrArg Multiplicative.toAdd h
      exact (by decide : (1 : ZMod 2) ≠ 0) this
    have hsq : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
      apply Multiplicative.toAdd.injective
      decide
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp
    · simp [hne]
    · simp [hne]
    · simp [hne, hsq, invMor_comp_self]

/-! ### Section 3: Invariant polynomials, quotient map `π`, and `IsCatQuotient` -/

private noncomputable def polyNeg : Polynomial ℂ →+* Polynomial ℂ :=
  Polynomial.eval₂RingHom Polynomial.C (-Polynomial.X)

private noncomputable def polySq : Polynomial ℂ →+* Polynomial ℂ :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 2)

private lemma polyNeg_C (c : ℂ) : polyNeg (Polynomial.C c) = Polynomial.C c := by
  simp [polyNeg]

private lemma polyNeg_X : polyNeg Polynomial.X = -Polynomial.X := by
  simp [polyNeg]

private lemma polySq_C (c : ℂ) : polySq (Polynomial.C c) = Polynomial.C c := by
  simp [polySq]

private lemma polySq_X : polySq Polynomial.X = Polynomial.X ^ 2 := by
  simp [polySq]

private lemma polyNeg_comp_self : polyNeg.comp polyNeg = RingHom.id (Polynomial ℂ) := by
  apply Polynomial.ringHom_ext <;> simp [polyNeg]

private lemma polyNeg_polyNeg (p : Polynomial ℂ) : polyNeg (polyNeg p) = p :=
  congrArg (fun φ : Polynomial ℂ →+* Polynomial ℂ => φ p) polyNeg_comp_self

private lemma polyNeg_comp_polySq : polyNeg.comp polySq = polySq := by
  apply Polynomial.ringHom_ext <;> simp [polyNeg, polySq]

private lemma polyNeg_polySq (q : Polynomial ℂ) : polyNeg (polySq q) = polySq q :=
  congrArg (fun φ : Polynomial ℂ →+* Polynomial ℂ => φ q) polyNeg_comp_polySq

private lemma polyNeg_coeff (p : Polynomial ℂ) (k : ℕ) :
    (polyNeg p).coeff k = (-1 : ℂ) ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, polyNeg_C, polyNeg_X]
    have hpow : (-Polynomial.X : Polynomial ℂ) ^ n = Polynomial.C ((-1 : ℂ) ^ n) * Polynomial.X ^ n := by
      rw [neg_eq_neg_one_mul, mul_pow, ← Polynomial.C_1, ← map_neg, ← map_pow]
    rw [hpow, ← mul_assoc, ← Polynomial.C_mul, mul_comm a ((-1 : ℂ) ^ n), Polynomial.C_mul,
      mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    by_cases hkn : k = n
    · subst hkn; simp
    · simp [hkn]

private lemma polySq_coeff_even (q : Polynomial ℂ) (k : ℕ) :
    (polySq q).coeff (2 * k) = q.coeff k := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    simp [map_add, Polynomial.coeff_add, hp, hr]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, polySq_C, polySq_X,
      ← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hkn : k = n
    · subst hkn; simp
    · have h2 : 2 * k ≠ 2 * n := by omega
      simp [hkn, h2]

private lemma polySq_coeff_odd (q : Polynomial ℂ) (k : ℕ) :
    (polySq q).coeff (2 * k + 1) = 0 := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    simp [map_add, Polynomial.coeff_add, hp, hr]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, polySq_C, polySq_X,
      ← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hne : 2 * k + 1 ≠ 2 * n := by omega
    simp [hne]

private lemma polySq_injective : Function.Injective polySq := by
  intro p q h
  ext k
  have := congrArg (fun r : Polynomial ℂ => r.coeff (2 * k)) h
  simpa [polySq_coeff_even] using this

private lemma exists_polySq_eq_of_polyNeg_eq (p : Polynomial ℂ) (hp : polyNeg p = p) :
    ∃ q : Polynomial ℂ, polySq q = p := by
  refine ⟨∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.monomial k (p.coeff (2 * k)), ?_⟩
  ext m
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k from (two_mul k).symm, polySq_coeff_even]
    rw [Polynomial.finsetSum_coeff]
    by_cases hk : k < p.natDegree + 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Polynomial.coeff_monomial, hjk]
      · intro hk'; exact absurd (Finset.mem_range.mpr hk) hk'
    · rw [Finset.sum_eq_zero]
      · symm; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · intro j hj
        have hjk : j ≠ k := by have := Finset.mem_range.mp hj; omega
        simp [Polynomial.coeff_monomial, hjk]
  · rw [polySq_coeff_odd]
    have hcoeff := congrArg (fun r : Polynomial ℂ => r.coeff (2 * k + 1)) hp
    rw [polyNeg_coeff] at hcoeff
    have hpow : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul]; norm_num
    rw [hpow] at hcoeff
    have h2 : (2 : ℂ) * p.coeff (2 * k + 1) = 0 := by linear_combination -hcoeff
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num) |>.symm

private lemma exists_polySq_eq_mul_polyNeg (f : Polynomial ℂ) :
    ∃ g : Polynomial ℂ, polySq g = f * polyNeg f :=
  exists_polySq_eq_of_polyNeg_eq (f * polyNeg f) (by
    rw [map_mul, polyNeg_polyNeg, mul_comm])

private lemma polySq_mem_powers {g : Polynomial ℂ} {s : Submonoid.powers g} :
    polySq s.1 ∈ Submonoid.powers (polySq g) := by
  rcases s.2 with ⟨n, hn⟩
  exact ⟨n, by rw [← hn, map_pow]⟩

private noncomputable def polySqAway (g : Polynomial ℂ) :
    Localization.Away g →+* Localization.Away (polySq g) :=
  IsLocalization.lift (M := Submonoid.powers g)
    (g := (algebraMap (Polynomial ℂ) (Localization.Away (polySq g))).comp polySq)
    (fun s => IsLocalization.map_units (Localization.Away (polySq g)) ⟨polySq s.1, polySq_mem_powers⟩)

private lemma polyNeg_mem_powers {f : Polynomial ℂ} (hf : polyNeg f = f)
    {s : Submonoid.powers f} : polyNeg s.1 ∈ Submonoid.powers f := by
  rcases s.2 with ⟨n, hn⟩
  exact ⟨n, by rw [← hn, map_pow, hf]⟩

private noncomputable def polyNegAway {f : Polynomial ℂ} (hf : polyNeg f = f) :
    Localization.Away f →+* Localization.Away f :=
  IsLocalization.lift (M := Submonoid.powers f)
    (g := (algebraMap (Polynomial ℂ) (Localization.Away f)).comp polyNeg)
    (fun s => IsLocalization.map_units (Localization.Away f) ⟨polyNeg s.1, polyNeg_mem_powers hf⟩)

private lemma polySqAway_injective (g : Polynomial ℂ) :
    Function.Injective (polySqAway g) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using Localization.induction_on with
  | H p =>
    rcases p with ⟨p, ⟨_, k, rfl⟩⟩
    have h0 : algebraMap (Polynomial ℂ) (Localization.Away (polySq g)) (polySq p) = 0 := by
      have hspec := IsLocalization.lift_mk'_spec
        (S := Localization.Away g)
        (M := Submonoid.powers g)
        (g := (algebraMap (Polynomial ℂ) (Localization.Away (polySq g))).comp polySq)
        (fun s => IsLocalization.map_units (Localization.Away (polySq g)) ⟨polySq s.1, polySq_mem_powers⟩)
        (x := p) (y := ⟨g ^ k, ⟨k, rfl⟩⟩) (v := 0)
      have hspec' := hspec.mp (by rw [← Localization.mk_eq_mk']; exact hx)
      simpa [polySqAway, map_pow] using hspec'
    rw [IsLocalization.map_eq_zero_iff (Submonoid.powers (polySq g))] at h0
    rcases h0 with ⟨⟨_, m, rfl⟩, hm⟩
    change polySq g ^ m * polySq p = 0 at hm
    rw [← map_pow, ← map_mul] at hm
    have hp : g ^ m * p = 0 := polySq_injective (by simpa using hm)
    rw [show (0 : Localization.Away g) = Localization.mk 0 1 from (Localization.mk_zero 1).symm,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨⟨g ^ m, ⟨m, rfl⟩⟩, by simpa using hp⟩

private lemma exists_polySqAway_eq_of_polyNegAway_eq {g : Polynomial ℂ}
    (x : Localization.Away (polySq g))
    (hx : polyNegAway (polyNeg_polySq g) x = x) :
    ∃ y : Localization.Away g, polySqAway g y = x := by
  by_cases hg : g = 0
  · subst hg
    haveI : Subsingleton (Localization.Away (polySq (0 : Polynomial ℂ))) :=
      IsLocalization.subsingleton (M := Submonoid.powers (polySq (0 : Polynomial ℂ)))
        ⟨1, by simp [polySq]⟩
    exact ⟨0, Subsingleton.elim _ _⟩
  · induction x using Localization.induction_on with
    | H p =>
      rcases p with ⟨p, ⟨_, k, rfl⟩⟩
      let pk : Submonoid.powers (polySq g) := ⟨polySq g ^ k, ⟨k, rfl⟩⟩
      have hfk : polyNeg (polySq g ^ k) = polySq g ^ k := by rw [map_pow, polyNeg_polySq]
      have hx' : Localization.mk (polyNeg p) pk = Localization.mk p pk := by
        have hspec : polyNegAway (polyNeg_polySq g) (Localization.mk p pk) =
            Localization.mk (polyNeg p) pk := by
          have hmk : Localization.mk p pk =
              IsLocalization.mk' (Localization.Away (polySq g)) p pk :=
            congrFun (congrFun (Localization.mk_eq_mk' (R := Polynomial ℂ) (M := Submonoid.powers (polySq g))) p) pk
          rw [hmk]
          exact (IsLocalization.lift_mk'_spec
            (S := Localization.Away (polySq g))
            (M := Submonoid.powers (polySq g))
            (g := (algebraMap (Polynomial ℂ) (Localization.Away (polySq g))).comp polyNeg)
            (fun s => IsLocalization.map_units (Localization.Away (polySq g))
              ⟨polyNeg s.1, polyNeg_mem_powers (polyNeg_polySq g)⟩)
            (x := p) (y := pk) (v := Localization.mk (polyNeg p) pk)).mpr (by
              simp only [RingHom.comp_apply]
              rw [show polyNeg pk.1 = pk.1 from hfk]
              rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
                Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
              exact ⟨1, by simp [pk]⟩)
        exact hspec.symm.trans hx
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hx'
      rcases hx' with ⟨⟨_, m, rfl⟩, hm⟩
      have hsq_ne : polySq g ≠ 0 := by
        intro h0
        exact hg (polySq_injective (by simpa using h0))
      have hpm : polyNeg p = p := by
        have hmul : polySq g ^ (m + k) * polyNeg p = polySq g ^ (m + k) * p := by
          calc polySq g ^ (m + k) * polyNeg p
              = polySq g ^ m * (polySq g ^ k * polyNeg p) := by rw [pow_add, mul_assoc]
            _ = polySq g ^ m * (polySq g ^ k * p) := by
                simpa [pk, mul_comm, mul_left_comm] using hm
            _ = polySq g ^ (m + k) * p := by rw [pow_add, mul_assoc]
        exact mul_left_cancel₀ (pow_ne_zero _ hsq_ne) hmul
      obtain ⟨q, hq⟩ := exists_polySq_eq_of_polyNeg_eq p hpm
      refine ⟨Localization.mk q (⟨g ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers g), ?_⟩
      rw [Localization.mk_eq_mk']
      exact (IsLocalization.lift_mk'_spec
        (S := Localization.Away g)
        (M := Submonoid.powers g)
        (g := (algebraMap (Polynomial ℂ) (Localization.Away (polySq g))).comp polySq)
        (fun s => IsLocalization.map_units (Localization.Away (polySq g)) ⟨polySq s.1, polySq_mem_powers⟩)
        (x := q) (y := ⟨g ^ k, ⟨k, rfl⟩⟩) (v := Localization.mk p pk)).mpr (by
          simp only [RingHom.comp_apply, map_pow, hq]
          rw [← Localization.mk_one_eq_algebraMap, ← map_pow, ← Localization.mk_one_eq_algebraMap,
            Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          exact ⟨1, by simp [pk]⟩)

/-- The squaring endomorphism `Away 𝒜 (X i) →+* Away 𝒜 (X i)` (`z ↦ z²` on chart 1, `w ↦ w²` on chart 0). -/
private noncomputable def awaySqX : (i : Fin 2) → (Away 𝒜 (X i) →+* Away 𝒜 (X i))
  | 0 => away0EquivPoly.symm.toRingHom.comp (polySq.comp away0EquivPoly.toRingHom)
  | 1 => away1EquivPoly.symm.toRingHom.comp (polySq.comp away1EquivPoly.toRingHom)

private lemma awaySqX_zero_eq_polySq :
    (away0EquivPoly.toRingHom.comp (awaySqX 0)).comp away0EquivPoly.symm.toRingHom = polySq := by
  apply Polynomial.ringHom_ext <;> simp [awaySqX]

private lemma awaySqX_one_eq_polySq :
    (away1EquivPoly.toRingHom.comp (awaySqX 1)).comp away1EquivPoly.symm.toRingHom = polySq := by
  apply Polynomial.ringHom_ext <;> simp [awaySqX]

private lemma awaySqX_zero_comp_fromZero :
    (awaySqX 0).comp ((fromZeroRingHom 𝒜 (Submonoid.powers (X 0 : R))).comp (algebraMap ℂ (𝒜 0))) =
      (fromZeroRingHom 𝒜 (Submonoid.powers (X 0 : R))).comp (algebraMap ℂ (𝒜 0)) := by
  apply RingHom.ext; intro c
  have h1 : away0EquivPoly.symm (Polynomial.C c) =
      fromZeroRingHom 𝒜 (Submonoid.powers (X 0 : R)) (algebraMap ℂ (𝒜 0) c) := by
    change polyToAway0 (Polynomial.C c) = _
    simp [polyToAway0]
  change away0EquivPoly.symm (polySq (away0EquivPoly
    (fromZeroRingHom 𝒜 (Submonoid.powers (X 0 : R)) (algebraMap ℂ (𝒜 0) c)))) =
    fromZeroRingHom 𝒜 (Submonoid.powers (X 0 : R)) (algebraMap ℂ (𝒜 0) c)
  rw [← h1, RingEquiv.apply_symm_apply, polySq_C, h1]

private lemma awaySqX_one_comp_fromZero :
    (awaySqX 1).comp ((fromZeroRingHom 𝒜 (Submonoid.powers (X 1 : R))).comp (algebraMap ℂ (𝒜 0))) =
      (fromZeroRingHom 𝒜 (Submonoid.powers (X 1 : R))).comp (algebraMap ℂ (𝒜 0)) := by
  apply RingHom.ext; intro c
  have h1 : away1EquivPoly.symm (Polynomial.C c) =
      fromZeroRingHom 𝒜 (Submonoid.powers (X 1 : R)) (algebraMap ℂ (𝒜 0) c) := by
    change polyToAway1 (Polynomial.C c) = _
    simp [polyToAway1]
  change away1EquivPoly.symm (polySq (away1EquivPoly
    (fromZeroRingHom 𝒜 (Submonoid.powers (X 1 : R)) (algebraMap ℂ (𝒜 0) c)))) =
    fromZeroRingHom 𝒜 (Submonoid.powers (X 1 : R)) (algebraMap ℂ (𝒜 0) c)
  rw [← h1, RingEquiv.apply_symm_apply, polySq_C, h1]

private lemma awaySqX_comp_fromZero (i : Fin 2) :
    (awaySqX i).comp ((fromZeroRingHom 𝒜 (Submonoid.powers (X i : R))).comp (algebraMap ℂ (𝒜 0))) =
      (fromZeroRingHom 𝒜 (Submonoid.powers (X i : R))).comp (algebraMap ℂ (𝒜 0)) := by
  fin_cases i
  · exact awaySqX_zero_comp_fromZero
  · exact awaySqX_one_comp_fromZero

private lemma awaySqX_zero_wCoord : awaySqX 0 wCoord = wCoord ^ 2 := by
  have hw : away0EquivPoly.symm Polynomial.X = wCoord := by
    change polyToAway0 Polynomial.X = _
    simp [polyToAway0]
  change away0EquivPoly.symm (polySq (away0EquivPoly wCoord)) = wCoord ^ 2
  rw [← hw, RingEquiv.apply_symm_apply, polySq_X, map_pow, hw]

private lemma awaySqX_one_zCoord : awaySqX 1 zCoord = zCoord ^ 2 := by
  have hz : away1EquivPoly.symm Polynomial.X = zCoord := by
    change polyToAway1 Polynomial.X = _
    simp [polyToAway1]
  change away1EquivPoly.symm (polySq (away1EquivPoly zCoord)) = zCoord ^ 2
  rw [← hz, RingEquiv.apply_symm_apply, polySq_X, map_pow, hz]

private noncomputable def awayMapLeft : Away 𝒜 (X 0) →+* Away 𝒜 (X 0 * X 1) :=
  HomogeneousLocalization.awayMap 𝒜 (X_mem_one 1) (rfl : (X 0 * X 1 : R) = X 0 * X 1)

private noncomputable def awayMapRight : Away 𝒜 (X 1) →+* Away 𝒜 (X 0 * X 1) :=
  HomogeneousLocalization.awayMap 𝒜 (X_mem_one 0) (mul_comm (X 0 : R) (X 1))

private lemma awayMap_z_mul_w :
    awayMapRight zCoord * awayMapLeft wCoord = 1 := by
  apply HomogeneousLocalization.val_injective
  let x01 : Submonoid.powers (X 0 * X 1 : R) := ⟨X 0 * X 1, ⟨1, pow_one _⟩⟩
  have hz : (awayMapRight zCoord).val = Localization.mk (X 0 * X 0) x01 := by
    have h := HomogeneousLocalization.val_awayMap_mk (𝒜 := 𝒜) (f := X 1) (g := X 0)
      (X_mem_one 0) (mul_comm (X 0 : R) (X 1)) (n := 1) (i := 1)
      (a := ⟨X 0, X_mem_one 0⟩) (hi := by simpa using X_mem_one 1)
    have h' : (awayMapRight zCoord).val =
        Localization.mk (X 0 * X 0 ^ 1) (⟨(X 0 * X 1) ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers (X 0 * X 1 : R)) := by
      simpa [awayMapRight, zCoord] using h
    exact h'.trans (by
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp [x01]⟩)
  have hw : (awayMapLeft wCoord).val = Localization.mk (X 1 * X 1) x01 := by
    have h := HomogeneousLocalization.val_awayMap_mk (𝒜 := 𝒜) (f := X 0) (g := X 1)
      (X_mem_one 1) (rfl : (X 0 * X 1 : R) = X 0 * X 1) (n := 1) (i := 1)
      (a := ⟨X 1, X_mem_one 1⟩) (hi := by simpa using X_mem_one 0)
    have h' : (awayMapLeft wCoord).val =
        Localization.mk (X 1 * X 1 ^ 1) (⟨(X 0 * X 1) ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers (X 0 * X 1 : R)) := by
      simpa [awayMapLeft, wCoord] using h
    exact h'.trans (by
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp [x01]⟩)
  rw [HomogeneousLocalization.val_mul, hz, hw, Localization.mk_mul, HomogeneousLocalization.val_one]
  exact (by rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]; exact ⟨1, by simp [x01]; ring⟩)

private lemma isLocalizationElem_eq_zCoord :
    HomogeneousLocalization.Away.isLocalizationElem (X_mem_one 1) (X_mem_one 0) = zCoord := by
  apply HomogeneousLocalization.val_injective
  simp [HomogeneousLocalization.Away.isLocalizationElem, zCoord, HomogeneousLocalization.val_mk]

private noncomputable def awaySq01 : Away 𝒜 (X 0 * X 1) →+* Away 𝒜 (X 0 * X 1) :=
  letI : Algebra (Away 𝒜 (X 1)) (Away 𝒜 (X 0 * X 1)) := awayMapRight.toAlgebra
  haveI : IsLocalization.Away
      (HomogeneousLocalization.Away.isLocalizationElem (X_mem_one 1) (X_mem_one 0))
      (Away 𝒜 (X 0 * X 1)) :=
    HomogeneousLocalization.Away.isLocalization_mul (X_mem_one 1) (X_mem_one 0)
      (mul_comm (X 0 : R) (X 1)) one_ne_zero
  have hu : IsUnit ((awayMapRight.comp (awaySqX 1))
      (HomogeneousLocalization.Away.isLocalizationElem (X_mem_one 1) (X_mem_one 0))) := by
    rw [isLocalizationElem_eq_zCoord, RingHom.comp_apply, awaySqX_one_zCoord, map_pow]
    refine IsUnit.pow 2 ?_
    exact isUnit_iff_exists_inv.mpr ⟨_, awayMap_z_mul_w⟩
  IsLocalization.Away.lift
    (HomogeneousLocalization.Away.isLocalizationElem (X_mem_one 1) (X_mem_one 0)) hu

private lemma awaySq01_comp_awayMapRight :
    awaySq01.comp awayMapRight = awayMapRight.comp (awaySqX 1) := by
  letI : Algebra (Away 𝒜 (X 1)) (Away 𝒜 (X 0 * X 1)) := awayMapRight.toAlgebra
  haveI : IsLocalization.Away
      (HomogeneousLocalization.Away.isLocalizationElem (X_mem_one 1) (X_mem_one 0))
      (Away 𝒜 (X 0 * X 1)) :=
    HomogeneousLocalization.Away.isLocalization_mul (X_mem_one 1) (X_mem_one 0)
      (mul_comm (X 0 : R) (X 1)) one_ne_zero
  apply RingHom.ext; intro x
  dsimp [awaySq01]
  exact IsLocalization.Away.lift_eq
    (x := HomogeneousLocalization.Away.isLocalizationElem (X_mem_one 1) (X_mem_one 0))
    (g := awayMapRight.comp (awaySqX 1)) _ (a := x)

private lemma awaySq01_comp_awayMapLeft :
    awaySq01.comp awayMapLeft = awayMapLeft.comp (awaySqX 0) := by
  have heq : (awaySq01.comp awayMapLeft).comp away0EquivPoly.symm.toRingHom =
      (awayMapLeft.comp (awaySqX 0)).comp away0EquivPoly.symm.toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      have hc : awayMapLeft (away0EquivPoly.symm (Polynomial.C c)) =
          awayMapRight (away1EquivPoly.symm (Polynomial.C c)) := by
        apply HomogeneousLocalization.val_injective
        have h0 : away0EquivPoly.symm (Polynomial.C c) =
            fromZeroRingHom 𝒜 (Submonoid.powers (X 0 : R)) (algebraMap ℂ (𝒜 0) c) := by
          change polyToAway0 (Polynomial.C c) = _; simp [polyToAway0]
        have h1 : away1EquivPoly.symm (Polynomial.C c) =
            fromZeroRingHom 𝒜 (Submonoid.powers (X 1 : R)) (algebraMap ℂ (𝒜 0) c) := by
          change polyToAway1 (Polynomial.C c) = _; simp [polyToAway1]
        rw [h0, h1]
        have hl : (awayMapLeft (fromZeroRingHom 𝒜 (Submonoid.powers (X 0 : R)) (algebraMap ℂ (𝒜 0) c))).val =
            Localization.mk (C c) (1 : Submonoid.powers (X 0 * X 1 : R)) := by
          have h := HomogeneousLocalization.val_awayMap_mk (𝒜 := 𝒜) (f := X 0) (g := X 1)
            (X_mem_one 1) (rfl : (X 0 * X 1 : R) = X 0 * X 1) (n := 0) (i := 0)
            (a := algebraMap ℂ (𝒜 0) c) (hi := by rw [pow_zero]; exact MvPolynomial.isHomogeneous_one _ _)
          have heq : HomogeneousLocalization.mk
              { deg := 0, num := algebraMap ℂ (𝒜 0) c, den := ⟨X 0 ^ 0, by rw [pow_zero]; exact MvPolynomial.isHomogeneous_one _ _⟩,
                den_mem := (⟨0, rfl⟩ : (X 0 : R) ^ 0 ∈ Submonoid.powers (X 0 : R)) } =
              fromZeroRingHom 𝒜 (Submonoid.powers (X 0 : R)) (algebraMap ℂ (𝒜 0) c) := by
            apply HomogeneousLocalization.val_injective
            change Localization.mk (C c) (⟨X 0 ^ 0, ⟨0, rfl⟩⟩ : Submonoid.powers (X 0 : R)) =
              Localization.mk (C c) 1
            rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
            exact ⟨1, by simp⟩
          rw [← heq]
          exact h.trans (by
            rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
            exact ⟨1, by simp⟩)
        have hr : (awayMapRight (fromZeroRingHom 𝒜 (Submonoid.powers (X 1 : R)) (algebraMap ℂ (𝒜 0) c))).val =
            Localization.mk (C c) (1 : Submonoid.powers (X 0 * X 1 : R)) := by
          have h := HomogeneousLocalization.val_awayMap_mk (𝒜 := 𝒜) (f := X 1) (g := X 0)
            (X_mem_one 0) (mul_comm (X 0 : R) (X 1)) (n := 0) (i := 0)
            (a := algebraMap ℂ (𝒜 0) c) (hi := by rw [pow_zero]; exact MvPolynomial.isHomogeneous_one _ _)
          have heq : HomogeneousLocalization.mk
              { deg := 0, num := algebraMap ℂ (𝒜 0) c, den := ⟨X 1 ^ 0, by rw [pow_zero]; exact MvPolynomial.isHomogeneous_one _ _⟩,
                den_mem := (⟨0, rfl⟩ : (X 1 : R) ^ 0 ∈ Submonoid.powers (X 1 : R)) } =
              fromZeroRingHom 𝒜 (Submonoid.powers (X 1 : R)) (algebraMap ℂ (𝒜 0) c) := by
            apply HomogeneousLocalization.val_injective
            change Localization.mk (C c) (⟨X 1 ^ 0, ⟨0, rfl⟩⟩ : Submonoid.powers (X 1 : R)) =
              Localization.mk (C c) 1
            rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
            exact ⟨1, by simp⟩
          rw [← heq]
          exact h.trans (by
            rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
            exact ⟨1, by simp⟩)
        rw [hl, hr]
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hc]
      rw [show awaySq01 (awayMapRight (away1EquivPoly.symm (Polynomial.C c))) =
          awayMapRight (awaySqX 1 (away1EquivPoly.symm (Polynomial.C c))) from
          congrArg (fun φ : _ →+* _ => φ _) awaySq01_comp_awayMapRight]
      have h1 : awaySqX 1 (away1EquivPoly.symm (Polynomial.C c)) = away1EquivPoly.symm (Polynomial.C c) := by
        change away1EquivPoly.symm (polySq (away1EquivPoly (away1EquivPoly.symm (Polynomial.C c)))) = _
        rw [RingEquiv.apply_symm_apply, polySq_C]
      have h0 : awaySqX 0 (away0EquivPoly.symm (Polynomial.C c)) = away0EquivPoly.symm (Polynomial.C c) := by
        change away0EquivPoly.symm (polySq (away0EquivPoly (away0EquivPoly.symm (Polynomial.C c)))) = _
        rw [RingEquiv.apply_symm_apply, polySq_C]
      rw [h1, h0, hc]
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      have hw : away0EquivPoly.symm Polynomial.X = wCoord := by
        change polyToAway0 Polynomial.X = _; simp [polyToAway0]
      rw [hw, awaySqX_zero_wCoord, map_pow]
      have hmul : awaySq01 (awayMapRight zCoord) * awaySq01 (awayMapLeft wCoord) = 1 := by
        rw [← map_mul, awayMap_z_mul_w, map_one]
      have hz := congrArg (fun φ : _ →+* _ => φ zCoord) awaySq01_comp_awayMapRight
      change awaySq01 (awayMapRight zCoord) = awayMapRight (awaySqX 1 zCoord) at hz
      rw [hz, awaySqX_one_zCoord, map_pow] at hmul
      have hprod2 : awayMapRight zCoord ^ 2 * awayMapLeft wCoord ^ 2 = 1 := by
        rw [← mul_pow, awayMap_z_mul_w, one_pow]
      exact (isUnit_iff_exists_inv.mpr ⟨_, hprod2⟩).mul_left_cancel (hmul.trans hprod2.symm)
  apply RingHom.ext; intro x
  have := congrArg (fun φ : _ →+* _ => φ (away0EquivPoly x)) heq
  simpa using this

/-- The chart morphisms `Spec (Away 𝒜 (X i)) ⟶ ℙ¹_ℂ` for the squaring map `π`. -/
private noncomputable def piChart (i : Fin 2) : Spec (.of (Away 𝒜 (X i))) ⟶ P1 :=
  Spec.map (CommRingCat.ofHom (awaySqX i)) ≫ Proj.awayι 𝒜 (X i) (X_mem_one i) zero_lt_one'

private lemma piChart_glue_fin (i j : Fin 2) :
    Limits.pullback.fst (Proj.awayι 𝒜 (X i) (X_mem_one i) zero_lt_one')
        (Proj.awayι 𝒜 (X j) (X_mem_one j) zero_lt_one') ≫ piChart i =
    Limits.pullback.snd (Proj.awayι 𝒜 (X i) (X_mem_one i) zero_lt_one')
        (Proj.awayι 𝒜 (X j) (X_mem_one j) zero_lt_one') ≫ piChart j := by
  have hdiag : ∀ k : Fin 2,
      Limits.pullback.fst (Proj.awayι 𝒜 (X k) (X_mem_one k) zero_lt_one')
          (Proj.awayι 𝒜 (X k) (X_mem_one k) zero_lt_one') ≫ piChart k =
      Limits.pullback.snd (Proj.awayι 𝒜 (X k) (X_mem_one k) zero_lt_one')
          (Proj.awayι 𝒜 (X k) (X_mem_one k) zero_lt_one') ≫ piChart k := fun k => by
    rw [show Limits.pullback.fst (Proj.awayι 𝒜 (X k) (X_mem_one k) zero_lt_one')
            (Proj.awayι 𝒜 (X k) (X_mem_one k) zero_lt_one') =
          Limits.pullback.snd (Proj.awayι 𝒜 (X k) (X_mem_one k) zero_lt_one')
            (Proj.awayι 𝒜 (X k) (X_mem_one k) zero_lt_one') by
        rw [← cancel_mono (Proj.awayι 𝒜 (X k) (X_mem_one k) zero_lt_one'), Limits.pullback.condition]]
  have h01 :
      Limits.pullback.fst (Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one')
          (Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one') ≫ piChart 0 =
      Limits.pullback.snd (Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one')
          (Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one') ≫ piChart 1 := by
    let e := Proj.pullbackAwayιIso 𝒜 (X_mem_one 0) zero_lt_one' (X_mem_one 1) zero_lt_one' rfl
    rw [← cancel_epi e.inv,
      Proj.pullbackAwayιIso_inv_fst_assoc, Proj.pullbackAwayιIso_inv_snd_assoc]
    change Spec.map (CommRingCat.ofHom awayMapLeft) ≫
        Spec.map (CommRingCat.ofHom (awaySqX 0)) ≫ Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one' =
      Spec.map (CommRingCat.ofHom awayMapRight) ≫
        Spec.map (CommRingCat.ofHom (awaySqX 1)) ≫ Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one'
    rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    change Spec.map (CommRingCat.ofHom (awayMapLeft.comp (awaySqX 0))) ≫
        Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one' =
      Spec.map (CommRingCat.ofHom (awayMapRight.comp (awaySqX 1))) ≫
        Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one'
    rw [← awaySq01_comp_awayMapLeft, ← awaySq01_comp_awayMapRight]
    change Spec.map (CommRingCat.ofHom awayMapLeft ≫ CommRingCat.ofHom awaySq01) ≫
        Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one' =
      Spec.map (CommRingCat.ofHom awayMapRight ≫ CommRingCat.ofHom awaySq01) ≫
        Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one'
    rw [Spec.map_comp_assoc, Spec.map_comp_assoc]
    have hL : Spec.map (CommRingCat.ofHom awayMapLeft) ≫ Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one' =
        Proj.awayι 𝒜 (X 0 * X 1) (SetLike.mul_mem_graded (X_mem_one 0) (X_mem_one 1)) (by decide) :=
      Proj.SpecMap_awayMap_awayι 𝒜 (X_mem_one 0) zero_lt_one' (X_mem_one 1) rfl
    have hR : Spec.map (CommRingCat.ofHom awayMapRight) ≫ Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one' =
        Proj.awayι 𝒜 (X 0 * X 1) (SetLike.mul_mem_graded (X_mem_one 0) (X_mem_one 1)) (by decide) :=
      Proj.SpecMap_awayMap_awayι 𝒜 (X_mem_one 1) zero_lt_one' (X_mem_one 0) (mul_comm (X 0 : R) (X 1))
    rw [hL, hR]
  have h10 :
      Limits.pullback.fst (Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one')
          (Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one') ≫ piChart 1 =
      Limits.pullback.snd (Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one')
          (Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one') ≫ piChart 0 := by
    let e := Proj.pullbackAwayιIso 𝒜 (X_mem_one 1) zero_lt_one' (X_mem_one 0) zero_lt_one' (mul_comm (X 0 : R) (X 1))
    rw [← cancel_epi e.inv,
      Proj.pullbackAwayιIso_inv_fst_assoc, Proj.pullbackAwayιIso_inv_snd_assoc]
    change Spec.map (CommRingCat.ofHom awayMapRight) ≫
        Spec.map (CommRingCat.ofHom (awaySqX 1)) ≫ Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one' =
      Spec.map (CommRingCat.ofHom awayMapLeft) ≫
        Spec.map (CommRingCat.ofHom (awaySqX 0)) ≫ Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one'
    rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    change Spec.map (CommRingCat.ofHom (awayMapRight.comp (awaySqX 1))) ≫
        Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one' =
      Spec.map (CommRingCat.ofHom (awayMapLeft.comp (awaySqX 0))) ≫
        Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one'
    rw [← awaySq01_comp_awayMapRight, ← awaySq01_comp_awayMapLeft]
    change Spec.map (CommRingCat.ofHom awayMapRight ≫ CommRingCat.ofHom awaySq01) ≫
        Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one' =
      Spec.map (CommRingCat.ofHom awayMapLeft ≫ CommRingCat.ofHom awaySq01) ≫
        Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one'
    rw [Spec.map_comp_assoc, Spec.map_comp_assoc]
    have hL : Spec.map (CommRingCat.ofHom awayMapLeft) ≫ Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one' =
        Proj.awayι 𝒜 (X 0 * X 1) (SetLike.mul_mem_graded (X_mem_one 0) (X_mem_one 1)) (by decide) :=
      Proj.SpecMap_awayMap_awayι 𝒜 (X_mem_one 0) zero_lt_one' (X_mem_one 1) rfl
    have hR : Spec.map (CommRingCat.ofHom awayMapRight) ≫ Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one' =
        Proj.awayι 𝒜 (X 0 * X 1) (SetLike.mul_mem_graded (X_mem_one 0) (X_mem_one 1)) (by decide) :=
      Proj.SpecMap_awayMap_awayι 𝒜 (X_mem_one 1) zero_lt_one' (X_mem_one 0) (mul_comm (X 0 : R) (X 1))
    rw [hL, hR]
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact hdiag 0
  | ⟨0, _⟩, ⟨1, _⟩ => exact h01
  | ⟨1, _⟩, ⟨0, _⟩ => exact h10
  | ⟨1, _⟩, ⟨1, _⟩ => exact hdiag 1

private lemma piChart_glue (i j : p1Cover.openCover.I₀) :
    Limits.pullback.fst (p1Cover.openCover.f i) (p1Cover.openCover.f j) ≫ piChart i =
    Limits.pullback.snd (p1Cover.openCover.f i) (p1Cover.openCover.f j) ≫ piChart j :=
  piChart_glue_fin i j

/-- The squaring quotient morphism `π : ℙ¹_ℂ ⟶ ℙ¹_ℂ`, `[x₀ : x₁] ↦ [x₀² : x₁²]`. -/
private noncomputable def piMor : OverCMor sP1 sP1 :=
  ⟨p1Cover.openCover.glueMorphisms (fun i => piChart i) piChart_glue,
    p1Cover.openCover.hom_ext _ _ fun i => by
      let i' : Fin 2 := i
      have hi := p1Cover.openCover.ι_glueMorphisms (fun i => piChart i) piChart_glue i
      rw [← Category.assoc, hi]
      have hL : (Spec.map (CommRingCat.ofHom (awaySqX i')) ≫ Proj.awayι 𝒜 (X i') (X_mem_one i') zero_lt_one') ≫ sP1 =
          Spec.map (CommRingCat.ofHom
            ((awaySqX i').comp ((fromZeroRingHom 𝒜 (Submonoid.powers (X i' : R))).comp (algebraMap ℂ (𝒜 0))))) := by
        refine (Category.assoc _ _ _).trans ?_
        rw [awayι_comp_sP1]
        exact (Spec.map_comp _ _).symm
      have hR := awayι_comp_sP1 (X i') (X_mem_one i') zero_lt_one'
      exact hL.trans ((congrArg (fun φ => Spec.map (CommRingCat.ofHom φ)) (awaySqX_comp_fromZero i')).trans hR.symm)⟩

private lemma p1Cover_ι_comp_piMor (i : Fin 2) :
    Proj.awayι 𝒜 (X i) (X_mem_one i) zero_lt_one' ≫ piMor.1 = piChart i :=
  p1Cover.openCover.ι_glueMorphisms (fun i => piChart i) piChart_glue i

/-! ### Section 3C: `invMor ≫ piMor = piMor`, surjectivity, and `IsCatQuotient` -/

/-- The negation endomorphism `Away 𝒜 (X i) →+* Away 𝒜 (X i)` (`z ↦ -z` on chart 1, `w ↦ -w` on chart 0). -/
private noncomputable def awayNegX : (i : Fin 2) → (Away 𝒜 (X i) →+* Away 𝒜 (X i))
  | 0 => away0EquivPoly.symm.toRingHom.comp (polyNeg.comp away0EquivPoly.toRingHom)
  | 1 => away1EquivPoly.symm.toRingHom.comp (polyNeg.comp away1EquivPoly.toRingHom)

private lemma awayNegX_comp_awaySqX (i : Fin 2) :
    (awayNegX i).comp (awaySqX i) = awaySqX i := by
  fin_cases i
  · apply RingHom.ext; intro x
    change away0EquivPoly.symm (polyNeg (away0EquivPoly (away0EquivPoly.symm (polySq (away0EquivPoly x))))) =
      away0EquivPoly.symm (polySq (away0EquivPoly x))
    rw [RingEquiv.apply_symm_apply, polyNeg_polySq]
  · apply RingHom.ext; intro x
    change away1EquivPoly.symm (polyNeg (away1EquivPoly (away1EquivPoly.symm (polySq (away1EquivPoly x))))) =
      away1EquivPoly.symm (polySq (away1EquivPoly x))
    rw [RingEquiv.apply_symm_apply, polyNeg_polySq]

private lemma awayNegX_comp_self (i : Fin 2) :
    (awayNegX i).comp (awayNegX i) = RingHom.id _ := by
  fin_cases i
  · apply RingHom.ext; intro x
    change away0EquivPoly.symm (polyNeg (away0EquivPoly (away0EquivPoly.symm (polyNeg (away0EquivPoly x))))) = x
    rw [RingEquiv.apply_symm_apply, polyNeg_polyNeg, RingEquiv.symm_apply_apply]
  · apply RingHom.ext; intro x
    change away1EquivPoly.symm (polyNeg (away1EquivPoly (away1EquivPoly.symm (polyNeg (away1EquivPoly x))))) = x
    rw [RingEquiv.apply_symm_apply, polyNeg_polyNeg, RingEquiv.symm_apply_apply]

private lemma awayNegX_comp_fromZero (i : Fin 2) :
    (awayNegX i).comp ((fromZeroRingHom 𝒜 (Submonoid.powers (X i : R))).comp (algebraMap ℂ (𝒜 0))) =
      (fromZeroRingHom 𝒜 (Submonoid.powers (X i : R))).comp (algebraMap ℂ (𝒜 0)) := by
  fin_cases i
  · apply RingHom.ext; intro c
    have h1 : away0EquivPoly.symm (Polynomial.C c) =
        fromZeroRingHom 𝒜 (Submonoid.powers (X 0 : R)) (algebraMap ℂ (𝒜 0) c) := by
      change polyToAway0 (Polynomial.C c) = _; simp [polyToAway0]
    change away0EquivPoly.symm (polyNeg (away0EquivPoly
      (fromZeroRingHom 𝒜 (Submonoid.powers (X 0 : R)) (algebraMap ℂ (𝒜 0) c)))) =
      fromZeroRingHom 𝒜 (Submonoid.powers (X 0 : R)) (algebraMap ℂ (𝒜 0) c)
    rw [← h1, RingEquiv.apply_symm_apply, polyNeg_C, h1]
  · apply RingHom.ext; intro c
    have h1 : away1EquivPoly.symm (Polynomial.C c) =
        fromZeroRingHom 𝒜 (Submonoid.powers (X 1 : R)) (algebraMap ℂ (𝒜 0) c) := by
      change polyToAway1 (Polynomial.C c) = _; simp [polyToAway1]
    change away1EquivPoly.symm (polyNeg (away1EquivPoly
      (fromZeroRingHom 𝒜 (Submonoid.powers (X 1 : R)) (algebraMap ℂ (𝒜 0) c)))) =
      fromZeroRingHom 𝒜 (Submonoid.powers (X 1 : R)) (algebraMap ℂ (𝒜 0) c)
    rw [← h1, RingEquiv.apply_symm_apply, polyNeg_C, h1]

private lemma awayNegX_zero_wCoord : awayNegX 0 wCoord = -wCoord := by
  have hw : away0EquivPoly.symm Polynomial.X = wCoord := by
    change polyToAway0 Polynomial.X = _; simp [polyToAway0]
  change away0EquivPoly.symm (polyNeg (away0EquivPoly wCoord)) = -wCoord
  rw [← hw, RingEquiv.apply_symm_apply, polyNeg_X, map_neg, hw]

private lemma awayNegX_one_zCoord : awayNegX 1 zCoord = -zCoord := by
  have hz : away1EquivPoly.symm Polynomial.X = zCoord := by
    change polyToAway1 Polynomial.X = _; simp [polyToAway1]
  change away1EquivPoly.symm (polyNeg (away1EquivPoly zCoord)) = -zCoord
  rw [← hz, RingEquiv.apply_symm_apply, polyNeg_X, map_neg, hz]

private noncomputable def awayNeg01 : Away 𝒜 (X 0 * X 1) →+* Away 𝒜 (X 0 * X 1) :=
  letI : Algebra (Away 𝒜 (X 1)) (Away 𝒜 (X 0 * X 1)) := awayMapRight.toAlgebra
  haveI : IsLocalization.Away
      (HomogeneousLocalization.Away.isLocalizationElem (X_mem_one 1) (X_mem_one 0))
      (Away 𝒜 (X 0 * X 1)) :=
    HomogeneousLocalization.Away.isLocalization_mul (X_mem_one 1) (X_mem_one 0)
      (mul_comm (X 0 : R) (X 1)) one_ne_zero
  have hu : IsUnit ((awayMapRight.comp (awayNegX 1))
      (HomogeneousLocalization.Away.isLocalizationElem (X_mem_one 1) (X_mem_one 0))) := by
    rw [isLocalizationElem_eq_zCoord, RingHom.comp_apply, awayNegX_one_zCoord, map_neg]
    exact (isUnit_iff_exists_inv.mpr ⟨_, awayMap_z_mul_w⟩).neg
  IsLocalization.Away.lift
    (HomogeneousLocalization.Away.isLocalizationElem (X_mem_one 1) (X_mem_one 0)) hu

private lemma awayNeg01_comp_awayMapRight :
    awayNeg01.comp awayMapRight = awayMapRight.comp (awayNegX 1) := by
  letI : Algebra (Away 𝒜 (X 1)) (Away 𝒜 (X 0 * X 1)) := awayMapRight.toAlgebra
  haveI : IsLocalization.Away
      (HomogeneousLocalization.Away.isLocalizationElem (X_mem_one 1) (X_mem_one 0))
      (Away 𝒜 (X 0 * X 1)) :=
    HomogeneousLocalization.Away.isLocalization_mul (X_mem_one 1) (X_mem_one 0)
      (mul_comm (X 0 : R) (X 1)) one_ne_zero
  apply RingHom.ext; intro x
  dsimp [awayNeg01]
  exact IsLocalization.Away.lift_eq
    (x := HomogeneousLocalization.Away.isLocalizationElem (X_mem_one 1) (X_mem_one 0))
    (g := awayMapRight.comp (awayNegX 1)) _ (a := x)

private lemma awayNeg01_comp_awayMapLeft :
    awayNeg01.comp awayMapLeft = awayMapLeft.comp (awayNegX 0) := by
  have heq : (awayNeg01.comp awayMapLeft).comp away0EquivPoly.symm.toRingHom =
      (awayMapLeft.comp (awayNegX 0)).comp away0EquivPoly.symm.toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      have hc : awayMapLeft (away0EquivPoly.symm (Polynomial.C c)) =
          awayMapRight (away1EquivPoly.symm (Polynomial.C c)) := by
        apply HomogeneousLocalization.val_injective
        have h0 : away0EquivPoly.symm (Polynomial.C c) =
            fromZeroRingHom 𝒜 (Submonoid.powers (X 0 : R)) (algebraMap ℂ (𝒜 0) c) := by
          change polyToAway0 (Polynomial.C c) = _; simp [polyToAway0]
        have h1 : away1EquivPoly.symm (Polynomial.C c) =
            fromZeroRingHom 𝒜 (Submonoid.powers (X 1 : R)) (algebraMap ℂ (𝒜 0) c) := by
          change polyToAway1 (Polynomial.C c) = _; simp [polyToAway1]
        rw [h0, h1]
        have hl : (awayMapLeft (fromZeroRingHom 𝒜 (Submonoid.powers (X 0 : R)) (algebraMap ℂ (𝒜 0) c))).val =
            Localization.mk (C c) (1 : Submonoid.powers (X 0 * X 1 : R)) := by
          have h := HomogeneousLocalization.val_awayMap_mk (𝒜 := 𝒜) (f := X 0) (g := X 1)
            (X_mem_one 1) (rfl : (X 0 * X 1 : R) = X 0 * X 1) (n := 0) (i := 0)
            (a := algebraMap ℂ (𝒜 0) c) (hi := by rw [pow_zero]; exact MvPolynomial.isHomogeneous_one _ _)
          have heq : HomogeneousLocalization.mk
              { deg := 0, num := algebraMap ℂ (𝒜 0) c, den := ⟨X 0 ^ 0, by rw [pow_zero]; exact MvPolynomial.isHomogeneous_one _ _⟩,
                den_mem := (⟨0, rfl⟩ : (X 0 : R) ^ 0 ∈ Submonoid.powers (X 0 : R)) } =
              fromZeroRingHom 𝒜 (Submonoid.powers (X 0 : R)) (algebraMap ℂ (𝒜 0) c) := by
            apply HomogeneousLocalization.val_injective
            change Localization.mk (C c) (⟨X 0 ^ 0, ⟨0, rfl⟩⟩ : Submonoid.powers (X 0 : R)) =
              Localization.mk (C c) 1
            rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
            exact ⟨1, by simp⟩
          rw [← heq]
          exact h.trans (by
            rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
            exact ⟨1, by simp⟩)
        have hr : (awayMapRight (fromZeroRingHom 𝒜 (Submonoid.powers (X 1 : R)) (algebraMap ℂ (𝒜 0) c))).val =
            Localization.mk (C c) (1 : Submonoid.powers (X 0 * X 1 : R)) := by
          have h := HomogeneousLocalization.val_awayMap_mk (𝒜 := 𝒜) (f := X 1) (g := X 0)
            (X_mem_one 0) (mul_comm (X 0 : R) (X 1)) (n := 0) (i := 0)
            (a := algebraMap ℂ (𝒜 0) c) (hi := by rw [pow_zero]; exact MvPolynomial.isHomogeneous_one _ _)
          have heq : HomogeneousLocalization.mk
              { deg := 0, num := algebraMap ℂ (𝒜 0) c, den := ⟨X 1 ^ 0, by rw [pow_zero]; exact MvPolynomial.isHomogeneous_one _ _⟩,
                den_mem := (⟨0, rfl⟩ : (X 1 : R) ^ 0 ∈ Submonoid.powers (X 1 : R)) } =
              fromZeroRingHom 𝒜 (Submonoid.powers (X 1 : R)) (algebraMap ℂ (𝒜 0) c) := by
            apply HomogeneousLocalization.val_injective
            change Localization.mk (C c) (⟨X 1 ^ 0, ⟨0, rfl⟩⟩ : Submonoid.powers (X 1 : R)) =
              Localization.mk (C c) 1
            rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
            exact ⟨1, by simp⟩
          rw [← heq]
          exact h.trans (by
            rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
            exact ⟨1, by simp⟩)
        rw [hl, hr]
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hc]
      rw [show awayNeg01 (awayMapRight (away1EquivPoly.symm (Polynomial.C c))) =
          awayMapRight (awayNegX 1 (away1EquivPoly.symm (Polynomial.C c))) from
          congrArg (fun φ : _ →+* _ => φ _) awayNeg01_comp_awayMapRight]
      have h1 : awayNegX 1 (away1EquivPoly.symm (Polynomial.C c)) = away1EquivPoly.symm (Polynomial.C c) := by
        change away1EquivPoly.symm (polyNeg (away1EquivPoly (away1EquivPoly.symm (Polynomial.C c)))) = _
        rw [RingEquiv.apply_symm_apply, polyNeg_C]
      have h0 : awayNegX 0 (away0EquivPoly.symm (Polynomial.C c)) = away0EquivPoly.symm (Polynomial.C c) := by
        change away0EquivPoly.symm (polyNeg (away0EquivPoly (away0EquivPoly.symm (Polynomial.C c)))) = _
        rw [RingEquiv.apply_symm_apply, polyNeg_C]
      rw [h1, h0, hc]
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      have hw : away0EquivPoly.symm Polynomial.X = wCoord := by
        change polyToAway0 Polynomial.X = _; simp [polyToAway0]
      rw [hw, awayNegX_zero_wCoord, map_neg]
      have hmul : awayNeg01 (awayMapRight zCoord) * awayNeg01 (awayMapLeft wCoord) = 1 := by
        rw [← map_mul, awayMap_z_mul_w, map_one]
      have hz := congrArg (fun φ : _ →+* _ => φ zCoord) awayNeg01_comp_awayMapRight
      change awayNeg01 (awayMapRight zCoord) = awayMapRight (awayNegX 1 zCoord) at hz
      rw [hz, awayNegX_one_zCoord, map_neg] at hmul
      have hprod2 : -awayMapRight zCoord * -awayMapLeft wCoord = 1 := by
        rw [← awayMap_z_mul_w]; ring
      exact (isUnit_iff_exists_inv.mpr ⟨_, hprod2⟩).mul_left_cancel (hmul.trans hprod2.symm)
  apply RingHom.ext; intro x
  have := congrArg (fun φ : _ →+* _ => φ (away0EquivPoly x)) heq
  simpa using this

private noncomputable def invChart (i : Fin 2) : Spec (.of (Away 𝒜 (X i))) ⟶ P1 :=
  Spec.map (CommRingCat.ofHom (awayNegX i)) ≫ Proj.awayι 𝒜 (X i) (X_mem_one i) zero_lt_one'

private lemma invChart_glue_fin (i j : Fin 2) :
    Limits.pullback.fst (Proj.awayι 𝒜 (X i) (X_mem_one i) zero_lt_one')
        (Proj.awayι 𝒜 (X j) (X_mem_one j) zero_lt_one') ≫ invChart i =
    Limits.pullback.snd (Proj.awayι 𝒜 (X i) (X_mem_one i) zero_lt_one')
        (Proj.awayι 𝒜 (X j) (X_mem_one j) zero_lt_one') ≫ invChart j := by
  have hdiag : ∀ k : Fin 2,
      Limits.pullback.fst (Proj.awayι 𝒜 (X k) (X_mem_one k) zero_lt_one')
          (Proj.awayι 𝒜 (X k) (X_mem_one k) zero_lt_one') ≫ invChart k =
      Limits.pullback.snd (Proj.awayι 𝒜 (X k) (X_mem_one k) zero_lt_one')
          (Proj.awayι 𝒜 (X k) (X_mem_one k) zero_lt_one') ≫ invChart k := fun k => by
    rw [show Limits.pullback.fst (Proj.awayι 𝒜 (X k) (X_mem_one k) zero_lt_one')
            (Proj.awayι 𝒜 (X k) (X_mem_one k) zero_lt_one') =
          Limits.pullback.snd (Proj.awayι 𝒜 (X k) (X_mem_one k) zero_lt_one')
            (Proj.awayι 𝒜 (X k) (X_mem_one k) zero_lt_one') by
        rw [← cancel_mono (Proj.awayι 𝒜 (X k) (X_mem_one k) zero_lt_one'), Limits.pullback.condition]]
  have h01 :
      Limits.pullback.fst (Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one')
          (Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one') ≫ invChart 0 =
      Limits.pullback.snd (Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one')
          (Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one') ≫ invChart 1 := by
    let e := Proj.pullbackAwayιIso 𝒜 (X_mem_one 0) zero_lt_one' (X_mem_one 1) zero_lt_one' rfl
    rw [← cancel_epi e.inv, Proj.pullbackAwayιIso_inv_fst_assoc, Proj.pullbackAwayιIso_inv_snd_assoc]
    change Spec.map (CommRingCat.ofHom awayMapLeft) ≫
        Spec.map (CommRingCat.ofHom (awayNegX 0)) ≫ Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one' =
      Spec.map (CommRingCat.ofHom awayMapRight) ≫
        Spec.map (CommRingCat.ofHom (awayNegX 1)) ≫ Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one'
    rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    change Spec.map (CommRingCat.ofHom (awayMapLeft.comp (awayNegX 0))) ≫
        Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one' =
      Spec.map (CommRingCat.ofHom (awayMapRight.comp (awayNegX 1))) ≫
        Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one'
    rw [← awayNeg01_comp_awayMapLeft, ← awayNeg01_comp_awayMapRight]
    change Spec.map (CommRingCat.ofHom awayMapLeft ≫ CommRingCat.ofHom awayNeg01) ≫
        Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one' =
      Spec.map (CommRingCat.ofHom awayMapRight ≫ CommRingCat.ofHom awayNeg01) ≫
        Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one'
    rw [Spec.map_comp_assoc, Spec.map_comp_assoc]
    have hL : Spec.map (CommRingCat.ofHom awayMapLeft) ≫ Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one' =
        Proj.awayι 𝒜 (X 0 * X 1) (SetLike.mul_mem_graded (X_mem_one 0) (X_mem_one 1)) (by decide) :=
      Proj.SpecMap_awayMap_awayι 𝒜 (X_mem_one 0) zero_lt_one' (X_mem_one 1) rfl
    have hR : Spec.map (CommRingCat.ofHom awayMapRight) ≫ Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one' =
        Proj.awayι 𝒜 (X 0 * X 1) (SetLike.mul_mem_graded (X_mem_one 0) (X_mem_one 1)) (by decide) :=
      Proj.SpecMap_awayMap_awayι 𝒜 (X_mem_one 1) zero_lt_one' (X_mem_one 0) (mul_comm (X 0 : R) (X 1))
    rw [hL, hR]
  have h10 :
      Limits.pullback.fst (Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one')
          (Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one') ≫ invChart 1 =
      Limits.pullback.snd (Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one')
          (Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one') ≫ invChart 0 := by
    let e := Proj.pullbackAwayιIso 𝒜 (X_mem_one 1) zero_lt_one' (X_mem_one 0) zero_lt_one' (mul_comm (X 0 : R) (X 1))
    rw [← cancel_epi e.inv, Proj.pullbackAwayιIso_inv_fst_assoc, Proj.pullbackAwayιIso_inv_snd_assoc]
    change Spec.map (CommRingCat.ofHom awayMapRight) ≫
        Spec.map (CommRingCat.ofHom (awayNegX 1)) ≫ Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one' =
      Spec.map (CommRingCat.ofHom awayMapLeft) ≫
        Spec.map (CommRingCat.ofHom (awayNegX 0)) ≫ Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one'
    rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    change Spec.map (CommRingCat.ofHom (awayMapRight.comp (awayNegX 1))) ≫
        Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one' =
      Spec.map (CommRingCat.ofHom (awayMapLeft.comp (awayNegX 0))) ≫
        Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one'
    rw [← awayNeg01_comp_awayMapRight, ← awayNeg01_comp_awayMapLeft]
    change Spec.map (CommRingCat.ofHom awayMapRight ≫ CommRingCat.ofHom awayNeg01) ≫
        Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one' =
      Spec.map (CommRingCat.ofHom awayMapLeft ≫ CommRingCat.ofHom awayNeg01) ≫
        Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one'
    rw [Spec.map_comp_assoc, Spec.map_comp_assoc]
    have hL : Spec.map (CommRingCat.ofHom awayMapLeft) ≫ Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one' =
        Proj.awayι 𝒜 (X 0 * X 1) (SetLike.mul_mem_graded (X_mem_one 0) (X_mem_one 1)) (by decide) :=
      Proj.SpecMap_awayMap_awayι 𝒜 (X_mem_one 0) zero_lt_one' (X_mem_one 1) rfl
    have hR : Spec.map (CommRingCat.ofHom awayMapRight) ≫ Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one' =
        Proj.awayι 𝒜 (X 0 * X 1) (SetLike.mul_mem_graded (X_mem_one 0) (X_mem_one 1)) (by decide) :=
      Proj.SpecMap_awayMap_awayι 𝒜 (X_mem_one 1) zero_lt_one' (X_mem_one 0) (mul_comm (X 0 : R) (X 1))
    rw [hL, hR]
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact hdiag 0
  | ⟨0, _⟩, ⟨1, _⟩ => exact h01
  | ⟨1, _⟩, ⟨0, _⟩ => exact h10
  | ⟨1, _⟩, ⟨1, _⟩ => exact hdiag 1

private lemma invChart_glue (i j : p1Cover.openCover.I₀) :
    Limits.pullback.fst (p1Cover.openCover.f i) (p1Cover.openCover.f j) ≫ invChart i =
    Limits.pullback.snd (p1Cover.openCover.f i) (p1Cover.openCover.f j) ≫ invChart j :=
  invChart_glue_fin i j

/-- Glued involution `ℙ¹_ℂ ⟶ ℙ¹_ℂ` (`z ↦ -z` on chart 1, `w ↦ -w` on chart 0). -/
private noncomputable def invGlued : OverCMor sP1 sP1 :=
  ⟨p1Cover.openCover.glueMorphisms (fun i => invChart i) invChart_glue,
    p1Cover.openCover.hom_ext _ _ fun i => by
      let i' : Fin 2 := i
      have hi := p1Cover.openCover.ι_glueMorphisms (fun i => invChart i) invChart_glue i
      rw [← Category.assoc, hi]
      have hL : (Spec.map (CommRingCat.ofHom (awayNegX i')) ≫ Proj.awayι 𝒜 (X i') (X_mem_one i') zero_lt_one') ≫ sP1 =
          Spec.map (CommRingCat.ofHom
            ((awayNegX i').comp ((fromZeroRingHom 𝒜 (Submonoid.powers (X i' : R))).comp (algebraMap ℂ (𝒜 0))))) := by
        refine (Category.assoc _ _ _).trans ?_
        rw [awayι_comp_sP1]
        exact (Spec.map_comp _ _).symm
      have hR := awayι_comp_sP1 (X i') (X_mem_one i') zero_lt_one'
      exact hL.trans ((congrArg (fun φ => Spec.map (CommRingCat.ofHom φ)) (awayNegX_comp_fromZero i')).trans hR.symm)⟩

private lemma p1Cover_ι_comp_invGlued (i : Fin 2) :
    Proj.awayι 𝒜 (X i) (X_mem_one i) zero_lt_one' ≫ invGlued.1 = invChart i :=
  p1Cover.openCover.ι_glueMorphisms (fun i => invChart i) invChart_glue i

private lemma invGlued_comp_self : invGlued.1 ≫ invGlued.1 = 𝟙 P1 := by
  refine p1Cover.openCover.hom_ext _ _ fun i => ?_
  let i' : Fin 2 := i
  have hi := p1Cover_ι_comp_invGlued i'
  change Proj.awayι 𝒜 (X i') (X_mem_one i') zero_lt_one' ≫ invGlued.1 ≫ invGlued.1 =
    Proj.awayι 𝒜 (X i') (X_mem_one i') zero_lt_one' ≫ 𝟙 P1
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [hi]
  refine (Eq.trans ?_ (Category.comp_id _).symm)
  dsimp [invChart]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (Spec.map (CommRingCat.ofHom (awayNegX i')) ≫ ·) hi).trans ?_
  dsimp [invChart]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom ((awayNegX i').comp (awayNegX i'))) ≫
      Proj.awayι 𝒜 (X i') (X_mem_one i') zero_lt_one' = _
  rw [awayNegX_comp_self i', CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

private lemma invGlued_comp_piMor : invGlued.1 ≫ piMor.1 = piMor.1 := by
  refine p1Cover.openCover.hom_ext _ _ fun i => ?_
  let i' : Fin 2 := i
  have hinv := p1Cover_ι_comp_invGlued i'
  have hpi := p1Cover_ι_comp_piMor i'
  change Proj.awayι 𝒜 (X i') (X_mem_one i') zero_lt_one' ≫ invGlued.1 ≫ piMor.1 =
    Proj.awayι 𝒜 (X i') (X_mem_one i') zero_lt_one' ≫ piMor.1
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [hinv, hpi]
  dsimp [invChart, piChart]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (Spec.map (CommRingCat.ofHom (awayNegX i')) ≫ ·) hpi).trans ?_
  dsimp [piChart]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom ((awayNegX i').comp (awaySqX i'))) ≫
      Proj.awayι 𝒜 (X i') (X_mem_one i') zero_lt_one' = _
  rw [awayNegX_comp_awaySqX i']
  rfl

/-- The `ZMod 2`-action on `ℙ¹_ℂ` using the glued involution `invGlued`. -/
private noncomputable def z2ActionG : FinGroupAction (Multiplicative (ZMod 2)) sP1 where
  onElem g := if g = 1 then ⟨𝟙 P1, Category.id_comp sP1⟩ else invGlued
  onElem_one := by simp
  onElem_mul a b := by
    have ha : a = 1 ∨ a = Multiplicative.ofAdd (1 : ZMod 2) := by
      have h : Multiplicative.toAdd a = 0 ∨ Multiplicative.toAdd a = 1 := by
        generalize Multiplicative.toAdd a = x
        fin_cases x
        · left; rfl
        · right; rfl
      rcases h with h | h
      · left; exact Multiplicative.toAdd.injective h
      · right; exact Multiplicative.toAdd.injective h
    have hb : b = 1 ∨ b = Multiplicative.ofAdd (1 : ZMod 2) := by
      have h : Multiplicative.toAdd b = 0 ∨ Multiplicative.toAdd b = 1 := by
        generalize Multiplicative.toAdd b = x
        fin_cases x
        · left; rfl
        · right; rfl
      rcases h with h | h
      · left; exact Multiplicative.toAdd.injective h
      · right; exact Multiplicative.toAdd.injective h
    have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : Multiplicative (ZMod 2)) := fun h =>
      (by decide : (1 : ZMod 2) ≠ 0) (congrArg Multiplicative.toAdd h)
    have hsq : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 :=
      Multiplicative.toAdd.injective (by decide)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp
    · simp [hne]
    · simp [hne]
    · simp [hne, hsq, invGlued_comp_self]

private lemma z2ActionG_comp_piMor (a : Multiplicative (ZMod 2)) :
    (z2ActionG.onElem a).1 ≫ piMor.1 = piMor.1 := by
  by_cases ha : a = 1
  · change (if a = 1 then (⟨𝟙 P1, Category.id_comp sP1⟩ : OverCMor sP1 sP1) else invGlued).1 ≫ piMor.1 = piMor.1
    simp only [ha, ↓reduceIte]
    exact Category.id_comp _
  · change (if a = 1 then (⟨𝟙 P1, Category.id_comp sP1⟩ : OverCMor sP1 sP1) else invGlued).1 ≫ piMor.1 = piMor.1
    simp only [ha, ↓reduceIte]
    exact invGlued_comp_piMor

/-! ### Section 3D: Categorical quotient property `IsCatQuotient z2ActionG piMor` -/

private lemma specMap_polySq_surjective :
    Function.Surjective (Spec.map (CommRingCat.ofHom polySq)).base := by
  intro p
  by_cases hp : p.asIdeal = ⊥
  · refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
    apply PrimeSpectrum.ext
    ext q
    change polySq q ∈ (⊥ : Ideal (Polynomial ℂ)) ↔ q ∈ p.asIdeal
    rw [hp, Ideal.mem_bot, Ideal.mem_bot]
    exact ⟨fun h => polySq_injective (by simpa using h), fun h => by simp [h]⟩
  · have hprin : p.asIdeal.IsPrincipal := inferInstance
    obtain ⟨f, hf⟩ := hprin.principal
    have hf0 : f ≠ 0 := by
      intro h0
      apply hp
      rw [hf, h0, Submodule.span_zero_singleton]
    have hdeg_pos : 0 < f.degree := by
      by_contra h
      push Not at h
      have hfu : IsUnit f := by
        have hfc : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_degree_le_zero h
        have hc0 : f.coeff 0 ≠ 0 := fun hc => hf0 (by rw [hfc, hc, map_zero])
        rw [hfc]
        exact (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C
      exact p.isPrime.ne_top (by
        rw [hf, Ideal.span_singleton_eq_top]
        exact hfu)
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root f (ne_of_gt hdeg_pos)
    have hfc : f.eval c = 0 := hc
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
    have hmax : (Ideal.span {Polynomial.X - Polynomial.C w} : Ideal (Polynomial ℂ)).IsPrime := by
      have hirr : Irreducible (Polynomial.X - Polynomial.C w) := Polynomial.irreducible_X_sub_C w
      exact (Ideal.span_singleton_prime hirr.ne_zero).mpr hirr.prime
    have hmem_eval : ∀ (a : ℂ) (r : Polynomial ℂ),
        r ∈ Ideal.span {Polynomial.X - Polynomial.C a} ↔ r.eval a = 0 := fun a r => by
      rw [Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    have hpeq : p.asIdeal = Ideal.span {Polynomial.X - Polynomial.C c} := by
      have hle : Ideal.span {Polynomial.X - Polynomial.C c} ≤ p.asIdeal := by
        have hspan_le : p.asIdeal ≤ Ideal.span {Polynomial.X - Polynomial.C c} := by
          rw [hf, Ideal.span_singleton_le_iff_mem, hmem_eval]
          exact hfc
        have hmax_p : p.asIdeal.IsMaximal := by
          have hprime : Prime f := by
            rw [← Ideal.span_singleton_prime hf0, show Ideal.span {f} = p.asIdeal from hf.symm]
            exact p.isPrime
          rw [hf]
          exact PrincipalIdealRing.isMaximal_of_irreducible hprime.irreducible
        exact hmax_p.eq_of_le (by
          exact ((Ideal.span_singleton_prime (Polynomial.X_sub_C_ne_zero w |> fun _ => Polynomial.X_sub_C_ne_zero c)).mpr
            (Polynomial.irreducible_X_sub_C c).prime).ne_top) hspan_le |>.ge
      have hspan_le : p.asIdeal ≤ Ideal.span {Polynomial.X - Polynomial.C c} := by
        rw [hf, Ideal.span_singleton_le_iff_mem, hmem_eval]
        exact hfc
      exact le_antisymm hspan_le hle
    refine ⟨⟨Ideal.span {Polynomial.X - Polynomial.C w}, hmax⟩, ?_⟩
    apply PrimeSpectrum.ext
    ext r
    change polySq r ∈ Ideal.span {Polynomial.X - Polynomial.C w} ↔ r ∈ p.asIdeal
    rw [hpeq, hmem_eval, hmem_eval]
    have heval : (polySq r).eval w = r.eval (w ^ 2) := by
      induction r using Polynomial.induction_on' with
      | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
      | monomial n a => simp [polySq, Polynomial.eval_monomial]
    rw [heval, hw]

private lemma awaySqX_injective (i : Fin 2) : Function.Injective (awaySqX i) := by
  fin_cases i
  · exact away0EquivPoly.symm.injective.comp (polySq_injective.comp away0EquivPoly.injective)
  · exact away1EquivPoly.symm.injective.comp (polySq_injective.comp away1EquivPoly.injective)

private lemma awaySqX_surjective_on_Spec (i : Fin 2) :
    Function.Surjective (Spec.map (CommRingCat.ofHom (awaySqX i))).base := by
  have h0 : Function.Surjective (Spec.map (CommRingCat.ofHom (awaySqX 0))).base := by
    let e : Away 𝒜 (X 0) ≃+* Polynomial ℂ := away0EquivPoly
    have hcomp : awaySqX 0 = e.symm.toRingHom.comp (polySq.comp e.toRingHom) := rfl
    rw [hcomp]
    intro p
    obtain ⟨q, hq⟩ := specMap_polySq_surjective (PrimeSpectrum.comap e.symm.toRingHom p)
    refine ⟨PrimeSpectrum.comap e.toRingHom q, ?_⟩
    apply PrimeSpectrum.ext
    ext x
    have hx := congrArg (fun r : PrimeSpectrum (Polynomial ℂ) => e x ∈ r.asIdeal) hq
    have hx' : polySq (e x) ∈ q.asIdeal ↔ e.symm (e x) ∈ p.asIdeal := by
      have hL : (e x ∈ ((Spec.map (CommRingCat.ofHom polySq)).base q).asIdeal) ↔ polySq (e x) ∈ q.asIdeal := Iff.rfl
      have hR : (e x ∈ (PrimeSpectrum.comap e.symm.toRingHom p).asIdeal) ↔ e.symm (e x) ∈ p.asIdeal := Iff.rfl
      exact hL.symm.trans ((iff_of_eq hx).trans hR)
    rw [RingEquiv.symm_apply_apply] at hx'
    refine (?_ : _ ↔ polySq (e x) ∈ q.asIdeal).trans hx'
    change e (e.symm (polySq (e x))) ∈ q.asIdeal ↔ polySq (e x) ∈ q.asIdeal
    rw [RingEquiv.apply_symm_apply]
  have h1 : Function.Surjective (Spec.map (CommRingCat.ofHom (awaySqX 1))).base := by
    let e : Away 𝒜 (X 1) ≃+* Polynomial ℂ := away1EquivPoly
    have hcomp : awaySqX 1 = e.symm.toRingHom.comp (polySq.comp e.toRingHom) := rfl
    rw [hcomp]
    intro p
    obtain ⟨q, hq⟩ := specMap_polySq_surjective (PrimeSpectrum.comap e.symm.toRingHom p)
    refine ⟨PrimeSpectrum.comap e.toRingHom q, ?_⟩
    apply PrimeSpectrum.ext
    ext x
    have hx := congrArg (fun r : PrimeSpectrum (Polynomial ℂ) => e x ∈ r.asIdeal) hq
    have hx' : polySq (e x) ∈ q.asIdeal ↔ e.symm (e x) ∈ p.asIdeal := by
      have hL : (e x ∈ ((Spec.map (CommRingCat.ofHom polySq)).base q).asIdeal) ↔ polySq (e x) ∈ q.asIdeal := Iff.rfl
      have hR : (e x ∈ (PrimeSpectrum.comap e.symm.toRingHom p).asIdeal) ↔ e.symm (e x) ∈ p.asIdeal := Iff.rfl
      exact hL.symm.trans ((iff_of_eq hx).trans hR)
    rw [RingEquiv.symm_apply_apply] at hx'
    refine (?_ : _ ↔ polySq (e x) ∈ q.asIdeal).trans hx'
    change e (e.symm (polySq (e x))) ∈ q.asIdeal ↔ polySq (e x) ∈ q.asIdeal
    rw [RingEquiv.apply_symm_apply]
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1

private lemma piMor_surjective : Function.Surjective piMor.1.base := by
  intro q
  obtain ⟨i, y, hy⟩ := p1Cover.openCover.exists_eq q
  let i' : Fin 2 := i
  obtain ⟨x, hx⟩ := awaySqX_surjective_on_Spec i' y
  refine ⟨(Proj.awayι 𝒜 (X i') (X_mem_one i') zero_lt_one').base x, ?_⟩
  have hpi := p1Cover_ι_comp_piMor i'
  change (Proj.awayι 𝒜 (X i') (X_mem_one i') zero_lt_one' ≫ piMor.1).base x = q
  rw [hpi]
  dsimp [piChart]
  change (Proj.awayι 𝒜 (X i') (X_mem_one i') zero_lt_one').base
      ((Spec.map (CommRingCat.ofHom (awaySqX i'))).base x) = q
  rw [hx]
  exact hy

/-- Every open subset of `Spec ℂ[T]` is a principal basic open `D(f)` (since `ℂ[T]` is a PID). -/
private lemma spec_poly_open_eq_basicOpen (U : Set (PrimeSpectrum (Polynomial ℂ))) (hU : IsOpen U) :
    ∃ f : Polynomial ℂ, U = (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum (Polynomial ℂ))) := by
  have hclosed : IsClosed Uᶜ := hU.isClosed_compl
  obtain ⟨S, hS⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hclosed
  have hprin : S.IsPrincipal := inferInstance
  obtain ⟨f, hf⟩ := hprin.principal
  refine ⟨f, ?_⟩
  ext p
  change p ∈ U ↔ f ∉ p.asIdeal
  rw [← not_iff_not, not_not, ← Set.mem_compl_iff, hS, PrimeSpectrum.mem_zeroLocus]
  change S ≤ p.asIdeal ↔ f ∈ p.asIdeal
  rw [hf, Ideal.span_singleton_le_iff_mem]

/-- If `D(f) ⊆ Spec ℂ[T]` is `polyNeg`-invariant, then `D(f) = D(f * polyNeg f)`. -/
private lemma basicOpen_eq_mul_polyNeg {f : Polynomial ℂ}
    (hinv : ∀ p : PrimeSpectrum (Polynomial ℂ),
      p ∈ PrimeSpectrum.basicOpen f ↔ PrimeSpectrum.comap polyNeg p ∈ PrimeSpectrum.basicOpen f) :
    PrimeSpectrum.basicOpen f = PrimeSpectrum.basicOpen (f * polyNeg f) := by
  ext p
  change f ∉ p.asIdeal ↔ f * polyNeg f ∉ p.asIdeal
  constructor
  · intro hf
    have hneg : polyNeg f ∉ p.asIdeal := (hinv p).mp hf
    exact fun hmul => (p.isPrime.mem_or_mem hmul).elim hf hneg
  · intro hmul
    exact fun hf => hmul (p.asIdeal.mul_mem_right _ hf)

/-- Preimage of `D(g)` under `Spec.map polySq` is `D(polySq g)`. -/
private lemma comap_polySq_preimage_basicOpen (g : Polynomial ℂ) :
    (Spec.map (CommRingCat.ofHom polySq)).base ⁻¹'
      (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum (Polynomial ℂ))) =
    (PrimeSpectrum.basicOpen (polySq g) : Set (PrimeSpectrum (Polynomial ℂ))) := by
  ext p
  change g ∉ (PrimeSpectrum.comap polySq p).asIdeal ↔ polySq g ∉ p.asIdeal
  rfl

/-- On `Spec ℂ[T]`, any two morphisms `Spec (Localization.Away g) ⟶ Spec S` agreeing after
precomposition with `Spec.map (polySqAway g)` are equal. -/
private lemma specMap_polySqAway_epi {g : Polynomial ℂ} {S : CommRingCat.{0}}
    {α β : Spec (.of (Localization.Away g)) ⟶ Spec S}
    (h : Spec.map (CommRingCat.ofHom (polySqAway g)) ≫ α =
         Spec.map (CommRingCat.ofHom (polySqAway g)) ≫ β) :
    α = β := by
  obtain ⟨α', rfl⟩ := Spec.map_surjective α
  obtain ⟨β', rfl⟩ := Spec.map_surjective β
  rw [← Spec.map_comp, ← Spec.map_comp] at h
  have hring := Spec.map_injective h
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro s
  exact polySqAway_injective g (congrArg (fun φ : S ⟶ _ => φ.hom s) hring)

/-- Any `polyNegAway`-invariant morphism `Spec (Localization.Away (polySq g)) ⟶ Spec S`
factors uniquely through `Spec.map (polySqAway g)`. -/
private lemma existsUnique_factor_polySqAway {g : Polynomial ℂ} {S : CommRingCat.{0}}
    (φ : Spec (.of (Localization.Away (polySq g))) ⟶ Spec S)
    (hinv : Spec.map (CommRingCat.ofHom (polyNegAway (polyNeg_polySq g))) ≫ φ = φ) :
    ∃! ψ : Spec (.of (Localization.Away g)) ⟶ Spec S,
      Spec.map (CommRingCat.ofHom (polySqAway g)) ≫ ψ = φ := by
  obtain ⟨φ', rfl⟩ := Spec.map_surjective φ
  rw [← Spec.map_comp] at hinv
  have hring := Spec.map_injective hinv
  have hpt : ∀ s : S, ∃! y : Localization.Away g, polySqAway g y = φ'.hom s := by
    intro s
    have hs : polyNegAway (polyNeg_polySq g) (φ'.hom s) = φ'.hom s :=
      congrArg (fun f : S ⟶ _ => f.hom s) hring
    obtain ⟨y, hy⟩ := exists_polySqAway_eq_of_polyNegAway_eq (φ'.hom s) hs
    exact ⟨y, hy, fun y' hy' => polySqAway_injective g (hy'.trans hy.symm)⟩
  let ψhom : S →+* Localization.Away g :=
    { toFun := fun s => (hpt s).choose
      map_one' := (hpt 1).choose_spec.2 1 (by simp) |>.symm
      map_mul' := fun a b => (hpt (a * b)).choose_spec.2 ((hpt a).choose * (hpt b).choose) (by
        change polySqAway g ((hpt a).choose * (hpt b).choose) = φ'.hom (a * b)
        rw [map_mul, (hpt a).choose_spec.1, (hpt b).choose_spec.1, map_mul]) |>.symm
      map_zero' := (hpt 0).choose_spec.2 0 (by simp) |>.symm
      map_add' := fun a b => (hpt (a + b)).choose_spec.2 ((hpt a).choose + (hpt b).choose) (by
        change polySqAway g ((hpt a).choose + (hpt b).choose) = φ'.hom (a + b)
        rw [map_add, (hpt a).choose_spec.1, (hpt b).choose_spec.1, map_add]) |>.symm }
  refine ⟨Spec.map (CommRingCat.ofHom ψhom), ?_, ?_⟩
  · dsimp only
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    exact (hpt s).choose_spec.1
  · intro ψ hψ
    exact specMap_polySqAway_epi (hψ.trans (by
      rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro s
      exact ((hpt s).choose_spec.1).symm))

/-- The chart isomorphism `Spec ℂ[T] ≅ Spec (Away 𝒜 (X i))` composed with `awayι (X i)`. -/
private noncomputable def polyChart : (i : Fin 2) → (Spec (.of (Polynomial ℂ)) ⟶ P1)
  | 0 => Spec.map (CommRingCat.ofHom away0EquivPoly.toRingHom) ≫ Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one'
  | 1 => Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom) ≫ Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one'

private lemma polyChart_comp_piMor_zero :
    polyChart 0 ≫ piMor.1 = Spec.map (CommRingCat.ofHom polySq) ≫ polyChart 0 := by
  dsimp [polyChart]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (Spec.map (CommRingCat.ofHom away0EquivPoly.toRingHom) ≫ ·)
    (p1Cover_ι_comp_piMor 0)).trans ?_
  dsimp [piChart]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (?_ : _ = _).trans (Category.assoc _ _ _)
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext; intro x
  change away0EquivPoly (awaySqX 0 x) = polySq (away0EquivPoly x)
  simp [awaySqX]

private lemma polyChart_comp_piMor_one :
    polyChart 1 ≫ piMor.1 = Spec.map (CommRingCat.ofHom polySq) ≫ polyChart 1 := by
  dsimp [polyChart]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom) ≫ ·)
    (p1Cover_ι_comp_piMor 1)).trans ?_
  dsimp [piChart]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (?_ : _ = _).trans (Category.assoc _ _ _)
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext; intro x
  change away1EquivPoly (awaySqX 1 x) = polySq (away1EquivPoly x)
  simp [awaySqX]

private lemma polyChart_comp_piMor (i : Fin 2) :
    polyChart i ≫ piMor.1 = Spec.map (CommRingCat.ofHom polySq) ≫ polyChart i := by
  match i with
  | ⟨0, _⟩ => exact polyChart_comp_piMor_zero
  | ⟨1, _⟩ => exact polyChart_comp_piMor_one

private lemma polyChart_comp_invGlued_zero :
    polyChart 0 ≫ invGlued.1 = Spec.map (CommRingCat.ofHom polyNeg) ≫ polyChart 0 := by
  dsimp [polyChart]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (Spec.map (CommRingCat.ofHom away0EquivPoly.toRingHom) ≫ ·)
    (p1Cover_ι_comp_invGlued 0)).trans ?_
  dsimp [invChart]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (?_ : _ = _).trans (Category.assoc _ _ _)
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext; intro x
  change away0EquivPoly (awayNegX 0 x) = polyNeg (away0EquivPoly x)
  simp [awayNegX]

private lemma polyChart_comp_invGlued_one :
    polyChart 1 ≫ invGlued.1 = Spec.map (CommRingCat.ofHom polyNeg) ≫ polyChart 1 := by
  dsimp [polyChart]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom) ≫ ·)
    (p1Cover_ι_comp_invGlued 1)).trans ?_
  dsimp [invChart]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (?_ : _ = _).trans (Category.assoc _ _ _)
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext; intro x
  change away1EquivPoly (awayNegX 1 x) = polyNeg (away1EquivPoly x)
  simp [awayNegX]

private lemma polyChart_comp_invGlued (i : Fin 2) :
    polyChart i ≫ invGlued.1 = Spec.map (CommRingCat.ofHom polyNeg) ≫ polyChart i := by
  match i with
  | ⟨0, _⟩ => exact polyChart_comp_invGlued_zero
  | ⟨1, _⟩ => exact polyChart_comp_invGlued_one

private lemma polyChart_isOpenImmersion (i : Fin 2) : IsOpenImmersion (polyChart i) := by
  match i with
  | ⟨0, _⟩ =>
    change IsOpenImmersion (Spec.map (CommRingCat.ofHom away0EquivPoly.toRingHom) ≫
      Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one')
    haveI : IsIso (Spec.map (CommRingCat.ofHom away0EquivPoly.toRingHom)) :=
      inferInstanceAs (IsIso (Spec.map (away0EquivPoly.toCommRingCatIso).hom))
    infer_instance
  | ⟨1, _⟩ =>
    change IsOpenImmersion (Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom) ≫
      Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one')
    haveI : IsIso (Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom)) :=
      inferInstanceAs (IsIso (Spec.map (away1EquivPoly.toCommRingCatIso).hom))
    infer_instance

/-- The open immersion `Spec (Localization.Away g) ⟶ Spec ℂ[T]`. -/
private noncomputable def polyAwayι (g : Polynomial ℂ) :
    Spec (.of (Localization.Away g)) ⟶ Spec (.of (Polynomial ℂ)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (Polynomial ℂ) (Localization.Away g)))

private lemma polyAwayι_isOpenImmersion (g : Polynomial ℂ) : IsOpenImmersion (polyAwayι g) :=
  IsOpenImmersion.of_isLocalization g

private lemma polySqAway_comp_polyAwayι (g : Polynomial ℂ) :
    Spec.map (CommRingCat.ofHom (polySqAway g)) ≫ polyAwayι g =
      polyAwayι (polySq g) ≫ Spec.map (CommRingCat.ofHom polySq) := by
  dsimp [polyAwayι]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  simp [polySqAway]

private lemma polyNegAway_comp_polyAwayι {f : Polynomial ℂ} (hf : polyNeg f = f) :
    Spec.map (CommRingCat.ofHom (polyNegAway hf)) ≫ polyAwayι f =
      polyAwayι f ≫ Spec.map (CommRingCat.ofHom polyNeg) := by
  dsimp [polyAwayι]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  simp [polyNegAway]

private lemma polySqAway_surjective_on_Spec (g : Polynomial ℂ) :
    Function.Surjective (Spec.map (CommRingCat.ofHom (polySqAway g))).base := by
  intro p
  have hr : Set.range (polyAwayι g).base = (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum (Polynomial ℂ))) :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away g) g
  have hp_img : (polyAwayι g).base p ∈ (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum (Polynomial ℂ))) :=
    hr ▸ ⟨p, rfl⟩
  obtain ⟨y, hy⟩ := specMap_polySq_surjective ((polyAwayι g).base p)
  have hy_mem : y ∈ (PrimeSpectrum.basicOpen (polySq g) : Set (PrimeSpectrum (Polynomial ℂ))) := by
    change polySq g ∉ y.asIdeal
    have hy' : g ∉ ((Spec.map (CommRingCat.ofHom polySq)).base y).asIdeal := by
      rw [hy]; exact hp_img
    exact hy'
  have hr2 : Set.range (polyAwayι (polySq g)).base =
      (PrimeSpectrum.basicOpen (polySq g) : Set (PrimeSpectrum (Polynomial ℂ))) :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away (polySq g)) (polySq g)
  obtain ⟨x', hx'⟩ := hr2.symm ▸ hy_mem
  refine ⟨x', ?_⟩
  apply (polyAwayι_isOpenImmersion g).base_open.injective
  have hc := congrArg (fun k : Spec (.of (Localization.Away (polySq g))) ⟶ Spec (.of (Polynomial ℂ)) => k.base x')
    (polySqAway_comp_polyAwayι g)
  change (polyAwayι g).base ((Spec.map (CommRingCat.ofHom (polySqAway g))).base x') =
    (Spec.map (CommRingCat.ofHom polySq)).base ((polyAwayι (polySq g)).base x') at hc
  change (polyAwayι g).base ((Spec.map (CommRingCat.ofHom (polySqAway g))).base x') =
    (polyAwayι g).base p
  rw [hc, hx', hy]

/-- Universal epimorphism property: two morphisms `Spec (Localization.Away g) ⟶ Z` (for ANY scheme `Z`)
agree if they agree after precomposition with `Spec.map (polySqAway g)`. -/
private lemma specPolyAway_epi {Z : Scheme.{0}} {g : Polynomial ℂ}
    {α β : Spec (.of (Localization.Away g)) ⟶ Z}
    (h : Spec.map (CommRingCat.ofHom (polySqAway g)) ≫ α =
         Spec.map (CommRingCat.ofHom (polySqAway g)) ≫ β) :
    α = β := by
  have hbase : ∀ x, α.base x = β.base x := by
    intro x
    obtain ⟨x', rfl⟩ := polySqAway_surjective_on_Spec g x
    exact congrArg (fun φ : _ ⟶ Z => φ.base x') h
  -- For each x ∈ D(g), pick an affine open V ⊆ Z containing α(x) = β(x) and a basic open D(h) ⊆ α⁻¹(V) ∩ β⁻¹(V).
  have hloc : ∀ x : Spec (.of (Localization.Away g)),
      ∃ (g' : Polynomial ℂ) (V : Z.Opens) (_ : IsAffineOpen V),
        (polyAwayι g).base x ∈ (PrimeSpectrum.basicOpen g' : Set (PrimeSpectrum (Polynomial ℂ))) ∧
        (PrimeSpectrum.basicOpen g' : Set (PrimeSpectrum (Polynomial ℂ))) ≤
          (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum (Polynomial ℂ))) ∧
        (∀ y : Spec (.of (Localization.Away g)),
          (polyAwayι g).base y ∈ (PrimeSpectrum.basicOpen g' : Set (PrimeSpectrum (Polynomial ℂ))) →
            α.base y ∈ V ∧ β.base y ∈ V) := by
    intro x
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, _⟩ := (Scheme.isBasis_affineOpens Z).exists_subset_of_mem_open
      (Set.mem_univ (α.base x)) isOpen_univ
    let V' : Z.Opens := V
    have hU : IsOpen ((polyAwayι g).base '' (α.base ⁻¹' (V' : Set Z))) :=
      (polyAwayι_isOpenImmersion g).base_open.isOpenMap _ (V'.isOpen.preimage α.continuous)
    obtain ⟨g', hg'⟩ := spec_poly_open_eq_basicOpen _ hU
    refine ⟨g', V', hV, ?_, ?_, ?_⟩
    · rw [← hg']; exact ⟨x, hxV, rfl⟩
    · rw [← hg']
      rintro _ ⟨y, _, rfl⟩
      have hr : Set.range (polyAwayι g).base = (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum (Polynomial ℂ))) :=
        PrimeSpectrum.localization_away_comap_range (Localization.Away g) g
      exact hr ▸ ⟨y, rfl⟩
    · intro y hy
      rw [← hg'] at hy
      rcases hy with ⟨y', hy', hy'eq⟩
      have : y' = y := (polyAwayι_isOpenImmersion g).base_open.injective hy'eq
      subst this
      exact ⟨hy', by rw [← hbase y']; exact hy'⟩
  -- For each x, show α and β agree after restricting to Spec (Localization.Away g') ⟶ Spec (Localization.Away g)
  have hres : ∀ (x : Spec (.of (Localization.Away g))),
      let g' := (hloc x).choose
      have hg'le : (PrimeSpectrum.basicOpen g' : Set (PrimeSpectrum (Polynomial ℂ))) ≤
          (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum (Polynomial ℂ))) :=
        (hloc x).choose_spec.choose_spec.choose_spec.2.1
      ∃ (ι : Spec (.of (Localization.Away g')) ⟶ Spec (.of (Localization.Away g))),
        ι ≫ polyAwayι g = polyAwayι g' ∧ ι ≫ α = ι ≫ β := by
    intro x
    let g' := (hloc x).choose
    let V := (hloc x).choose_spec.choose
    have hV : IsAffineOpen V := (hloc x).choose_spec.choose_spec.choose
    have hg'x := (hloc x).choose_spec.choose_spec.choose_spec.1
    have hg'le := (hloc x).choose_spec.choose_spec.choose_spec.2.1
    have hmaps := (hloc x).choose_spec.choose_spec.choose_spec.2.2
    -- Construct ι : Spec (Localization.Away g') ⟶ Spec (Localization.Away g) since D(g') ≤ D(g)
    have hunit : IsUnit (algebraMap (Polynomial ℂ) (Localization.Away g') g) := by
      have hrad : g' ∈ Ideal.radical (Ideal.span {g}) := by
        have hsub : PrimeSpectrum.zeroLocus ((Ideal.span {g} : Ideal (Polynomial ℂ)) : Set (Polynomial ℂ)) ⊆
            PrimeSpectrum.zeroLocus ((Ideal.span {g'} : Ideal (Polynomial ℂ)) : Set (Polynomial ℂ)) := by
          intro p hp
          intro q hq
          rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hq
          rcases hq with ⟨r, rfl⟩
          apply p.asIdeal.mul_mem_right r
          by_contra hng'
          have : p ∈ (PrimeSpectrum.basicOpen g : Set _) := hg'le hng'
          exact this (hp (Ideal.subset_span (Set.mem_singleton g)))
        rw [PrimeSpectrum.zeroLocus_subset_zeroLocus_iff] at hsub
        exact hsub (Ideal.subset_span (Set.mem_singleton g'))
      rcases hrad with ⟨k, hk⟩
      rw [Ideal.mem_span_singleton] at hk
      rcases hk with ⟨r, hr⟩
      have hu : IsUnit (algebraMap (Polynomial ℂ) (Localization.Away g') (g' ^ k)) :=
        IsLocalization.map_units _ (⟨g' ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers g')
      rw [hr, map_mul] at hu
      exact isUnit_of_mul_isUnit_left hu
    let liftHom : Localization.Away g →+* Localization.Away g' :=
      IsLocalization.lift (M := Submonoid.powers g)
        (g := algebraMap (Polynomial ℂ) (Localization.Away g'))
        (fun s => by rcases s.2 with ⟨k, hk⟩; rw [← hk, map_pow]; exact hunit.pow k)
    let ι : Spec (.of (Localization.Away g')) ⟶ Spec (.of (Localization.Away g)) :=
      Spec.map (CommRingCat.ofHom liftHom)
    have hι : ι ≫ polyAwayι g = polyAwayι g' := by
      dsimp [ι, polyAwayι]
      rw [← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro p
      simp [liftHom]
    -- Lift polySqAway g' compatibility
    have hsq_unit : IsUnit (algebraMap (Polynomial ℂ) (Localization.Away (polySq g')) (polySq g)) := by
      have hrad : g' ∈ Ideal.radical (Ideal.span {g}) := by
        have hsub : PrimeSpectrum.zeroLocus ((Ideal.span {g} : Ideal (Polynomial ℂ)) : Set (Polynomial ℂ)) ⊆
            PrimeSpectrum.zeroLocus ((Ideal.span {g'} : Ideal (Polynomial ℂ)) : Set (Polynomial ℂ)) := by
          intro p hp
          intro q hq
          rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hq
          rcases hq with ⟨r, rfl⟩
          apply p.asIdeal.mul_mem_right r
          by_contra hng'
          exact hg'le hng' (hp (Ideal.subset_span (Set.mem_singleton g)))
        rw [PrimeSpectrum.zeroLocus_subset_zeroLocus_iff] at hsub
        exact hsub (Ideal.subset_span (Set.mem_singleton g'))
      rcases hrad with ⟨k, hk⟩
      rw [Ideal.mem_span_singleton] at hk
      rcases hk with ⟨r, hr⟩
      have hu : IsUnit (algebraMap (Polynomial ℂ) (Localization.Away (polySq g')) (polySq g' ^ k)) :=
        IsLocalization.map_units _ (⟨polySq g' ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers (polySq g'))
      rw [← map_pow, hr, map_mul, map_mul] at hu
      exact isUnit_of_mul_isUnit_left hu
    let sqLift : Localization.Away (polySq g) →+* Localization.Away (polySq g') :=
      IsLocalization.lift (M := Submonoid.powers (polySq g))
        (g := algebraMap (Polynomial ℂ) (Localization.Away (polySq g')))
        (fun s => by rcases s.2 with ⟨k, hk⟩; rw [← hk, map_pow]; exact hsq_unit.pow k)
    let ιSq : Spec (.of (Localization.Away (polySq g'))) ⟶ Spec (.of (Localization.Away (polySq g))) :=
      Spec.map (CommRingCat.ofHom sqLift)
    have hcomm : Spec.map (CommRingCat.ofHom (polySqAway g')) ≫ ι =
        ιSq ≫ Spec.map (CommRingCat.ofHom (polySqAway g)) := by
      dsimp [ι, ιSq]
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext
      apply IsLocalization.ringHom_ext (Submonoid.powers g)
      apply RingHom.ext; intro p
      simp [liftHom, sqLift, polySqAway]
    have hsq_eq : Spec.map (CommRingCat.ofHom (polySqAway g')) ≫ (ι ≫ α) =
        Spec.map (CommRingCat.ofHom (polySqAway g')) ≫ (ι ≫ β) := by
      rw [← Category.assoc, hcomm, Category.assoc, h, ← Category.assoc, ← hcomm, Category.assoc]
    have hmaps_α : ∀ y : Spec (.of (Localization.Away g')), (ι ≫ α).base y ∈ V := fun y => by
      have hy : (polyAwayι g).base (ι.base y) ∈ (PrimeSpectrum.basicOpen g' : Set (PrimeSpectrum (Polynomial ℂ))) := by
        have hc := congrArg (fun k : Spec (.of (Localization.Away g')) ⟶ Spec (.of (Polynomial ℂ)) => k.base y) hι
        change (polyAwayι g).base (ι.base y) = (polyAwayι g').base y at hc
        rw [hc]
        exact (PrimeSpectrum.localization_away_comap_range (Localization.Away g') g') ▸ ⟨y, rfl⟩
      exact (hmaps (ι.base y) hy).1
    have hmaps_β : ∀ y : Spec (.of (Localization.Away g')), (ι ≫ β).base y ∈ V := fun y => by
      have hy : (polyAwayι g).base (ι.base y) ∈ (PrimeSpectrum.basicOpen g' : Set (PrimeSpectrum (Polynomial ℂ))) := by
        have hc := congrArg (fun k : Spec (.of (Localization.Away g')) ⟶ Spec (.of (Polynomial ℂ)) => k.base y) hι
        change (polyAwayι g).base (ι.base y) = (polyAwayι g').base y at hc
        rw [hc]
        exact (PrimeSpectrum.localization_away_comap_range (Localization.Away g') g') ▸ ⟨y, rfl⟩
      exact (hmaps (ι.base y) hy).2
    let αV : Spec (.of (Localization.Away g')) ⟶ V.toScheme :=
      IsOpenImmersion.lift V.ι (ι ≫ α) (by rintro _ ⟨y, rfl⟩; simpa [Scheme.Opens.range_ι] using hmaps_α y)
    let βV : Spec (.of (Localization.Away g')) ⟶ V.toScheme :=
      IsOpenImmersion.lift V.ι (ι ≫ β) (by rintro _ ⟨y, rfl⟩; simpa [Scheme.Opens.range_ι] using hmaps_β y)
    have hαV : αV ≫ V.ι = ι ≫ α := IsOpenImmersion.lift_fac _ _ _
    have hβV : βV ≫ V.ι = ι ≫ β := IsOpenImmersion.lift_fac _ _ _
    have hsqV : Spec.map (CommRingCat.ofHom (polySqAway g')) ≫ (αV ≫ hV.isoSpec.hom) =
        Spec.map (CommRingCat.ofHom (polySqAway g')) ≫ (βV ≫ hV.isoSpec.hom) := by
      rw [← cancel_mono (hV.isoSpec.inv ≫ V.ι)]
      simpa [Category.assoc, hαV, hβV] using hsq_eq
    have hV_eq : αV ≫ hV.isoSpec.hom = βV ≫ hV.isoSpec.hom := specMap_polySqAway_epi hsqV
    have hαβ : ι ≫ α = ι ≫ β := by
      have h1 : αV ≫ hV.isoSpec.hom ≫ hV.isoSpec.inv ≫ V.ι =
          βV ≫ hV.isoSpec.hom ≫ hV.isoSpec.inv ≫ V.ι := by
        simpa [Category.assoc] using congrArg (· ≫ hV.isoSpec.inv ≫ V.ι) hV_eq
      simp only [Iso.hom_inv_id_assoc] at h1
      rw [hαV, hβV] at h1
      exact h1
    exact ⟨ι, hι, hαβ⟩
  -- Cover Spec (Localization.Away g) by the open immersions ι_x and conclude α = β!
  haveI : IsOpenImmersion (polyAwayι g) := polyAwayι_isOpenImmersion g
  let cov : (Spec (.of (Localization.Away g))).OpenCover :=
    Scheme.Cover.mkOfCovers
      (Spec (.of (Localization.Away g)))
      (fun x => Spec (.of (Localization.Away (hloc x).choose)))
      (fun x => (hres x).choose)
      (fun x => by
        let g' := (hloc x).choose
        have hg'x : (polyAwayι g).base x ∈ (PrimeSpectrum.basicOpen g' : Set (PrimeSpectrum (Polynomial ℂ))) :=
          (hloc x).choose_spec.choose_spec.choose_spec.1
        have hr : Set.range (polyAwayι g').base = (PrimeSpectrum.basicOpen g' : Set (PrimeSpectrum (Polynomial ℂ))) :=
          PrimeSpectrum.localization_away_comap_range (Localization.Away g') g'
        obtain ⟨y, hy⟩ := hr.symm ▸ hg'x
        refine ⟨x, y, ?_⟩
        apply (polyAwayι_isOpenImmersion g).base_open.injective
        have hc := congrArg (fun k : Spec (.of (Localization.Away g')) ⟶ Spec (.of (Polynomial ℂ)) => k.base y)
          (hres x).choose_spec.1
        change (polyAwayι g).base (((hres x).choose).base y) = (polyAwayι g').base y at hc
        change (polyAwayι g).base (((hres x).choose).base y) = (polyAwayι g).base x
        rw [hc, hy])
      (fun x => by
        haveI : IsOpenImmersion ((hres x).choose ≫ polyAwayι g) := by
          rw [(hres x).choose_spec.1]; exact polyAwayι_isOpenImmersion _
        exact IsOpenImmersion.of_comp _ (polyAwayι g))
  exact cov.hom_ext _ _ fun x => (hres (x : Spec (.of (Localization.Away g)))).choose_spec.2

/-- Any `piMor`-invariant morphism `φ : P1 ⟶ Z` (for ANY `Z : Scheme.{0}`) factors uniquely
through `piMor`. -/
private lemma piMor_isCatQuotient : IsCatQuotient z2ActionG piMor := by
  refine ⟨z2ActionG_comp_piMor, fun Z sZ φ hinv => ?_⟩
  have hinv_neg : invGlued.1 ≫ φ.1 = φ.1 := by
    have h := hinv (Multiplicative.ofAdd (1 : ZMod 2))
    have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : Multiplicative (ZMod 2)) := fun he =>
      (by decide : (1 : ZMod 2) ≠ 0) (congrArg Multiplicative.toAdd he)
    change (if Multiplicative.ofAdd (1 : ZMod 2) = 1 then
      (⟨𝟙 P1, Category.id_comp sP1⟩ : OverCMor sP1 sP1) else invGlued).1 ≫ φ.1 = φ.1 at h
    simpa [hne] using h
  -- First, uniqueness of ψ : P1 ⟶ Z' with piMor.1 ≫ ψ = φ.1 (for ANY scheme Z')
  have huniq_raw : ∀ (Z' : Scheme.{0}) (ψ₁ ψ₂ : P1 ⟶ Z'), piMor.1 ≫ ψ₁ = piMor.1 ≫ ψ₂ → ψ₁ = ψ₂ := by
    intro Z' ψ₁ ψ₂ h
    have hepi : ∀ i : Fin 2, polyChart i ≫ ψ₁ = polyChart i ≫ ψ₂ := fun i => by
      have : IsIso (polyAwayι 1) := by
        dsimp [polyAwayι]
        have : IsIso (CommRingCat.ofHom (algebraMap (Polynomial ℂ) (Localization.Away (1 : Polynomial ℂ)))) := by
          have hb : Function.Bijective (algebraMap (Polynomial ℂ) (Localization.Away (1 : Polynomial ℂ))) :=
            (IsLocalization.atOne (Polynomial ℂ) (Localization.Away (1 : Polynomial ℂ))).bijective
          exact (ConcreteCategory.isIso_iff_bijective _).mpr hb
        infer_instance
      rw [← cancel_epi (polyAwayι 1)]
      have hsq : Spec.map (CommRingCat.ofHom (polySqAway (1 : Polynomial ℂ))) ≫
          (polyAwayι 1 ≫ polyChart i ≫ ψ₁) =
          Spec.map (CommRingCat.ofHom (polySqAway (1 : Polynomial ℂ))) ≫
          (polyAwayι 1 ≫ polyChart i ≫ ψ₂) := by
        calc Spec.map (CommRingCat.ofHom (polySqAway 1)) ≫ polyAwayι 1 ≫ polyChart i ≫ ψ₁
            = (Spec.map (CommRingCat.ofHom (polySqAway 1)) ≫ polyAwayι 1) ≫ polyChart i ≫ ψ₁ := by
              simp only [Category.assoc]
          _ = polyAwayι (polySq 1) ≫ (Spec.map (CommRingCat.ofHom polySq) ≫ polyChart i) ≫ ψ₁ := by
              rw [polySqAway_comp_polyAwayι]; simp only [Category.assoc]
          _ = polyAwayι (polySq 1) ≫ polyChart i ≫ (piMor.1 ≫ ψ₁) := by
              rw [← polyChart_comp_piMor i]; simp only [Category.assoc]
          _ = polyAwayι (polySq 1) ≫ polyChart i ≫ (piMor.1 ≫ ψ₂) := by rw [h]
          _ = polyAwayι (polySq 1) ≫ (Spec.map (CommRingCat.ofHom polySq) ≫ polyChart i) ≫ ψ₂ := by
              rw [← polyChart_comp_piMor i]; simp only [Category.assoc]
          _ = (Spec.map (CommRingCat.ofHom (polySqAway 1)) ≫ polyAwayι 1) ≫ polyChart i ≫ ψ₂ := by
              rw [polySqAway_comp_polyAwayι]; simp only [Category.assoc]
          _ = Spec.map (CommRingCat.ofHom (polySqAway 1)) ≫ polyAwayι 1 ≫ polyChart i ≫ ψ₂ := by
              simp only [Category.assoc]
      exact specPolyAway_epi hsq
    refine p1Cover.openCover.hom_ext _ _ fun i => ?_
    let i' : Fin 2 := i
    have h0 : Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one' ≫ ψ₁ =
        Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one' ≫ ψ₂ := by
      have : IsIso (Spec.map (CommRingCat.ofHom away0EquivPoly.toRingHom)) :=
        inferInstanceAs (IsIso (Spec.map (away0EquivPoly.toCommRingCatIso).hom))
      exact (cancel_epi (Spec.map (CommRingCat.ofHom away0EquivPoly.toRingHom))).mp
        (by
          have hh := hepi 0
          change (Spec.map (CommRingCat.ofHom away0EquivPoly.toRingHom) ≫
            Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one') ≫ ψ₁ =
            (Spec.map (CommRingCat.ofHom away0EquivPoly.toRingHom) ≫
              Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one') ≫ ψ₂ at hh
          exact (Category.assoc _ _ ψ₁).symm.trans (hh.trans (Category.assoc _ _ ψ₂)))
    have h1 : Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one' ≫ ψ₁ =
        Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one' ≫ ψ₂ := by
      have : IsIso (Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom)) :=
        inferInstanceAs (IsIso (Spec.map (away1EquivPoly.toCommRingCatIso).hom))
      exact (cancel_epi (Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom))).mp
        (by
          have hh := hepi 1
          change (Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom) ≫
            Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one') ≫ ψ₁ =
            (Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom) ≫
              Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one') ≫ ψ₂ at hh
          exact (Category.assoc _ _ ψ₁).symm.trans (hh.trans (Category.assoc _ _ ψ₂)))
    change Proj.awayι 𝒜 (X i') (X_mem_one i') zero_lt_one' ≫ ψ₁ =
      Proj.awayι 𝒜 (X i') (X_mem_one i') zero_lt_one' ≫ ψ₂
    have hi : i' = 0 ∨ i' = 1 := by
      have := i'.isLt
      by_cases h : i'.val = 0
      · left; exact Fin.ext h
      · right; exact Fin.ext (by omega)
    rcases hi with h | h
    · rw [h]; exact h0
    · rw [h]; exact h1
  -- Existence: factor on each affine chart `Spec ℂ[T]`, then glue along `p1Cover`.
  have hfactor_chart : ∀ (i : Fin 2),
      ∃ ψ : Spec (.of (Polynomial ℂ)) ⟶ Z,
        Spec.map (CommRingCat.ofHom polySq) ≫ ψ = polyChart i ≫ φ.1 := by
    intro i
    let α : Spec (.of (Polynomial ℂ)) ⟶ Z := polyChart i ≫ φ.1
    have hα_inv : Spec.map (CommRingCat.ofHom polyNeg) ≫ α = α := by
      dsimp [α]
      rw [← Category.assoc, ← polyChart_comp_invGlued i, Category.assoc, hinv_neg]
    -- For each point y ∈ Spec ℂ[T], construct a polyNeg-invariant basic open D(polySq g)
    -- containing a preimage of y, mapping into an affine open V ⊆ Z.
    have hloc : ∀ y : Spec (.of (Polynomial ℂ)),
        ∃ (g : Polynomial ℂ) (V : Z.Opens) (_ : IsAffineOpen V),
          y ∈ (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum (Polynomial ℂ))) ∧
          ∀ x : Spec (.of (Polynomial ℂ)),
            x ∈ (PrimeSpectrum.basicOpen (polySq g) : Set (PrimeSpectrum (Polynomial ℂ))) →
              α.base x ∈ V := by
      intro y
      obtain ⟨x, hx⟩ := specMap_polySq_surjective y
      obtain ⟨_, ⟨V, hV, rfl⟩, hxV, _⟩ := (Scheme.isBasis_affineOpens Z).exists_subset_of_mem_open
        (Set.mem_univ (α.base x)) isOpen_univ
      let V' : Z.Opens := V
      obtain ⟨f, hf⟩ := spec_poly_open_eq_basicOpen (α.base ⁻¹' (V' : Set Z))
        (V'.isOpen.preimage α.continuous)
      have hf_inv : ∀ p : PrimeSpectrum (Polynomial ℂ),
          p ∈ PrimeSpectrum.basicOpen f ↔ PrimeSpectrum.comap polyNeg p ∈ PrimeSpectrum.basicOpen f := by
        intro p
        have hc := congrArg (fun k : Spec (.of (Polynomial ℂ)) ⟶ Z => k.base p) hα_inv
        change α.base (PrimeSpectrum.comap polyNeg p) = α.base p at hc
        change p ∈ (PrimeSpectrum.basicOpen f : Set _) ↔
          PrimeSpectrum.comap polyNeg p ∈ (PrimeSpectrum.basicOpen f : Set _)
        rw [← hf]
        change α.base p ∈ V' ↔ α.base (PrimeSpectrum.comap polyNeg p) ∈ V'
        rw [hc]
      have hfeq : (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum (Polynomial ℂ))) =
          (PrimeSpectrum.basicOpen (f * polyNeg f) : Set (PrimeSpectrum (Polynomial ℂ))) :=
        congrArg SetLike.coe (basicOpen_eq_mul_polyNeg hf_inv)
      obtain ⟨g, hg⟩ := exists_polySq_eq_mul_polyNeg f
      refine ⟨g, V', hV, ?_, ?_⟩
      · have hx_mem : (x : PrimeSpectrum (Polynomial ℂ)) ∈
            (PrimeSpectrum.basicOpen (polySq g) : Set (PrimeSpectrum (Polynomial ℂ))) := by
          rw [hg, ← hfeq, ← hf]; exact hxV
        have hy_mem : (y : PrimeSpectrum (Polynomial ℂ)) ∈
            (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum (Polynomial ℂ))) := by
          rw [← hx]; exact hx_mem
        exact hy_mem
      · intro x' hx'
        have hx'' : (x' : PrimeSpectrum (Polynomial ℂ)) ∈
            (PrimeSpectrum.basicOpen (f * polyNeg f) : Set (PrimeSpectrum (Polynomial ℂ))) := by
          rw [← hg]; exact hx'
        rw [← hfeq, ← hf] at hx''
        exact hx''
    -- On each basic open D(g_y), factor locally along Spec.map (polySqAway g_y).
    have hψ_loc : ∀ y : Spec (.of (Polynomial ℂ)),
        let g := (hloc y).choose
        ∃ ψy : Spec (.of (Localization.Away g)) ⟶ Z,
          Spec.map (CommRingCat.ofHom (polySqAway g)) ≫ ψy = polyAwayι (polySq g) ≫ α := by
      intro y
      let g := (hloc y).choose
      let V := (hloc y).choose_spec.choose
      have hV : IsAffineOpen V := (hloc y).choose_spec.choose_spec.choose
      have hmaps := (hloc y).choose_spec.choose_spec.choose_spec.2
      have hrange : ∀ x : Spec (.of (Localization.Away (polySq g))),
          (polyAwayι (polySq g) ≫ α).base x ∈ Set.range V.ι.base := fun x => by
        rw [Scheme.Opens.range_ι]
        exact hmaps _ ((PrimeSpectrum.localization_away_comap_range
          (Localization.Away (polySq g)) (polySq g)) ▸ ⟨x, rfl⟩)
      let αV : Spec (.of (Localization.Away (polySq g))) ⟶ V.toScheme :=
        IsOpenImmersion.lift V.ι (polyAwayι (polySq g) ≫ α) (by rintro _ ⟨x, rfl⟩; exact hrange x)
      have hαV : αV ≫ V.ι = polyAwayι (polySq g) ≫ α := IsOpenImmersion.lift_fac _ _ _
      have hαV_inv : Spec.map (CommRingCat.ofHom (polyNegAway (polyNeg_polySq g))) ≫
          (αV ≫ hV.isoSpec.hom) = αV ≫ hV.isoSpec.hom := by
        rw [← cancel_mono (hV.isoSpec.inv ≫ V.ι)]
        simp only [Category.assoc, Iso.hom_inv_id_assoc, hαV]
        rw [← Category.assoc, polyNegAway_comp_polyAwayι, Category.assoc, hα_inv]
      obtain ⟨ψ0, hψ0, _⟩ := existsUnique_factor_polySqAway (αV ≫ hV.isoSpec.hom) hαV_inv
      refine ⟨ψ0 ≫ hV.isoSpec.inv ≫ V.ι, ?_⟩
      rw [← Category.assoc, hψ0, Category.assoc, Iso.hom_inv_id_assoc, hαV]
    -- Form the open cover of Spec ℂ[T] by the basic opens Spec (Localization.Away g_y).
    let gOf : Spec (.of (Polynomial ℂ)) → Polynomial ℂ := fun y => (hloc y).choose
    let cov : (Spec (.of (Polynomial ℂ))).OpenCover :=
      Scheme.Cover.mkOfCovers
        (Spec (.of (Polynomial ℂ)))
        (fun y => Spec (.of (Localization.Away (gOf y))))
        (fun y => polyAwayι (gOf y))
        (fun y => by
          have hr : Set.range (polyAwayι (gOf y)).base =
              (PrimeSpectrum.basicOpen (gOf y) : Set (PrimeSpectrum (Polynomial ℂ))) :=
            PrimeSpectrum.localization_away_comap_range (Localization.Away (gOf y)) (gOf y)
          have hy : (y : PrimeSpectrum (Polynomial ℂ)) ∈
              (PrimeSpectrum.basicOpen (gOf y) : Set (PrimeSpectrum (Polynomial ℂ))) :=
            (hloc y).choose_spec.choose_spec.choose_spec.1
          obtain ⟨z, hz⟩ := hr.symm ▸ hy
          exact ⟨y, z, hz⟩)
        (fun y => polyAwayι_isOpenImmersion (gOf y))
    -- Glue the local factorizations ψy along cov.
    have hglue : ∀ y₁ y₂ : cov.I₀,
        Limits.pullback.fst (cov.f y₁) (cov.f y₂) ≫ (hψ_loc y₁).choose =
        Limits.pullback.snd (cov.f y₁) (cov.f y₂) ≫ (hψ_loc y₂).choose := by
      intro y₁ y₂
      let g₁ := gOf (y₁ : Spec (.of (Polynomial ℂ)))
      let g₂ := gOf (y₂ : Spec (.of (Polynomial ℂ)))
      let g₁₂ := g₁ * g₂
      have hu₁ : IsUnit (algebraMap (Polynomial ℂ) (Localization.Away g₁₂) g₁) := by
        have hu : IsUnit (algebraMap (Polynomial ℂ) (Localization.Away g₁₂) (g₁ * g₂)) :=
          IsLocalization.map_units _ (⟨g₁ * g₂, ⟨1, pow_one _⟩⟩ : Submonoid.powers g₁₂)
        rw [map_mul] at hu; exact isUnit_of_mul_isUnit_left hu
      have hu₂ : IsUnit (algebraMap (Polynomial ℂ) (Localization.Away g₁₂) g₂) := by
        have hu : IsUnit (algebraMap (Polynomial ℂ) (Localization.Away g₁₂) (g₁ * g₂)) :=
          IsLocalization.map_units _ (⟨g₁ * g₂, ⟨1, pow_one _⟩⟩ : Submonoid.powers g₁₂)
        rw [map_mul] at hu; exact isUnit_of_mul_isUnit_right hu
      let j₁ : Spec (.of (Localization.Away g₁₂)) ⟶ Spec (.of (Localization.Away g₁)) :=
        Spec.map (CommRingCat.ofHom (IsLocalization.lift (M := Submonoid.powers g₁)
          (g := algebraMap (Polynomial ℂ) (Localization.Away g₁₂))
          (fun s => by rcases s.2 with ⟨k, hk⟩; rw [← hk, map_pow]; exact hu₁.pow k)))
      let j₂ : Spec (.of (Localization.Away g₁₂)) ⟶ Spec (.of (Localization.Away g₂)) :=
        Spec.map (CommRingCat.ofHom (IsLocalization.lift (M := Submonoid.powers g₂)
          (g := algebraMap (Polynomial ℂ) (Localization.Away g₁₂))
          (fun s => by rcases s.2 with ⟨k, hk⟩; rw [← hk, map_pow]; exact hu₂.pow k)))
      have hj₁ : j₁ ≫ polyAwayι g₁ = polyAwayι g₁₂ := by
        dsimp [j₁, polyAwayι]; rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext
        apply RingHom.ext; intro p; simp
      have hj₂ : j₂ ≫ polyAwayι g₂ = polyAwayι g₁₂ := by
        dsimp [j₂, polyAwayι]; rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext
        apply RingHom.ext; intro p; simp
      let k : Spec (.of (Localization.Away g₁₂)) ⟶ Limits.pullback (polyAwayι g₁) (polyAwayι g₂) :=
        Limits.pullback.lift j₁ j₂ (hj₁.trans hj₂.symm)
      -- Show k is an epimorphism (surjective open immersion = isomorphism!).
      haveI : IsOpenImmersion (polyAwayι g₁) := polyAwayι_isOpenImmersion g₁
      haveI : IsOpenImmersion (polyAwayι g₂) := polyAwayι_isOpenImmersion g₂
      have hk_iso : IsIso k := by
        have hcomp_eq : k ≫ Limits.pullback.fst (polyAwayι g₁) (polyAwayι g₂) = j₁ :=
          Limits.pullback.lift_fst _ _ _
        have hk_oi : IsOpenImmersion k := by
          haveI : IsOpenImmersion (polyAwayι g₁) := polyAwayι_isOpenImmersion g₁
          haveI : IsOpenImmersion (j₁ ≫ polyAwayι g₁) := by
            rw [hj₁]; exact polyAwayι_isOpenImmersion g₁₂
          haveI : IsOpenImmersion (k ≫ Limits.pullback.fst (polyAwayι g₁) (polyAwayι g₂)) := by
            rw [hcomp_eq]; exact IsOpenImmersion.of_comp j₁ (polyAwayι g₁)
          exact IsOpenImmersion.of_comp k (Limits.pullback.fst (polyAwayι g₁) (polyAwayι g₂))
        have hk_surj : Function.Surjective k.base := by
          intro p
          let q : PrimeSpectrum (Polynomial ℂ) :=
            (Limits.pullback.fst (polyAwayι g₁) (polyAwayι g₂) ≫ polyAwayι g₁).base p
          have hq₁ : q ∈ (PrimeSpectrum.basicOpen g₁ : Set (PrimeSpectrum (Polynomial ℂ))) := by
            rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away g₁) g₁]
            exact ⟨(Limits.pullback.fst (polyAwayι g₁) (polyAwayι g₂)).base p, rfl⟩
          have hq₂ : q ∈ (PrimeSpectrum.basicOpen g₂ : Set (PrimeSpectrum (Polynomial ℂ))) := by
            have heq : q = (Limits.pullback.snd (polyAwayι g₁) (polyAwayι g₂) ≫ polyAwayι g₂).base p :=
              congrArg (fun m : Limits.pullback (polyAwayι g₁) (polyAwayι g₂) ⟶
                Spec (.of (Polynomial ℂ)) => m.base p) Limits.pullback.condition
            rw [heq, ← PrimeSpectrum.localization_away_comap_range (Localization.Away g₂) g₂]
            exact ⟨(Limits.pullback.snd (polyAwayι g₁) (polyAwayι g₂)).base p, rfl⟩
          have hq₁₂ : q ∈ (PrimeSpectrum.basicOpen g₁₂ : Set (PrimeSpectrum (Polynomial ℂ))) :=
            fun hmem => (q.isPrime.mem_or_mem hmem).elim hq₁ hq₂
          obtain ⟨x, hx⟩ := (PrimeSpectrum.localization_away_comap_range (Localization.Away g₁₂) g₁₂).symm ▸ hq₁₂
          refine ⟨x, ?_⟩
          have hmono : Function.Injective (Limits.pullback.fst (polyAwayι g₁) (polyAwayι g₂) ≫ polyAwayι g₁).base :=
            (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion
              (Limits.pullback.fst (polyAwayι g₁) (polyAwayι g₂) ≫ polyAwayι g₁))).1.injective
          apply hmono
          change (k ≫ Limits.pullback.fst (polyAwayι g₁) (polyAwayι g₂) ≫ polyAwayι g₁).base x = q
          have hcomp2 : k ≫ Limits.pullback.fst (polyAwayι g₁) (polyAwayι g₂) ≫ polyAwayι g₁ =
              polyAwayι g₁₂ := by
            rw [← Category.assoc, hcomp_eq, hj₁]
          exact (congrArg (fun m : Spec (.of (Localization.Away g₁₂)) ⟶
            Spec (.of (Polynomial ℂ)) => m.base x) hcomp2).trans hx
        rw [isIso_iff_isIso_stalkMap]
        refine ⟨?_, fun x => (IsOpenImmersion.iff_isIso_stalkMap.mp hk_oi).2 x⟩
        have hopenEmb : Topology.IsOpenEmbedding k.base := (IsOpenImmersion.iff_isIso_stalkMap.mp hk_oi).1
        have hhomeo : IsHomeomorph k.base :=
          ⟨k.continuous, hopenEmb.isOpenMap, ⟨hopenEmb.injective, hk_surj⟩⟩
        exact (TopCat.isIso_iff_isHomeomorph k.base).mpr hhomeo
      have hglue_step : j₁ ≫ (hψ_loc y₁).choose = j₂ ≫ (hψ_loc y₂).choose →
          Limits.pullback.fst (polyAwayι g₁) (polyAwayι g₂) ≫ (hψ_loc y₁).choose =
          Limits.pullback.snd (polyAwayι g₁) (polyAwayι g₂) ≫ (hψ_loc y₂).choose := fun h => by
        rw [← cancel_epi k]
        calc k ≫ Limits.pullback.fst (polyAwayι g₁) (polyAwayι g₂) ≫ (hψ_loc y₁).choose
            = (k ≫ Limits.pullback.fst (polyAwayι g₁) (polyAwayι g₂)) ≫ (hψ_loc y₁).choose :=
              (Category.assoc _ _ _).symm
          _ = j₁ ≫ (hψ_loc y₁).choose := by rw [Limits.pullback.lift_fst]
          _ = j₂ ≫ (hψ_loc y₂).choose := h
          _ = (k ≫ Limits.pullback.snd (polyAwayι g₁) (polyAwayι g₂)) ≫ (hψ_loc y₂).choose := by
              rw [Limits.pullback.lift_snd]
          _ = k ≫ Limits.pullback.snd (polyAwayι g₁) (polyAwayι g₂) ≫ (hψ_loc y₂).choose :=
              Category.assoc _ _ _
      -- Now prove j₁ ≫ ψy₁ = j₂ ≫ ψy₂ via specPolyAway_epi!
      have hsq_eq : Spec.map (CommRingCat.ofHom (polySqAway g₁₂)) ≫ (j₁ ≫ (hψ_loc y₁).choose) =
          Spec.map (CommRingCat.ofHom (polySqAway g₁₂)) ≫ (j₂ ≫ (hψ_loc y₂).choose) := by
        have hlift_sq : ∀ (g : Polynomial ℂ) (hdvd : g ∣ g₁₂)
            (hu : IsUnit (algebraMap (Polynomial ℂ) (Localization.Away g₁₂) g))
            (ψy : Spec (.of (Localization.Away g)) ⟶ Z),
            Spec.map (CommRingCat.ofHom (polySqAway g)) ≫ ψy = polyAwayι (polySq g) ≫ α →
            Spec.map (CommRingCat.ofHom (polySqAway g₁₂)) ≫
              (Spec.map (CommRingCat.ofHom (IsLocalization.lift (M := Submonoid.powers g)
                (g := algebraMap (Polynomial ℂ) (Localization.Away g₁₂))
                (fun s => by rcases s.2 with ⟨k, hk⟩; rw [← hk, map_pow]; exact hu.pow k))) ≫ ψy) =
              polyAwayι (polySq g₁₂) ≫ α := by
          intro g hdvd hu ψy hψy
          rcases hdvd with ⟨r, hr⟩
          have hu_sq : IsUnit (algebraMap (Polynomial ℂ) (Localization.Away (polySq g₁₂)) (polySq g)) := by
            have h1 : IsUnit (algebraMap (Polynomial ℂ) (Localization.Away (polySq g₁₂)) (polySq g₁₂)) :=
              IsLocalization.map_units _ (⟨polySq g₁₂, ⟨1, pow_one _⟩⟩ : Submonoid.powers (polySq g₁₂))
            have hmul : polySq g₁₂ = polySq g * polySq r := by rw [hr, map_mul]
            have h2 : algebraMap (Polynomial ℂ) (Localization.Away (polySq g₁₂)) (polySq g₁₂) =
                algebraMap (Polynomial ℂ) (Localization.Away (polySq g₁₂)) (polySq g) *
                algebraMap (Polynomial ℂ) (Localization.Away (polySq g₁₂)) (polySq r) := by
              rw [hmul, map_mul]
            rw [h2] at h1
            exact isUnit_of_mul_isUnit_left h1
          let sqLift : Localization.Away (polySq g) →+* Localization.Away (polySq g₁₂) :=
            IsLocalization.lift (M := Submonoid.powers (polySq g))
              (g := algebraMap (Polynomial ℂ) (Localization.Away (polySq g₁₂)))
              (fun s => by rcases s.2 with ⟨k, hk⟩; rw [← hk, map_pow]; exact hu_sq.pow k)
          have hcomm : Spec.map (CommRingCat.ofHom (polySqAway g₁₂)) ≫
              Spec.map (CommRingCat.ofHom (IsLocalization.lift (M := Submonoid.powers g)
                (g := algebraMap (Polynomial ℂ) (Localization.Away g₁₂))
                (fun s => by rcases s.2 with ⟨k, hk⟩; rw [← hk, map_pow]; exact hu.pow k))) =
              Spec.map (CommRingCat.ofHom sqLift) ≫ Spec.map (CommRingCat.ofHom (polySqAway g)) := by
            rw [← Spec.map_comp, ← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext
            apply IsLocalization.ringHom_ext (Submonoid.powers g)
            apply RingHom.ext; intro p; simp [sqLift, polySqAway]
          have hsqι : Spec.map (CommRingCat.ofHom sqLift) ≫ polyAwayι (polySq g) =
              polyAwayι (polySq g₁₂) := by
            dsimp [polyAwayι]; rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext
            apply RingHom.ext; intro p; simp [sqLift]
          rw [← Category.assoc, hcomm, Category.assoc, hψy, ← Category.assoc, hsqι]
        have h1 := hlift_sq g₁ ⟨g₂, rfl⟩ hu₁ (hψ_loc y₁).choose (hψ_loc y₁).choose_spec
        have h2 := hlift_sq g₂ ⟨g₁, mul_comm g₁ g₂⟩ hu₂ (hψ_loc y₂).choose (hψ_loc y₂).choose_spec
        exact h1.trans h2.symm
      exact hglue_step (specPolyAway_epi hsq_eq)
    let ψ : Spec (.of (Polynomial ℂ)) ⟶ Z := cov.glueMorphisms (fun y => (hψ_loc y).choose) hglue
    refine ⟨ψ, ?_⟩
    -- Verify Spec.map polySq ≫ ψ = α by covering Spec ℂ[T] with {D(polySq g_y)}!
    let covSq : (Spec (.of (Polynomial ℂ))).OpenCover :=
      Scheme.Cover.mkOfCovers
        (Spec (.of (Polynomial ℂ)))
        (fun y => Spec (.of (Localization.Away (polySq (gOf y)))))
        (fun y => polyAwayι (polySq (gOf y)))
        (fun x => by
          let y := (Spec.map (CommRingCat.ofHom polySq)).base x
          have hy : (y : PrimeSpectrum (Polynomial ℂ)) ∈
              (PrimeSpectrum.basicOpen (gOf y) : Set (PrimeSpectrum (Polynomial ℂ))) :=
            (hloc y).choose_spec.choose_spec.choose_spec.1
          have hx : (x : PrimeSpectrum (Polynomial ℂ)) ∈
              (PrimeSpectrum.basicOpen (polySq (gOf y)) : Set (PrimeSpectrum (Polynomial ℂ))) :=
            hy
          obtain ⟨z, hz⟩ := (PrimeSpectrum.localization_away_comap_range
            (Localization.Away (polySq (gOf y))) (polySq (gOf y))).symm ▸ hx
          exact ⟨y, z, hz⟩)
        (fun y => polyAwayι_isOpenImmersion (polySq (gOf y)))
    refine covSq.hom_ext _ _ fun y => ?_
    change polyAwayι (polySq (gOf y)) ≫ Spec.map (CommRingCat.ofHom polySq) ≫ ψ =
      polyAwayι (polySq (gOf y)) ≫ α
    rw [← Category.assoc, ← polySqAway_comp_polyAwayι, Category.assoc]
    have hι : polyAwayι (gOf y) ≫ ψ = (hψ_loc y).choose :=
      cov.ι_glueMorphisms (fun y => (hψ_loc y).choose) hglue y
    rw [hι, (hψ_loc y).choose_spec]
  -- Pull back ψ₀, ψ₁ to charts Spec (Away 𝒜 (X i)) and glue along p1Cover!
  let ψPoly0 := (hfactor_chart 0).choose
  let ψPoly1 := (hfactor_chart 1).choose
  have hψPoly0 : Spec.map (CommRingCat.ofHom polySq) ≫ ψPoly0 = polyChart 0 ≫ φ.1 :=
    (hfactor_chart 0).choose_spec
  have hψPoly1 : Spec.map (CommRingCat.ofHom polySq) ≫ ψPoly1 = polyChart 1 ≫ φ.1 :=
    (hfactor_chart 1).choose_spec
  let ψChart : (i : Fin 2) → (Spec (.of (Away 𝒜 (X i))) ⟶ Z)
    | 0 => Spec.map (CommRingCat.ofHom away0EquivPoly.symm.toRingHom) ≫ ψPoly0
    | 1 => Spec.map (CommRingCat.ofHom away1EquivPoly.symm.toRingHom) ≫ ψPoly1
  have hψChart_comp : ∀ i : Fin 2,
      Spec.map (CommRingCat.ofHom (awaySqX i)) ≫ ψChart i =
        Proj.awayι 𝒜 (X i) (X_mem_one i) zero_lt_one' ≫ φ.1 := fun i => by
    match i with
    | ⟨0, _⟩ =>
      dsimp [ψChart]
      rw [← Spec.map_comp_assoc]
      have hcomm : Spec.map (CommRingCat.ofHom ((awaySqX 0).comp away0EquivPoly.symm.toRingHom)) =
          Spec.map (CommRingCat.ofHom away0EquivPoly.symm.toRingHom) ≫
            Spec.map (CommRingCat.ofHom polySq) := by
        rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro p
        change away0EquivPoly.symm (polySq (away0EquivPoly (away0EquivPoly.symm p))) = _
        simp
      change Spec.map (CommRingCat.ofHom ((awaySqX 0).comp away0EquivPoly.symm.toRingHom)) ≫ ψPoly0 = _
      rw [hcomm, Category.assoc, hψPoly0]
      change Spec.map (CommRingCat.ofHom away0EquivPoly.symm.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom away0EquivPoly.toRingHom) ≫
          Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one') ≫ φ.1 = _
      have hid : away0EquivPoly.symm.toRingHom.comp away0EquivPoly.toRingHom = RingHom.id (Away 𝒜 (X 0)) := by
        apply RingHom.ext; intro x; simp
      calc Spec.map (CommRingCat.ofHom away0EquivPoly.symm.toRingHom) ≫
            (Spec.map (CommRingCat.ofHom away0EquivPoly.toRingHom) ≫
              Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one') ≫ φ.1
          = (Spec.map (CommRingCat.ofHom away0EquivPoly.symm.toRingHom) ≫
              Spec.map (CommRingCat.ofHom away0EquivPoly.toRingHom)) ≫
              Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one' ≫ φ.1 := by
            let f0 : Spec (.of (Away 𝒜 (X 0))) ⟶ Spec (.of (Polynomial ℂ)) :=
              Spec.map (CommRingCat.ofHom away0EquivPoly.symm.toRingHom)
            let g0 : Spec (.of (Polynomial ℂ)) ⟶ Spec (.of (Away 𝒜 (X 0))) :=
              Spec.map (CommRingCat.ofHom away0EquivPoly.toRingHom)
            let ι0 : Spec (.of (Away 𝒜 (X 0))) ⟶ P1 :=
              Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one'
            exact (congrArg (f0 ≫ ·) (Category.assoc g0 ι0 φ.1)).trans
              (Category.assoc f0 g0 (ι0 ≫ φ.1)).symm
        _ = Spec.map (CommRingCat.ofHom (away0EquivPoly.symm.toRingHom.comp away0EquivPoly.toRingHom)) ≫
              Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one' ≫ φ.1 := by
            rw [← Spec.map_comp]; rfl
        _ = Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one' ≫ φ.1 := by
            rw [hid, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
    | ⟨1, _⟩ =>
      dsimp [ψChart]
      rw [← Spec.map_comp_assoc]
      have hcomm : Spec.map (CommRingCat.ofHom ((awaySqX 1).comp away1EquivPoly.symm.toRingHom)) =
          Spec.map (CommRingCat.ofHom away1EquivPoly.symm.toRingHom) ≫
            Spec.map (CommRingCat.ofHom polySq) := by
        rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro p
        change away1EquivPoly.symm (polySq (away1EquivPoly (away1EquivPoly.symm p))) = _
        simp
      change Spec.map (CommRingCat.ofHom ((awaySqX 1).comp away1EquivPoly.symm.toRingHom)) ≫ ψPoly1 = _
      rw [hcomm, Category.assoc, hψPoly1]
      change Spec.map (CommRingCat.ofHom away1EquivPoly.symm.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom) ≫
          Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one') ≫ φ.1 = _
      have hid : away1EquivPoly.symm.toRingHom.comp away1EquivPoly.toRingHom = RingHom.id (Away 𝒜 (X 1)) := by
        apply RingHom.ext; intro x; simp
      calc Spec.map (CommRingCat.ofHom away1EquivPoly.symm.toRingHom) ≫
            (Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom) ≫
              Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one') ≫ φ.1
          = (Spec.map (CommRingCat.ofHom away1EquivPoly.symm.toRingHom) ≫
              Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom)) ≫
              Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one' ≫ φ.1 := by
            let f1 : Spec (.of (Away 𝒜 (X 1))) ⟶ Spec (.of (Polynomial ℂ)) :=
              Spec.map (CommRingCat.ofHom away1EquivPoly.symm.toRingHom)
            let g1 : Spec (.of (Polynomial ℂ)) ⟶ Spec (.of (Away 𝒜 (X 1))) :=
              Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom)
            let ι1 : Spec (.of (Away 𝒜 (X 1))) ⟶ P1 :=
              Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one'
            exact (congrArg (f1 ≫ ·) (Category.assoc g1 ι1 φ.1)).trans
              (Category.assoc f1 g1 (ι1 ≫ φ.1)).symm
        _ = Spec.map (CommRingCat.ofHom (away1EquivPoly.symm.toRingHom.comp away1EquivPoly.toRingHom)) ≫
              Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one' ≫ φ.1 := by
            rw [← Spec.map_comp]; rfl
        _ = Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one' ≫ φ.1 := by
            rw [hid, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
  -- Glue ψChart 0 and ψChart 1 along p1Cover.openCover.
  have hψChart_overlap :
      Spec.map (CommRingCat.ofHom awayMapLeft) ≫ ψChart 0 =
        Spec.map (CommRingCat.ofHom awayMapRight) ≫ ψChart 1 := by
    have hsq : Spec.map (CommRingCat.ofHom awaySq01) ≫
          (Spec.map (CommRingCat.ofHom awayMapLeft) ≫ ψChart 0) =
        Spec.map (CommRingCat.ofHom awaySq01) ≫
          (Spec.map (CommRingCat.ofHom awayMapRight) ≫ ψChart 1) := by
      have hL : Spec.map (CommRingCat.ofHom awaySq01) ≫ Spec.map (CommRingCat.ofHom awayMapLeft) =
          Spec.map (CommRingCat.ofHom awayMapLeft) ≫ Spec.map (CommRingCat.ofHom (awaySqX 0)) := by
        rw [← Spec.map_comp, ← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext
        exact awaySq01_comp_awayMapLeft
      have hR : Spec.map (CommRingCat.ofHom awaySq01) ≫ Spec.map (CommRingCat.ofHom awayMapRight) =
          Spec.map (CommRingCat.ofHom awayMapRight) ≫ Spec.map (CommRingCat.ofHom (awaySqX 1)) := by
        rw [← Spec.map_comp, ← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext
        exact awaySq01_comp_awayMapRight
      rw [← Category.assoc, hL, Category.assoc, hψChart_comp 0,
        ← Category.assoc, hR, Category.assoc, hψChart_comp 1]
      have h0 := Proj.SpecMap_awayMap_awayι 𝒜 (X_mem_one 0) zero_lt_one' (X_mem_one 1) rfl
      have h1 := Proj.SpecMap_awayMap_awayι 𝒜 (X_mem_one 1) zero_lt_one' (X_mem_one 0) (mul_comm (X 0 : R) (X 1))
      exact (Category.assoc (Spec.map (CommRingCat.ofHom awayMapLeft)) _ φ.1).symm.trans
        ((congrArg (· ≫ φ.1) (h0.trans h1.symm)).trans
          (Category.assoc (Spec.map (CommRingCat.ofHom awayMapRight)) _ φ.1))
    -- Show awaySq01 is an epimorphism by identifying Spec (Away 𝒜 (X 0 * X 1)) with Spec (Localization.Away X)!
    letI : Algebra (Away 𝒜 (X 1)) (Away 𝒜 (X 0 * X 1)) := awayMapRight.toAlgebra
    haveI : IsLocalization.Away
        (HomogeneousLocalization.Away.isLocalizationElem (X_mem_one 1) (X_mem_one 0))
        (Away 𝒜 (X 0 * X 1)) :=
      HomogeneousLocalization.Away.isLocalization_mul (X_mem_one 1) (X_mem_one 0)
        (mul_comm (X 0 : R) (X 1)) one_ne_zero
    have hz_symm : away1EquivPoly.symm Polynomial.X = zCoord := by
      simp [away1EquivPoly, polyToAway1]
    have hz_fwd : away1EquivPoly zCoord = Polynomial.X := by
      rw [← hz_symm, RingEquiv.apply_symm_apply]
    have hz_unit : IsUnit ((awayMapRight.comp away1EquivPoly.symm.toRingHom) Polynomial.X) := by
      change IsUnit (awayMapRight (away1EquivPoly.symm Polynomial.X))
      rw [hz_symm]; exact isUnit_iff_exists_inv.mpr ⟨_, awayMap_z_mul_w⟩
    let to01 : Localization.Away (Polynomial.X : Polynomial ℂ) →+* Away 𝒜 (X 0 * X 1) :=
      IsLocalization.lift (M := Submonoid.powers Polynomial.X)
        (g := awayMapRight.comp away1EquivPoly.symm.toRingHom)
        (fun s => by rcases s.2 with ⟨k, hk⟩; rw [← hk, map_pow]; exact hz_unit.pow k)
    have hX_unit : IsUnit ((algebraMap (Polynomial ℂ) (Localization.Away (Polynomial.X : Polynomial ℂ))).comp
        away1EquivPoly.toRingHom
        (HomogeneousLocalization.Away.isLocalizationElem (X_mem_one 1) (X_mem_one 0))) := by
      rw [isLocalizationElem_eq_zCoord, RingHom.comp_apply]
      change IsUnit (algebraMap (Polynomial ℂ) (Localization.Away (Polynomial.X : Polynomial ℂ)) (away1EquivPoly zCoord))
      rw [hz_fwd]
      exact IsLocalization.map_units _ (⟨Polynomial.X, ⟨1, pow_one _⟩⟩ : Submonoid.powers (Polynomial.X : Polynomial ℂ))
    let from01 : Away 𝒜 (X 0 * X 1) →+* Localization.Away (Polynomial.X : Polynomial ℂ) :=
      IsLocalization.Away.lift
        (HomogeneousLocalization.Away.isLocalizationElem (X_mem_one 1) (X_mem_one 0)) hX_unit
    have hfrom : ∀ a : Away 𝒜 (X 1), from01 (awayMapRight a) =
        algebraMap (Polynomial ℂ) (Localization.Away (Polynomial.X : Polynomial ℂ)) (away1EquivPoly a) :=
      fun a => IsLocalization.Away.lift_eq (S := Away 𝒜 (X 0 * X 1)) _ hX_unit a
    have hcomp_to_from : to01.comp from01 = RingHom.id _ := by
      apply IsLocalization.ringHom_ext (Submonoid.powers
        (HomogeneousLocalization.Away.isLocalizationElem (X_mem_one 1) (X_mem_one 0)))
      apply RingHom.ext; intro x
      change to01 (from01 (awayMapRight x)) = awayMapRight x
      rw [hfrom x]
      simp [to01]
    have hcomp_from_to : from01.comp to01 = RingHom.id _ := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial ℂ))
      apply RingHom.ext; intro p
      change from01 (to01 (algebraMap _ _ p)) = algebraMap _ _ p
      have ht : to01 (algebraMap (Polynomial ℂ) (Localization.Away Polynomial.X) p) =
          awayMapRight (away1EquivPoly.symm p) := by simp [to01]
      rw [ht, hfrom]
      simp
    let e01 : Localization.Away (Polynomial.X : Polynomial ℂ) ≃+* Away 𝒜 (X 0 * X 1) :=
      RingEquiv.ofRingHom to01 from01 hcomp_to_from hcomp_from_to
    -- `X` is a unit in `Localization.Away (polySq X)` since `polySq X = X ^ 2`.
    have hX_unit_sq : IsUnit (algebraMap (Polynomial ℂ) (Localization.Away (polySq Polynomial.X)) Polynomial.X) := by
      have h1 : IsUnit (algebraMap (Polynomial ℂ) (Localization.Away (polySq Polynomial.X)) (polySq Polynomial.X)) :=
        IsLocalization.map_units _ (⟨polySq Polynomial.X, ⟨1, pow_one _⟩⟩ : Submonoid.powers (polySq Polynomial.X))
      have h2 : algebraMap (Polynomial ℂ) (Localization.Away (polySq Polynomial.X)) (polySq Polynomial.X) =
          algebraMap (Polynomial ℂ) (Localization.Away (polySq Polynomial.X)) Polynomial.X *
          algebraMap (Polynomial ℂ) (Localization.Away (polySq Polynomial.X)) Polynomial.X := by
        rw [polySq_X, pow_two, map_mul]
      rw [h2] at h1
      exact isUnit_of_mul_isUnit_left h1
    let sqEndoInv : Localization.Away (Polynomial.X : Polynomial ℂ) →+* Localization.Away (polySq Polynomial.X) :=
      IsLocalization.lift (M := Submonoid.powers Polynomial.X)
        (g := algebraMap (Polynomial ℂ) (Localization.Away (polySq Polynomial.X)))
        (fun s => by rcases s.2 with ⟨k, hk⟩; rw [← hk, map_pow]; exact hX_unit_sq.pow k)
    let u01 : Away 𝒜 (X 0 * X 1) →+* Localization.Away (polySq Polynomial.X) :=
      sqEndoInv.comp from01
    have hsq_factor : Spec.map (CommRingCat.ofHom (polySqAway Polynomial.X)) ≫
        Spec.map (CommRingCat.ofHom from01) =
        Spec.map (CommRingCat.ofHom u01) ≫ Spec.map (CommRingCat.ofHom awaySq01) := by
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext
      apply IsLocalization.ringHom_ext (Submonoid.powers
        (HomogeneousLocalization.Away.isLocalizationElem (X_mem_one 1) (X_mem_one 0)))
      apply RingHom.ext; intro x
      change polySqAway Polynomial.X (from01 (awayMapRight x)) =
        u01 (awaySq01 (awayMapRight x))
      have h1 : from01 (awayMapRight x) = algebraMap (Polynomial ℂ) _ (away1EquivPoly x) :=
        hfrom x
      have h2 : awaySq01 (awayMapRight x) = awayMapRight (awaySqX 1 x) :=
        congrArg (fun f : Away 𝒜 (X 1) →+* _ => f x) awaySq01_comp_awayMapRight
      rw [h1, h2]
      simp only [u01, RingHom.comp_apply, polySqAway, IsLocalization.lift_eq, sqEndoInv]
      have h3 : from01 (awayMapRight (awaySqX 1 x)) =
          algebraMap (Polynomial ℂ) _ (away1EquivPoly (awaySqX 1 x)) :=
        hfrom (awaySqX 1 x)
      rw [h3, IsLocalization.lift_eq]
      congr 1
      change polySq (away1EquivPoly x) = away1EquivPoly (away1EquivPoly.symm (polySq (away1EquivPoly x)))
      simp
    have hsq_poly : Spec.map (CommRingCat.ofHom (polySqAway Polynomial.X)) ≫
          (Spec.map (CommRingCat.ofHom from01) ≫ Spec.map (CommRingCat.ofHom awayMapLeft) ≫ ψChart 0) =
        Spec.map (CommRingCat.ofHom (polySqAway Polynomial.X)) ≫
          (Spec.map (CommRingCat.ofHom from01) ≫ Spec.map (CommRingCat.ofHom awayMapRight) ≫ ψChart 1) := by
      rw [← Category.assoc, hsq_factor, Category.assoc, hsq, ← Category.assoc, ← hsq_factor, Category.assoc]
    have : IsIso (Spec.map (CommRingCat.ofHom from01)) :=
      inferInstanceAs (IsIso (Spec.map e01.symm.toCommRingCatIso.hom))
    exact (cancel_epi (Spec.map (CommRingCat.ofHom from01))).mp (specPolyAway_epi hsq_poly)
  have hψChart_glue : ∀ i j : p1Cover.openCover.I₀,
      Limits.pullback.fst (p1Cover.openCover.f i) (p1Cover.openCover.f j) ≫ ψChart i =
      Limits.pullback.snd (p1Cover.openCover.f i) (p1Cover.openCover.f j) ≫ ψChart j := by
    intro i j
    have hdiag : ∀ k : Fin 2,
        Limits.pullback.fst (Proj.awayι 𝒜 (X k) (X_mem_one k) zero_lt_one')
            (Proj.awayι 𝒜 (X k) (X_mem_one k) zero_lt_one') ≫ ψChart k =
        Limits.pullback.snd (Proj.awayι 𝒜 (X k) (X_mem_one k) zero_lt_one')
            (Proj.awayι 𝒜 (X k) (X_mem_one k) zero_lt_one') ≫ ψChart k := fun k => by
      haveI : Mono (Proj.awayι 𝒜 (X k) (X_mem_one k) zero_lt_one') := inferInstance
      have heq : Limits.pullback.fst (Proj.awayι 𝒜 (X k) (X_mem_one k) zero_lt_one')
            (Proj.awayι 𝒜 (X k) (X_mem_one k) zero_lt_one') =
          Limits.pullback.snd (Proj.awayι 𝒜 (X k) (X_mem_one k) zero_lt_one')
            (Proj.awayι 𝒜 (X k) (X_mem_one k) zero_lt_one') :=
        (cancel_mono (Proj.awayι 𝒜 (X k) (X_mem_one k) zero_lt_one')).mp Limits.pullback.condition
      rw [heq]
    let i' : Fin 2 := i
    let j' : Fin 2 := j
    change Limits.pullback.fst (Proj.awayι 𝒜 (X i') (X_mem_one i') zero_lt_one')
        (Proj.awayι 𝒜 (X j') (X_mem_one j') zero_lt_one') ≫ ψChart i' =
      Limits.pullback.snd (Proj.awayι 𝒜 (X i') (X_mem_one i') zero_lt_one')
        (Proj.awayι 𝒜 (X j') (X_mem_one j') zero_lt_one') ≫ ψChart j'
    match i', j' with
    | ⟨0, _⟩, ⟨0, _⟩ => exact hdiag 0
    | ⟨1, _⟩, ⟨1, _⟩ => exact hdiag 1
    | ⟨0, _⟩, ⟨1, _⟩ =>
      let e := Proj.pullbackAwayιIso 𝒜 (X_mem_one 0) zero_lt_one' (X_mem_one 1) zero_lt_one' rfl
      rw [← cancel_epi e.inv]
      have hfst := Proj.pullbackAwayιIso_inv_fst_assoc 𝒜 (X_mem_one 0) zero_lt_one' (X_mem_one 1) zero_lt_one' rfl (ψChart 0)
      have hsnd := Proj.pullbackAwayιIso_inv_snd_assoc 𝒜 (X_mem_one 0) zero_lt_one' (X_mem_one 1) zero_lt_one' rfl (ψChart 1)
      exact hfst.trans (hψChart_overlap.trans hsnd.symm)
    | ⟨1, _⟩, ⟨0, _⟩ =>
      let e := Proj.pullbackAwayιIso 𝒜 (X_mem_one 1) zero_lt_one' (X_mem_one 0) zero_lt_one' (mul_comm (X 0 : R) (X 1))
      rw [← cancel_epi e.inv]
      have hfst := Proj.pullbackAwayιIso_inv_fst_assoc 𝒜 (X_mem_one 1) zero_lt_one' (X_mem_one 0) zero_lt_one' (mul_comm (X 0 : R) (X 1)) (ψChart 1)
      have hsnd := Proj.pullbackAwayιIso_inv_snd_assoc 𝒜 (X_mem_one 1) zero_lt_one' (X_mem_one 0) zero_lt_one' (mul_comm (X 0 : R) (X 1)) (ψChart 0)
      exact hfst.trans (hψChart_overlap.symm.trans hsnd.symm)
  let ψMor : P1 ⟶ Z := p1Cover.openCover.glueMorphisms (fun i => ψChart i) hψChart_glue
  have hpi_ψ : piMor.1 ≫ ψMor = φ.1 := p1Cover.openCover.hom_ext _ _ fun i => by
    let i' : Fin 2 := i
    have hι : Proj.awayι 𝒜 (X i') (X_mem_one i') zero_lt_one' ≫ ψMor = ψChart i' :=
      p1Cover.openCover.ι_glueMorphisms (fun i => ψChart i) hψChart_glue i'
    have h1 := p1Cover_ι_comp_piMor i'
    calc Proj.awayι 𝒜 (X i') (X_mem_one i') zero_lt_one' ≫ piMor.1 ≫ ψMor
        = (Proj.awayι 𝒜 (X i') (X_mem_one i') zero_lt_one' ≫ piMor.1) ≫ ψMor :=
          (Category.assoc _ _ _).symm
      _ = piChart i' ≫ ψMor := congrArg (· ≫ ψMor) h1
      _ = Spec.map (CommRingCat.ofHom (awaySqX i')) ≫ ψChart i' := by
          let fι : Spec (.of (Away 𝒜 (X i'))) ⟶ P1 :=
            Proj.awayι 𝒜 (X i') (X_mem_one i') zero_lt_one'
          have hι' : fι ≫ ψMor = ψChart i' := hι
          change (Spec.map (CommRingCat.ofHom (awaySqX i')) ≫ fι) ≫ ψMor =
            Spec.map (CommRingCat.ofHom (awaySqX i')) ≫ ψChart i'
          rw [Category.assoc, hι']
      _ = Proj.awayι 𝒜 (X i') (X_mem_one i') zero_lt_one' ≫ φ.1 := hψChart_comp i'
  have hψ_struct : ψMor ≫ sZ = sP1 := huniq_raw baseC (ψMor ≫ sZ) sP1 (by
    rw [← Category.assoc, hpi_ψ, φ.2, piMor.2])
  exact ⟨⟨ψMor, hψ_struct⟩, hpi_ψ, fun ψ' hψ' => Subtype.ext (huniq_raw Z ψ'.1 ψMor (hψ'.trans hpi_ψ.symm))⟩



/-! ### Section 4: Continuity of translation family -/

namespace Sec4

private lemma away1EquivPoly_zCoord : away1EquivPoly zCoord = Polynomial.X := by
  have h : away1EquivPoly.symm Polynomial.X = zCoord := by simp [away1EquivPoly, polyToAway1]
  rw [← h, RingEquiv.apply_symm_apply]

private lemma away0EquivPoly_wCoord : away0EquivPoly wCoord = Polynomial.X := by
  have h : away0EquivPoly.symm Polynomial.X = wCoord := by simp [away0EquivPoly, polyToAway0]
  rw [← h, RingEquiv.apply_symm_apply]

private lemma away1EquivPoly_const (c : ℂ) :
    away1EquivPoly ((fromZeroRingHom 𝒜 (Submonoid.powers (X 1 : R))) (algebraMap ℂ (𝒜 0) c)) =
      Polynomial.C c := by
  have h : away1EquivPoly.symm (Polynomial.C c) =
      (fromZeroRingHom 𝒜 (Submonoid.powers (X 1 : R))) (algebraMap ℂ (𝒜 0) c) := by
    simp [away1EquivPoly, polyToAway1]
  rw [← h, RingEquiv.apply_symm_apply]

private lemma away0EquivPoly_const (c : ℂ) :
    away0EquivPoly ((fromZeroRingHom 𝒜 (Submonoid.powers (X 0 : R))) (algebraMap ℂ (𝒜 0) c)) =
      Polynomial.C c := by
  have h : away0EquivPoly.symm (Polynomial.C c) =
      (fromZeroRingHom 𝒜 (Submonoid.powers (X 0 : R))) (algebraMap ℂ (𝒜 0) c) := by
    simp [away0EquivPoly, polyToAway0]
  rw [← h, RingEquiv.apply_symm_apply]

/-- The affine chart open `D_+(X i) ⊆ ℙ¹_ℂ`. -/
private noncomputable def chartOpen (i : Fin 2) : P1.Opens :=
  (Proj.awayι 𝒜 (X i) (X_mem_one i) zero_lt_one').opensRange

private local instance instIsOpenImmersion_polyChart (i : Fin 2) : IsOpenImmersion (polyChart i) :=
  polyChart_isOpenImmersion i

private lemma polyChart_opensRange (i : Fin 2) :
    (polyChart i).opensRange = chartOpen i := by
  have haux : ∀ (j : Fin 2) (e : Away 𝒜 (X j) ≃+* Polynomial ℂ),
      let f : Spec (.of (Polynomial ℂ)) ⟶ P1 :=
        Spec.map (CommRingCat.ofHom e.toRingHom) ≫
          Proj.awayι 𝒜 (X j) (X_mem_one j) zero_lt_one'
      (Set.range f.base) = Set.range (Proj.awayι 𝒜 (X j) (X_mem_one j) zero_lt_one').base := by
    intro j e f
    haveI : IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) :=
      inferInstanceAs (IsIso (Spec.map e.toCommRingCatIso.hom))
    ext x
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨y, rfl⟩
      refine ⟨(inv (Spec.map (CommRingCat.ofHom e.toRingHom))).base y, ?_⟩
      change (inv (Spec.map (CommRingCat.ofHom e.toRingHom)) ≫
        Spec.map (CommRingCat.ofHom e.toRingHom) ≫
        Proj.awayι 𝒜 (X j) (X_mem_one j) zero_lt_one').base y = _
      rw [IsIso.inv_hom_id_assoc]
  apply TopologicalSpace.Opens.ext
  match i with
  | ⟨0, _⟩ => exact haux 0 away0EquivPoly
  | ⟨1, _⟩ => exact haux 1 away1EquivPoly

private lemma polyChart_comp_sP1 (i : Fin 2) :
    polyChart i ≫ sP1 = Spec.map (CommRingCat.ofHom Polynomial.C) := by
  match i with
  | ⟨0, _⟩ =>
    have h1 : (Spec.map (CommRingCat.ofHom away0EquivPoly.toRingHom) ≫
        Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one') ≫ sP1 =
        Spec.map (CommRingCat.ofHom away0EquivPoly.toRingHom) ≫
          (Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one' ≫ sP1) :=
      Category.assoc _ _ sP1
    change (Spec.map (CommRingCat.ofHom away0EquivPoly.toRingHom) ≫
      Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one') ≫ sP1 = _
    rw [h1, awayι_comp_sP1]
    change Spec.map (CommRingCat.ofHom away0EquivPoly.toRingHom) ≫
        Spec.map (CommRingCat.ofHom ((fromZeroRingHom 𝒜 (Submonoid.powers (X 0 : R))).comp (algebraMap ℂ (𝒜 0)))) =
      Spec.map (CommRingCat.ofHom Polynomial.C)
    rw [← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
    exact away0EquivPoly_const c
  | ⟨1, _⟩ =>
    have h1 : (Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom) ≫
        Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one') ≫ sP1 =
        Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom) ≫
          (Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one' ≫ sP1) :=
      Category.assoc _ _ sP1
    change (Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom) ≫
      Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one') ≫ sP1 = _
    rw [h1, awayι_comp_sP1]
    change Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom) ≫
        Spec.map (CommRingCat.ofHom ((fromZeroRingHom 𝒜 (Submonoid.powers (X 1 : R))).comp (algebraMap ℂ (𝒜 0)))) =
      Spec.map (CommRingCat.ofHom Polynomial.C)
    rw [← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
    exact away1EquivPoly_const c

private lemma mem_chartOpen_or (p : P1) : p ∈ chartOpen 1 ∨ p ∈ chartOpen 0 := by
  obtain ⟨i, x, hx⟩ := p1Cover.openCover.exists_eq p
  match i with
  | ⟨0, _⟩ => right; exact ⟨x, hx⟩
  | ⟨1, _⟩ => left; exact ⟨x, hx⟩

private lemma transMor_zero' : transMor 0 = ⟨𝟙 P1, Category.id_comp sP1⟩ :=
  Subtype.ext transMor_zero

/-! ### Section 4B: Affine point maps `pt1`, `pt0` and their homeomorphism with `OnePoint ℂ` -/

private local instance instSubsingleton_baseC : Subsingleton baseC :=
  inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))

private noncomputable def ptChart (i : Fin 2) (z : ℂ) : ComplexPts sP1 :=
  ⟨Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom z)) ≫ polyChart i, by
    change (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom z)) ≫ polyChart i) ≫ sP1 =
      𝟙 (Spec (.of ℂ))
    rw [Category.assoc, polyChart_comp_sP1]
    change Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom z)) ≫
        Spec.map (CommRingCat.ofHom Polynomial.C) = 𝟙 (Spec (.of ℂ))
    rw [← Spec.map_comp]
    have hc : (Polynomial.evalRingHom z).comp Polynomial.C = RingHom.id ℂ := by
      ext c; simp
    change Spec.map (CommRingCat.ofHom ((Polynomial.evalRingHom z).comp Polynomial.C)) = 𝟙 _
    rw [hc, CommRingCat.ofHom_id, Spec.map_id]⟩

private noncomputable def pt1 (z : ℂ) : ComplexPts sP1 := ptChart 1 z
private noncomputable def pt0 (w : ℂ) : ComplexPts sP1 := ptChart 0 w

private lemma ptChart_mem_chartOpen (i : Fin 2) (z : ℂ) :
    (ptChart i z).1.base (IsLocalRing.closedPoint ℂ) ∈ chartOpen i := by
  rw [← polyChart_opensRange i]
  exact ⟨(Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom z))).base (IsLocalRing.closedPoint ℂ), rfl⟩

/-- The overlap compatibility: `pt1 z = pt0 w` whenever `z * w = 1`. -/
private lemma pt1_eq_pt0 {z w : ℂ} (hzw : z * w = 1) : pt1 z = pt0 w := by
  have hz : z ≠ 0 := left_ne_zero_of_mul_eq_one hzw
  have hunit : ∀ s : Submonoid.powers (X 0 * X 1 : R), IsUnit (evalPair z 1 s.1) := by
    rintro ⟨_, k, rfl⟩
    simp [evalPair, hz]
  let φ : Away 𝒜 (X 0 * X 1) →+* ℂ :=
    { toFun := fun x => IsLocalization.lift (M := Submonoid.powers (X 0 * X 1 : R)) hunit x.val
      map_one' := by simp
      map_mul' := fun _ _ => by simp
      map_zero' := by simp
      map_add' := fun _ _ => by simp }
  have hφ1 : φ.comp awayMapRight = (Polynomial.evalRingHom z).comp away1EquivPoly.toRingHom := by
    let x01 : Submonoid.powers (X 0 * X 1 : R) := ⟨X 0 * X 1, ⟨1, pow_one _⟩⟩
    have hvalC : ∀ c : ℂ,
        (awayMapRight ((fromZeroRingHom 𝒜 (Submonoid.powers (X 1 : R))) (zeroGradeEquiv c))).val =
          Localization.mk (C c) 1 := by
      intro c
      have h := HomogeneousLocalization.awayMap_fromZeroRingHom (𝒜 := 𝒜) (f := X 1) (g := X 0)
        (X_mem_one 0) (mul_comm (X 0 : R) (X 1)) (zeroGradeEquiv c)
      change (awayMapRight (fromZeroRingHom 𝒜 (Submonoid.powers (X 1 : R)) (zeroGradeEquiv c))).val = _
      exact (congrArg HomogeneousLocalization.val h).trans rfl
    have hzc : φ (awayMapRight zCoord) = z := by
      have hz_val : (awayMapRight zCoord).val = Localization.mk (X 0 * X 0) x01 := by
        have h := HomogeneousLocalization.val_awayMap_mk (𝒜 := 𝒜) (f := X 1) (g := X 0)
          (X_mem_one 0) (mul_comm (X 0 : R) (X 1)) (n := 1) (i := 1)
          (a := ⟨X 0, X_mem_one 0⟩) (hi := by simpa using X_mem_one 1)
        have h' : (awayMapRight zCoord).val =
            Localization.mk (X 0 * X 0 ^ 1) (⟨(X 0 * X 1) ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers (X 0 * X 1 : R)) := by
          simpa [awayMapRight, zCoord] using h
        exact h'.trans (by rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]; exact ⟨1, by simp [x01]⟩)
      change IsLocalization.lift (M := Submonoid.powers (X 0 * X 1 : R)) hunit
        (awayMapRight zCoord).val = z
      rw [hz_val, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
      simp [evalPair, x01]
    have hcc : ∀ c : ℂ,
        φ (awayMapRight ((fromZeroRingHom 𝒜 (Submonoid.powers (X 1 : R))) (zeroGradeEquiv c))) = c := by
      intro c
      change IsLocalization.lift (M := Submonoid.powers (X 0 * X 1 : R)) hunit
        (awayMapRight ((fromZeroRingHom 𝒜 (Submonoid.powers (X 1 : R))) (zeroGradeEquiv c))).val = c
      rw [hvalC c, Localization.mk_one_eq_algebraMap,
        IsLocalization.lift_eq (S := Localization (Submonoid.powers (X 0 * X 1 : R))) hunit]
      simp [evalPair]
    have hall : ∀ p : Polynomial ℂ, φ (awayMapRight (polyToAway1 p)) = Polynomial.eval z p := by
      intro p
      induction p using Polynomial.induction_on with
      | C c =>
        have hc : polyToAway1 (Polynomial.C c) =
            (fromZeroRingHom 𝒜 (Submonoid.powers (X 1 : R))) (zeroGradeEquiv c) :=
          Polynomial.eval₂_C _ _
        rw [hc, Polynomial.eval_C]
        exact hcc c
      | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
      | monomial n c _ =>
        have hX : polyToAway1 Polynomial.X = zCoord := Polynomial.eval₂_X _ _
        have hC : polyToAway1 (Polynomial.C c) =
            (fromZeroRingHom 𝒜 (Submonoid.powers (X 1 : R))) (zeroGradeEquiv c) :=
          Polynomial.eval₂_C _ _
        rw [map_mul, map_pow, map_mul, map_pow, map_mul, map_pow,
            Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
            hC, hX, hcc c, hzc]
    apply RingHom.ext; intro x
    have hx : polyToAway1 (away1EquivPoly x) = x := away1EquivPoly.symm_apply_apply x
    calc φ (awayMapRight x)
        = φ (awayMapRight (polyToAway1 (away1EquivPoly x))) := by rw [hx]
      _ = Polynomial.eval z (away1EquivPoly x) := hall _
  have hφ0 : φ.comp awayMapLeft = (Polynomial.evalRingHom w).comp away0EquivPoly.toRingHom := by
    let x01 : Submonoid.powers (X 0 * X 1 : R) := ⟨X 0 * X 1, ⟨1, pow_one _⟩⟩
    have hvalC : ∀ c : ℂ,
        (awayMapLeft ((fromZeroRingHom 𝒜 (Submonoid.powers (X 0 : R))) (zeroGradeEquiv c))).val =
          Localization.mk (C c) 1 := by
      intro c
      have h := HomogeneousLocalization.awayMap_fromZeroRingHom (𝒜 := 𝒜) (f := X 0) (g := X 1)
        (X_mem_one 1) (rfl : (X 0 * X 1 : R) = X 0 * X 1) (zeroGradeEquiv c)
      change (awayMapLeft (fromZeroRingHom 𝒜 (Submonoid.powers (X 0 : R)) (zeroGradeEquiv c))).val = _
      exact (congrArg HomogeneousLocalization.val h).trans rfl
    have hwc : φ (awayMapLeft wCoord) = w := by
      have hw_val : (awayMapLeft wCoord).val = Localization.mk (X 1 * X 1) x01 := by
        have h := HomogeneousLocalization.val_awayMap_mk (𝒜 := 𝒜) (f := X 0) (g := X 1)
          (X_mem_one 1) (rfl : (X 0 * X 1 : R) = X 0 * X 1) (n := 1) (i := 1)
          (a := ⟨X 1, X_mem_one 1⟩) (hi := by simpa using X_mem_one 0)
        have h' : (awayMapLeft wCoord).val =
            Localization.mk (X 1 * X 1 ^ 1) (⟨(X 0 * X 1) ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers (X 0 * X 1 : R)) := by
          simpa [awayMapLeft, wCoord] using h
        exact h'.trans (by rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]; exact ⟨1, by simp [x01]⟩)
      change IsLocalization.lift (M := Submonoid.powers (X 0 * X 1 : R)) hunit
        (awayMapLeft wCoord).val = w
      rw [hw_val, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
      simp [evalPair, x01, hzw]
    have hcc : ∀ c : ℂ,
        φ (awayMapLeft ((fromZeroRingHom 𝒜 (Submonoid.powers (X 0 : R))) (zeroGradeEquiv c))) = c := by
      intro c
      change IsLocalization.lift (M := Submonoid.powers (X 0 * X 1 : R)) hunit
        (awayMapLeft ((fromZeroRingHom 𝒜 (Submonoid.powers (X 0 : R))) (zeroGradeEquiv c))).val = c
      rw [hvalC c, Localization.mk_one_eq_algebraMap,
        IsLocalization.lift_eq (S := Localization (Submonoid.powers (X 0 * X 1 : R))) hunit]
      simp [evalPair]
    have hall : ∀ p : Polynomial ℂ, φ (awayMapLeft (polyToAway0 p)) = Polynomial.eval w p := by
      intro p
      induction p using Polynomial.induction_on with
      | C c =>
        have hc : polyToAway0 (Polynomial.C c) =
            (fromZeroRingHom 𝒜 (Submonoid.powers (X 0 : R))) (zeroGradeEquiv c) :=
          Polynomial.eval₂_C _ _
        rw [hc, Polynomial.eval_C]
        exact hcc c
      | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
      | monomial n c _ =>
        have hX : polyToAway0 Polynomial.X = wCoord := Polynomial.eval₂_X _ _
        have hC : polyToAway0 (Polynomial.C c) =
            (fromZeroRingHom 𝒜 (Submonoid.powers (X 0 : R))) (zeroGradeEquiv c) :=
          Polynomial.eval₂_C _ _
        rw [map_mul, map_pow, map_mul, map_pow, map_mul, map_pow,
            Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
            hC, hX, hcc c, hwc]
    apply RingHom.ext; intro x
    have hx : polyToAway0 (away0EquivPoly x) = x := away0EquivPoly.symm_apply_apply x
    calc φ (awayMapLeft x)
        = φ (awayMapLeft (polyToAway0 (away0EquivPoly x))) := by rw [hx]
      _ = Polynomial.eval w (away0EquivPoly x) := hall _
  have hR : Spec.map (CommRingCat.ofHom awayMapRight) ≫
      Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one' =
      Proj.awayι 𝒜 (X 0 * X 1) (SetLike.mul_mem_graded (X_mem_one 0) (X_mem_one 1)) (by decide) :=
    Proj.SpecMap_awayMap_awayι 𝒜 (X_mem_one 1) zero_lt_one' (X_mem_one 0) (mul_comm (X 0 : R) (X 1))
  have hL : Spec.map (CommRingCat.ofHom awayMapLeft) ≫
      Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one' =
      Proj.awayι 𝒜 (X 0 * X 1) (SetLike.mul_mem_graded (X_mem_one 0) (X_mem_one 1)) (by decide) :=
    Proj.SpecMap_awayMap_awayι 𝒜 (X_mem_one 0) zero_lt_one' (X_mem_one 1) rfl
  apply Subtype.ext
  change Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom z)) ≫
      (Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom) ≫
        Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one') =
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom w)) ≫
      (Spec.map (CommRingCat.ofHom away0EquivPoly.toRingHom) ≫
        Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one')
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom ((Polynomial.evalRingHom z).comp away1EquivPoly.toRingHom)) ≫
      Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one' =
    Spec.map (CommRingCat.ofHom ((Polynomial.evalRingHom w).comp away0EquivPoly.toRingHom)) ≫
      Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one'
  rw [← hφ1, ← hφ0]
  change Spec.map (CommRingCat.ofHom awayMapRight ≫ CommRingCat.ofHom φ) ≫
      Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one' =
    Spec.map (CommRingCat.ofHom awayMapLeft ≫ CommRingCat.ofHom φ) ≫
      Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one'
  rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, hR, hL]

/-- Every complex point in `chartOpen i` is of the form `ptChart i z`. -/
private lemma exists_ptChart_of_mem_chartOpen (i : Fin 2) (x : ComplexPts sP1)
    (hx : x.1.base (IsLocalRing.closedPoint ℂ) ∈ chartOpen i) :
    ∃ z : ℂ, x = ptChart i z := by
  have hrange : Set.range x.1.base ⊆ Set.range (polyChart i).base := by
    rintro _ ⟨p, rfl⟩
    have hp : p = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
    subst hp
    have hmem : x.1.base (IsLocalRing.closedPoint ℂ) ∈ (polyChart i).opensRange := by
      rwa [polyChart_opensRange]
    exact hmem
  let y : Spec (.of ℂ) ⟶ Spec (.of (Polynomial ℂ)) :=
    IsOpenImmersion.lift (polyChart i) x.1 hrange
  have hy : y ≫ polyChart i = x.1 := IsOpenImmersion.lift_fac _ _ _
  let φ : Polynomial ℂ →+* ℂ := (Scheme.Spec.preimage y).unop.hom
  have hmap_y : Spec.map (CommRingCat.ofHom φ) = y := by
    change Scheme.Spec.map (Scheme.Spec.preimage y) = y
    exact Scheme.Spec.map_preimage y
  have hφC : ∀ c : ℂ, φ (Polynomial.C c) = c := by
    intro c
    have hcomp : Spec.map (CommRingCat.ofHom (φ.comp Polynomial.C)) =
        Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) := by
      have hc : CommRingCat.ofHom (φ.comp Polynomial.C) =
          CommRingCat.ofHom Polynomial.C ≫ CommRingCat.ofHom φ := rfl
      rw [hc, Spec.map_comp, hmap_y, ← polyChart_comp_sP1 i]
      exact (Category.assoc y (polyChart i) sP1).symm.trans
        ((congrArg (· ≫ sP1) hy).trans (x.2.trans (Spec.map_id _).symm))
    have hring : φ.comp Polynomial.C = RingHom.id ℂ := by
      have h := Spec.map_injective hcomp
      exact congrArg CommRingCat.Hom.hom h
    exact congrArg (fun f : ℂ →+* ℂ => f c) hring
  refine ⟨φ Polynomial.X, ?_⟩
  apply Subtype.ext
  have hφ_eq : φ = Polynomial.evalRingHom (φ Polynomial.X) := by
    apply Polynomial.ringHom_ext
    · intro c; simp [hφC c]
    · simp
  change x.1 = Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (φ Polynomial.X))) ≫ polyChart i
  rw [← hφ_eq, hmap_y, hy]

/-- `ptChart i` is injective. -/
private lemma ptChart_injective (i : Fin 2) : Function.Injective (ptChart i) := by
  intro z₁ z₂ h
  haveI : IsOpenImmersion (polyChart i) := polyChart_isOpenImmersion i
  have heq : Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom z₁)) ≫ polyChart i =
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom z₂)) ≫ polyChart i :=
    congrArg Subtype.val h
  have hmap : Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom z₁)) =
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom z₂)) :=
    (cancel_mono (polyChart i)).mp heq
  have hring : Polynomial.evalRingHom z₁ = Polynomial.evalRingHom z₂ :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective hmap)
  simpa using congrArg (fun f : Polynomial ℂ →+* ℂ => f Polynomial.X) hring

/-- `pt1 z` is never equal to `pt0 0`. -/
private lemma pt1_ne_pt0_zero (z : ℂ) : pt1 z ≠ pt0 0 := by
  intro h
  have hpt : (pt0 0).1.base (IsLocalRing.closedPoint ℂ) =
      (pt1 z).1.base (IsLocalRing.closedPoint ℂ) := by rw [← h]
  let p0 : Spec (.of (Away 𝒜 (X 0))) :=
    (Spec.map (CommRingCat.ofHom ((Polynomial.evalRingHom 0).comp away0EquivPoly.toRingHom))).base
      (IsLocalRing.closedPoint ℂ)
  let p1 : Spec (.of (Away 𝒜 (X 1))) :=
    (Spec.map (CommRingCat.ofHom ((Polynomial.evalRingHom z).comp away1EquivPoly.toRingHom))).base
      (IsLocalRing.closedPoint ℂ)
  have h01 : (Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one').base p0 =
      (Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one').base p1 := by
    have h0eq : (pt0 0).1.base (IsLocalRing.closedPoint ℂ) =
        (Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one').base p0 := by
      change (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0)) ≫
          Spec.map (CommRingCat.ofHom away0EquivPoly.toRingHom) ≫
          Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one').base _ = _
      rw [← Category.assoc, ← Spec.map_comp]; rfl
    have h1eq : (pt1 z).1.base (IsLocalRing.closedPoint ℂ) =
        (Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one').base p1 := by
      change (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom z)) ≫
          Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom) ≫
          Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one').base _ = _
      rw [← Category.assoc, ← Spec.map_comp]; rfl
    exact h0eq.symm.trans (hpt.trans h1eq)
  let e := Proj.pullbackAwayιIso 𝒜 (X_mem_one 0) zero_lt_one' (X_mem_one 1) zero_lt_one'
    (rfl : (X 0 * X 1 : R) = X 0 * X 1)
  obtain ⟨q, hfst, _⟩ := Scheme.Pullback.exists_preimage_pullback p0 p1 h01
  let pt : Spec (.of (Away 𝒜 (X 0 * X 1))) := e.hom.base q
  have hpt_fst : (Spec.map (CommRingCat.ofHom awayMapLeft)).base pt = p0 := by
    have hfac : Spec.map (CommRingCat.ofHom awayMapLeft) =
        e.inv ≫ Limits.pullback.fst (Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one')
          (Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one') :=
      (Proj.pullbackAwayιIso_inv_fst 𝒜 (X_mem_one 0) zero_lt_one'
        (X_mem_one 1) zero_lt_one' rfl).symm
    have hstep1 : (Spec.map (CommRingCat.ofHom awayMapLeft)).base pt =
        (Limits.pullback.fst (Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one')
          (Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one')).base (e.inv.base (e.hom.base q)) :=
      congrArg (fun k => k.base pt) hfac
    have hstep2 : e.inv.base (e.hom.base q) = q :=
      congrArg (fun k => k.base q) e.hom_inv_id
    rw [hstep1, hstep2]; exact hfst
  have hmem_w : wCoord ∈ p0.asIdeal := by
    change ((Polynomial.evalRingHom 0).comp away0EquivPoly.toRingHom) wCoord ∈
      (IsLocalRing.closedPoint ℂ).asIdeal
    simp [away0EquivPoly_wCoord]
  have hmem_pt : awayMapLeft wCoord ∈ pt.asIdeal := by
    change wCoord ∈ ((Spec.map (CommRingCat.ofHom awayMapLeft)).base pt).asIdeal
    rwa [hpt_fst]
  have h1_mem : (1 : Away 𝒜 (X 0 * X 1)) ∈ pt.asIdeal := by
    rw [← awayMap_z_mul_w]
    exact pt.asIdeal.mul_mem_left _ hmem_pt
  exact pt.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem pt.asIdeal h1_mem isUnit_one)

/-- The bijection `OnePoint ℂ ≃ ComplexPts sP1`. -/
private noncomputable def p1Equiv : OnePoint ℂ ≃ ComplexPts sP1 where
  toFun
    | some z => pt1 z
    | OnePoint.infty => pt0 0
  invFun x := by
    classical
    exact if h : x.1.base (IsLocalRing.closedPoint ℂ) ∈ chartOpen 1 then
      some (exists_ptChart_of_mem_chartOpen 1 x h).choose
    else
      OnePoint.infty
  left_inv y := by
    classical
    cases y with
    | infty =>
      have hnot : (pt0 0).1.base (IsLocalRing.closedPoint ℂ) ∉ chartOpen 1 := by
        intro hmem
        obtain ⟨z, hz⟩ := exists_ptChart_of_mem_chartOpen 1 (pt0 0) hmem
        exact pt1_ne_pt0_zero z hz.symm
      simp [hnot]
    | coe z =>
      have hmem : (pt1 z).1.base (IsLocalRing.closedPoint ℂ) ∈ chartOpen 1 :=
        ptChart_mem_chartOpen 1 z
      simp only [hmem, ↓reduceDIte]
      congr 1
      exact (ptChart_injective 1 (exists_ptChart_of_mem_chartOpen 1 (pt1 z) hmem).choose_spec).symm
  right_inv x := by
    classical
    by_cases h1 : x.1.base (IsLocalRing.closedPoint ℂ) ∈ chartOpen 1
    · simp only [h1, ↓reduceDIte]
      exact (exists_ptChart_of_mem_chartOpen 1 x h1).choose_spec.symm
    · simp only [h1, ↓reduceDIte]
      have h0 : x.1.base (IsLocalRing.closedPoint ℂ) ∈ chartOpen 0 :=
        (mem_chartOpen_or (x.1.base (IsLocalRing.closedPoint ℂ))).resolve_left h1
      obtain ⟨w, hw⟩ := exists_ptChart_of_mem_chartOpen 0 x h0
      by_cases hw0 : w = 0
      · subst hw0; exact hw.symm
      · exfalso
        have heq : pt1 w⁻¹ = x := by
          rw [pt1_eq_pt0 (inv_mul_cancel₀ hw0)]; exact hw.symm
        apply h1; rw [← heq]; exact ptChart_mem_chartOpen 1 w⁻¹

/-! ### Section 4C: Continuity of `ptChart i` and `p1Equiv` as a `Homeomorph` -/

/-- The regular function `evalReg` on `(polyChart i).opensRange` given by `T ∈ ℂ[T]`. -/
private noncomputable def chartCoordReg (i : Fin 2) : Γ(P1, (polyChart i).opensRange) := by
  let iso : Spec (.of (Polynomial ℂ)) ≅ (polyChart i).opensRange.toScheme :=
    IsOpenImmersion.isoOfRangeEq (polyChart i) (polyChart i).opensRange.ι
      (by simp [Scheme.Opens.range_ι])
  exact (Scheme.Opens.topIso (polyChart i).opensRange).hom
    ((iso.inv.appTop) ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv Polynomial.X))

private lemma evalReg_chartCoordReg (i : Fin 2) (z : ℂ) :
    ∃ h : ⊤ ≤ (ptChart i z).1 ⁻¹ᵁ (polyChart i).opensRange,
      evalReg (polyChart i).opensRange (chartCoordReg i) (ptChart i z) h = z := by
  have htop : ⊤ ≤ (ptChart i z).1 ⁻¹ᵁ (polyChart i).opensRange := by
    intro p _
    have hp : p = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
    subst hp; rw [polyChart_opensRange]; exact ptChart_mem_chartOpen i z
  refine ⟨htop, ?_⟩
  let U : P1.Opens := (polyChart i).opensRange
  let iso : Spec (.of (Polynomial ℂ)) ≅ U.toScheme :=
    IsOpenImmersion.isoOfRangeEq (polyChart i) U.ι (by simp [U, Scheme.Opens.range_ι])
  have hiso : iso.hom ≫ U.ι = polyChart i :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  let ev : Spec (.of ℂ) ⟶ Spec (.of (Polynomial ℂ)) :=
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom z))
  have h1 : U.ι.appLE U ⊤ (by intro p _; exact p.2) = U.topIso.inv := by
    simp only [Scheme.Hom.appLE, Scheme.Opens.topIso_inv]
    change P1.presheaf.map (homOfLE _).op ≫ P1.presheaf.map (homOfLE _).op = P1.presheaf.map _
    rw [← Functor.map_comp]; rfl
  have h2 : (ev ≫ iso.hom).appLE ⊤ ⊤ le_top = iso.hom.appTop ≫ ev.appTop :=
    (Scheme.Hom.appLE_comp_appLE ev iso.hom ⊤ ⊤ ⊤ le_top le_top).symm
  have hfac : (ptChart i z).1.appLE U ⊤ htop = U.topIso.inv ≫ iso.hom.appTop ≫ ev.appTop := by
    have hcomp : U.ι.appLE U ⊤ (by intro p _; exact p.2) ≫ (ev ≫ iso.hom).appLE ⊤ ⊤ le_top =
        ((ev ≫ iso.hom) ≫ U.ι).appLE U ⊤ (by rw [Category.assoc, hiso]; exact htop) :=
      Scheme.Hom.appLE_comp_appLE (ev ≫ iso.hom) U.ι U ⊤ ⊤ (by intro p _; exact p.2) le_top
    rw [h1, h2] at hcomp
    have heq : (ev ≫ iso.hom) ≫ U.ι = (ptChart i z).1 := by
      rw [Category.assoc, hiso]; rfl
    have hcongr : ((ev ≫ iso.hom) ≫ U.ι).appLE U ⊤ (by rw [heq]; exact htop) =
        (ptChart i z).1.appLE U ⊤ htop := by
      congr 1
    exact (hcomp.trans hcongr).symm
  dsimp [evalReg, chartCoordReg]
  change (Scheme.ΓSpecIso (.of ℂ)).hom
    ((ptChart i z).1.appLE U ⊤ htop
      (U.topIso.hom (iso.inv.appTop ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv Polynomial.X)))) = z
  rw [hfac]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, Iso.hom_inv_id_apply]
  have hiso_comp : iso.inv.appTop ≫ iso.hom.appTop = 𝟙 Γ(Spec (.of (Polynomial ℂ)), ⊤) := by
    rw [← Scheme.Hom.comp_appTop, iso.hom_inv_id, Scheme.Hom.id_appTop]
  have hiso_app : iso.hom.appTop (iso.inv.appTop
      ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv Polynomial.X)) =
      (Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv Polynomial.X := by
    exact congrArg (fun k : Γ(Spec (.of (Polynomial ℂ)), ⊤) ⟶ Γ(Spec (.of (Polynomial ℂ)), ⊤) =>
      k ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv Polynomial.X)) hiso_comp
  change (Scheme.ΓSpecIso (.of ℂ)).hom
    (ev.appTop (iso.hom.appTop (iso.inv.appTop
      ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv Polynomial.X)))) = z
  rw [hiso_app]
  have hnat : (Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv ≫ ev.appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom =
      CommRingCat.ofHom (Polynomial.evalRingHom z) := by
    rw [← Scheme.ΓSpecIso_inv_naturality_assoc (CommRingCat.ofHom (Polynomial.evalRingHom z)),
      Iso.inv_hom_id, Category.comp_id]
  change ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv ≫ ev.appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom)
      Polynomial.X = z
  rw [hnat]
  exact Polynomial.eval_X

/-- Each affine chart `ptChart i : ℂ → ComplexPts sP1` is continuous. -/
private lemma continuous_ptChart (i : Fin 2) : Continuous (ptChart i) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro S ⟨V, f, O, hO, rfl⟩
  rw [Metric.isOpen_iff]
  intro z₀ ⟨hz₀, hval₀⟩
  haveI : IsOpenImmersion (polyChart i) := polyChart_isOpenImmersion i
  let W : (Spec (.of (Polynomial ℂ))).Opens := (polyChart i) ⁻¹ᵁ V
  have hmemW : (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom z₀))).base
      (IsLocalRing.closedPoint ℂ) ∈ W := by
    exact hz₀ trivial
  obtain ⟨_, ⟨g, rfl⟩, hgz₀, hgW⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp (W.isOpen.mem_nhds hmemW)
  have hgz₀_ne : Polynomial.eval z₀ g ≠ 0 := by
    intro h0
    apply hgz₀
    change g ∈ Ideal.comap (Polynomial.evalRingHom z₀) (IsLocalRing.maximalIdeal ℂ)
    rw [Ideal.mem_comap, Polynomial.coe_evalRingHom, h0]
    exact Ideal.zero_mem _
  let U : (Spec (.of (Polynomial ℂ))).Opens :=
    PrimeSpectrum.basicOpen (R := CommRingCat.of (Polynomial ℂ)) g
  let eG : U.toScheme ≅ Spec (.of (Localization.Away g)) :=
    basicOpenIsoSpecAway (R := CommRingCat.of (Polynomial ℂ)) g
  let fg : Localization.Away g :=
    (Scheme.ΓSpecIso (.of (Localization.Away g))).hom
      (eG.inv.appTop ((Scheme.Opens.topIso U).inv ((polyChart i).appLE V U hgW f)))
  let hsec := IsLocalization.sec (Submonoid.powers g) fg
  let num : Polynomial ℂ := hsec.1
  let k : ℕ := hsec.2.2.choose
  have hden : (hsec.2.1 : Polynomial ℂ) = g ^ k := hsec.2.2.choose_spec.symm
  have hfrac : ∀ z : ℂ, Polynomial.eval z g ≠ 0 →
      ∃ hz : ⊤ ≤ (ptChart i z).1 ⁻¹ᵁ V,
        evalReg V f (ptChart i z) hz = Polynomial.eval z num / (Polynomial.eval z g) ^ k := by
    intro z hgz
    have hmem_z : (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom z))).base
        (IsLocalRing.closedPoint ℂ) ∈ U := by
      change g ∉ Ideal.comap (Polynomial.evalRingHom z) (IsLocalRing.maximalIdeal ℂ)
      rw [Ideal.mem_comap, Polynomial.coe_evalRingHom]
      exact fun hm => (IsLocalRing.mem_maximalIdeal _).mp hm (isUnit_iff_ne_zero.mpr hgz)
    have hzV : ⊤ ≤ (ptChart i z).1 ⁻¹ᵁ V := by
      intro p _
      have hp : p = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
      subst hp
      exact hgW hmem_z
    refine ⟨hzV, ?_⟩
    have hunit_g : ∀ s : Submonoid.powers g, IsUnit (Polynomial.evalRingHom z s.1) := by
      rintro ⟨_, m, rfl⟩
      simp [hgz]
    let evLoc : Localization.Away g →+* ℂ :=
      IsLocalization.lift (M := Submonoid.powers g) hunit_g
    have hmem_z' : ∀ p : Spec (.of ℂ),
        (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom z))).base p ∈ U :=
      fun p => by rw [Subsingleton.elim p (IsLocalRing.closedPoint ℂ)]; exact hmem_z
    have hlift_fg : evLoc fg = Polynomial.eval z num / (Polynomial.eval z g) ^ k := by
      have hmk : fg = IsLocalization.mk' (M := Submonoid.powers g) (Localization.Away g)
          num hsec.2 :=
        (IsLocalization.mk'_sec (M := Submonoid.powers g) (Localization.Away g) fg).symm
      change IsLocalization.lift (M := Submonoid.powers g) hunit_g fg = _
      rw [hmk, IsLocalization.lift_mk'_spec]
      simp only [hden, Polynomial.coe_evalRingHom, map_pow]
      exact (mul_div_cancel₀ _ (pow_ne_zero k hgz)).symm
    rw [← hlift_fg]
    let ev : Spec (.of ℂ) ⟶ Spec (.of (Polynomial ℂ)) :=
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom z))
    let evL : Spec (.of ℂ) ⟶ Spec (.of (Localization.Away g)) :=
      Spec.map (CommRingCat.ofHom evLoc)
    have hfac : evL ≫ eG.inv ≫ U.ι = ev := by
      have h1 : eG.inv ≫ U.ι =
          Spec.map (CommRingCat.ofHom (algebraMap (Polynomial ℂ) (Localization.Away g))) := by
        rw [← basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of (Polynomial ℂ)) g,
          Iso.inv_hom_id_assoc]
      rw [h1, ← Spec.map_comp]
      change Spec.map (CommRingCat.ofHom (evLoc.comp (algebraMap (Polynomial ℂ) (Localization.Away g)))) = ev
      congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro p
      exact IsLocalization.lift_eq (S := Localization.Away g) hunit_g p
    have happ : (ptChart i z).1.appLE V ⊤ hzV =
        (polyChart i).appLE V U hgW ≫ U.topIso.inv ≫ eG.inv.appTop ≫ evL.appTop := by
      have h1 : U.ι.appLE U ⊤ (by intro p _; exact p.2) = U.topIso.inv := by
        simp only [Scheme.Hom.appLE, Scheme.Opens.topIso_inv]
        change (Spec (.of (Polynomial ℂ))).presheaf.map (homOfLE _).op ≫
          (Spec (.of (Polynomial ℂ))).presheaf.map (homOfLE _).op =
          (Spec (.of (Polynomial ℂ))).presheaf.map _
        rw [← Functor.map_comp]; rfl
      have h2 : (evL ≫ eG.inv).appLE ⊤ ⊤ le_top = eG.inv.appTop ≫ evL.appTop :=
        (Scheme.Hom.appLE_comp_appLE evL eG.inv ⊤ ⊤ ⊤ le_top le_top).symm
      have heq : (evL ≫ eG.inv) ≫ U.ι = ev := (Category.assoc _ _ _).trans hfac
      have h3 : ((evL ≫ eG.inv) ≫ U.ι).appLE U ⊤ (by rw [heq]; exact fun p _ => hmem_z' p) =
          U.topIso.inv ≫ eG.inv.appTop ≫ evL.appTop := by
        have hc := Scheme.Hom.appLE_comp_appLE (evL ≫ eG.inv) U.ι U ⊤ ⊤
          (by intro p _; exact p.2) le_top
        rw [h1, h2] at hc
        exact hc.symm
      have h3' : ev.appLE U ⊤ (fun p _ => hmem_z' p) =
          U.topIso.inv ≫ eG.inv.appTop ≫ evL.appTop := by
        have hcongr : ((evL ≫ eG.inv) ≫ U.ι).appLE U ⊤ (by rw [heq]; exact fun p _ => hmem_z' p) =
            ev.appLE U ⊤ (fun p _ => hmem_z' p) := by
          congr 1
        exact hcongr.symm.trans h3
      have h4 := Scheme.Hom.appLE_comp_appLE ev (polyChart i) V U ⊤ hgW (fun p _ => hmem_z' p)
      rw [h3'] at h4
      exact h4.symm
    dsimp [evalReg, fg]
    change (Scheme.ΓSpecIso (.of ℂ)).hom ((ptChart i z).1.appLE V ⊤ hzV f) = _
    rw [happ]
    have hnat : (evL.appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom) =
        (Scheme.ΓSpecIso (.of (Localization.Away g))).hom ≫ CommRingCat.ofHom evLoc :=
      Scheme.ΓSpecIso_naturality (CommRingCat.ofHom evLoc)
    have hnat_apply := congrArg (fun k : Γ(Spec (.of (Localization.Away g)), ⊤) ⟶ CommRingCat.of ℂ =>
      k (eG.inv.appTop (U.topIso.inv ((polyChart i).appLE V U hgW f)))) hnat
    exact hnat_apply
  have hcont_poly : ∀ p : Polynomial ℂ, Continuous (fun z : ℂ => Polynomial.eval z p) := by
    intro p
    induction p using Polynomial.induction_on with
    | C c => simpa only [Polynomial.eval_C] using continuous_const
    | add p q hp hq =>
      have : (fun z : ℂ => Polynomial.eval z (p + q)) = fun z => Polynomial.eval z p + Polynomial.eval z q :=
        funext fun z => Polynomial.eval_add
      rw [this]; exact hp.add hq
    | monomial n c _ =>
      have : (fun z : ℂ => Polynomial.eval z (Polynomial.C c * Polynomial.X ^ (n + 1))) =
          fun z => c * z ^ (n + 1) :=
        funext fun z => by simp [Polynomial.eval_mul, Polynomial.eval_pow]
      rw [this]; exact continuous_const.mul (continuous_id.pow (n + 1))
  have hcont : ContinuousAt (fun z : ℂ => Polynomial.eval z num / (Polynomial.eval z g) ^ k) z₀ :=
    (hcont_poly num).continuousAt.div
      ((hcont_poly g).continuousAt.pow k) (pow_ne_zero k hgz₀_ne)
  have hval₀' : Polynomial.eval z₀ num / (Polynomial.eval z₀ g) ^ k ∈ O := by
    obtain ⟨hz₀', heq⟩ := hfrac z₀ hgz₀_ne
    rwa [← heq]
  have hopen1 : IsOpen {z : ℂ | Polynomial.eval z g ≠ 0} :=
    isOpen_ne.preimage (hcont_poly g)
  have hnhds1 : {z : ℂ | Polynomial.eval z g ≠ 0} ∈ 𝓝 z₀ := hopen1.mem_nhds hgz₀_ne
  have hnhds2 : (fun z : ℂ => Polynomial.eval z num / (Polynomial.eval z g) ^ k) ⁻¹' O ∈ 𝓝 z₀ :=
    hcont.preimage_mem_nhds (hO.mem_nhds hval₀')
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hnhds1 hnhds2)
  refine ⟨ε, hε, fun z hz => ?_⟩
  obtain ⟨hgz, hvalz⟩ := hball hz
  obtain ⟨hzV, heq⟩ := hfrac z hgz
  exact ⟨hzV, heq ▸ hvalz⟩

/-- `p1Equiv : OnePoint ℂ → ComplexPts sP1` is continuous. -/
private lemma continuous_p1Equiv : Continuous p1Equiv := by
  rw [continuous_def]
  intro U hU
  by_cases hinf : OnePoint.infty ∈ p1Equiv ⁻¹' U
  · rw [OnePoint.isOpen_iff_of_mem' hinf]
    refine ⟨?_, (continuous_ptChart 1).isOpen_preimage U hU⟩
    have h0 : (0 : ℂ) ∈ pt0 ⁻¹' U := hinf
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ((continuous_ptChart 0).isOpen_preimage U hU) 0 h0
    have hclosed : IsClosed (pt1 ⁻¹' U)ᶜ := ((continuous_ptChart 1).isOpen_preimage U hU).isClosed_compl
    have hsub : (pt1 ⁻¹' U)ᶜ ⊆ Metric.closedBall (0 : ℂ) r⁻¹ := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hlt
      push Not at hlt
      have hz0 : z ≠ 0 := by
        intro hz0; subst hz0; simp at hlt; linarith [inv_pos.mpr hr]
      have hinv : z⁻¹ ∈ Metric.ball (0 : ℂ) r := by
        rw [Metric.mem_ball, dist_zero_right, norm_inv]
        exact (inv_lt_comm₀ (norm_pos_iff.mpr hz0) hr).mpr hlt
      have hmem0 : pt0 z⁻¹ ∈ U := hball hinv
      rw [← pt1_eq_pt0 (mul_inv_cancel₀ hz0)] at hmem0
      exact hz hmem0
    exact (isCompact_closedBall (0 : ℂ) r⁻¹).of_isClosed_subset hclosed hsub
  · rw [OnePoint.isOpen_iff_of_notMem hinf]
    exact (continuous_ptChart 1).isOpen_preimage U hU

/-- `p1Equiv : OnePoint ℂ → ComplexPts sP1` is an open map. -/
private lemma isOpenMap_p1Equiv : IsOpenMap p1Equiv := by
  intro A hA
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨y, hyA, rfl⟩
  cases y with
  | coe z =>
    have hA1 : IsOpen (OnePoint.some ⁻¹' A) := OnePoint.continuous_coe.isOpen_preimage A hA
    let O : Set ℂ := OnePoint.some ⁻¹' A
    let S : Set (ComplexPts sP1) :=
      {q | ∃ hq : ⊤ ≤ q.1 ⁻¹ᵁ (polyChart 1).opensRange,
        evalReg (polyChart 1).opensRange (chartCoordReg 1) q hq ∈ O}
    refine ⟨S, ?_,
      TopologicalSpace.isOpen_generateFrom_of_mem
        ⟨(polyChart 1).opensRange, chartCoordReg 1, O, hA1, rfl⟩, ?_⟩
    · rintro q ⟨hq, hval⟩
      have hmem : q.1.base (IsLocalRing.closedPoint ℂ) ∈ chartOpen 1 := by
        rw [← polyChart_opensRange 1]; exact hq trivial
      obtain ⟨z', rfl⟩ := exists_ptChart_of_mem_chartOpen 1 q hmem
      obtain ⟨hq', hval'⟩ := evalReg_chartCoordReg 1 z'
      have hz' : z' ∈ O := by rwa [← hval']
      exact ⟨some z', hz', rfl⟩
    · obtain ⟨hz, hval⟩ := evalReg_chartCoordReg 1 z
      refine ⟨hz, ?_⟩
      change evalReg (polyChart 1).opensRange (chartCoordReg 1) (ptChart 1 z) hz ∈ O
      rwa [hval]
  | infty =>
    have hcomp : IsCompact (OnePoint.some ⁻¹' A)ᶜ :=
      (OnePoint.isOpen_iff_of_mem' hyA).mp hA |>.1
    obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : ℂ)
    let R' : ℝ := max R 0 + 1
    have hR'_pos : 0 < R' := by positivity
    let O : Set ℂ := Metric.ball (0 : ℂ) R'⁻¹
    let S : Set (ComplexPts sP1) :=
      {q | ∃ hq : ⊤ ≤ q.1 ⁻¹ᵁ (polyChart 0).opensRange,
        evalReg (polyChart 0).opensRange (chartCoordReg 0) q hq ∈ O}
    refine ⟨S, ?_,
      TopologicalSpace.isOpen_generateFrom_of_mem
        ⟨(polyChart 0).opensRange, chartCoordReg 0, O, Metric.isOpen_ball, rfl⟩, ?_⟩
    · rintro q ⟨hq, hval⟩
      have hmem : q.1.base (IsLocalRing.closedPoint ℂ) ∈ chartOpen 0 := by
        rw [← polyChart_opensRange 0]; exact hq trivial
      obtain ⟨w, rfl⟩ := exists_ptChart_of_mem_chartOpen 0 q hmem
      obtain ⟨hq', hval'⟩ := evalReg_chartCoordReg 0 w
      have hw : w ∈ O := by rwa [← hval']
      by_cases hw0 : w = 0
      · subst hw0; exact ⟨OnePoint.infty, hyA, rfl⟩
      · have hw_lt : ‖w‖ < R'⁻¹ := by simpa [O, Metric.mem_ball, dist_zero_right] using hw
        have hwinv_gt : R' < ‖w⁻¹‖ := by
          rw [norm_inv]
          exact (lt_inv_comm₀ (norm_pos_iff.mpr hw0) hR'_pos).mp hw_lt
        have hwinv_mem : w⁻¹ ∈ OnePoint.some ⁻¹' A := by
          by_contra hnot
          have hle : ‖w⁻¹‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hnot
          linarith [le_max_left R 0]
        exact ⟨some w⁻¹, hwinv_mem, pt1_eq_pt0 (inv_mul_cancel₀ hw0)⟩
    · obtain ⟨h0, hval⟩ := evalReg_chartCoordReg 0 0
      refine ⟨h0, ?_⟩
      change evalReg (polyChart 0).opensRange (chartCoordReg 0) (ptChart 0 0) h0 ∈ O
      rw [hval]; simpa [O, Metric.mem_ball] using inv_pos.mpr hR'_pos

/-- The analytic homeomorphism `OnePoint ℂ ≃ₜ ComplexPts sP1`. -/
private noncomputable def p1Homeo : OnePoint ℂ ≃ₜ ComplexPts sP1 where
  toEquiv := p1Equiv
  continuous_toFun := continuous_p1Equiv
  continuous_invFun := by
    rw [continuous_def]
    intro A hA
    have : p1Equiv.invFun ⁻¹' A = p1Equiv '' A := p1Equiv.image_eq_preimage_symm A |>.symm
    rw [this]
    exact isOpenMap_p1Equiv A hA

/-! ### Section 4D: Action of `transMor` on `OnePoint ℂ`, joint continuity, and tube lemma -/

private noncomputable def transAway1 (t : ℂ) : Away 𝒜 (X 1) →+* Away 𝒜 (X 1) :=
  HomogeneousLocalization.map (transGradedHom t) (by
    rintro _ ⟨k, rfl⟩
    exact ⟨k, by rw [map_pow]; simp [transGradedHom]⟩)

private lemma awayι_comp_transMor (t : ℂ) :
    Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one' ≫
        Proj.map (transGradedHom t) (irrelevant_le_map_trans t) =
      Spec.map (CommRingCat.ofHom (transAway1 t)) ≫
        Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one' := by
  have hfX1 : transGradedHom t (X 1) = X 1 := by simp [transGradedHom]
  have h := Proj.awayι_comp_map (transGradedHom t) (irrelevant_le_map_trans t)
    zero_lt_one' (X 1) (X_mem_one 1)
  have hgen : ∀ (g : R) (hg : g ∈ 𝒜 1) (he : g = X 1)
      (hcomap : Submonoid.powers (X 1 : R) ≤ (Submonoid.powers g).comap (transGradedHom t))
      (hcomp : Proj.awayι 𝒜 g hg zero_lt_one' ≫
          Proj.map (transGradedHom t) (irrelevant_le_map_trans t) =
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map (transGradedHom t) hcomap)) ≫
          Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one'),
      Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one' ≫
          Proj.map (transGradedHom t) (irrelevant_le_map_trans t) =
        Spec.map (CommRingCat.ofHom (transAway1 t)) ≫
          Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one' := by
    intro g hg he hcomap hcomp
    subst he
    exact hcomp
  exact hgen (transGradedHom t (X 1)) ((transGradedHom t).map_mem (X_mem_one 1)) hfX1 _ h

private lemma transMor_pt1 (t z : ℂ) : mapComplexPts (transMor t) (pt1 z) = pt1 (z + t) := by
  have hstep := awayι_comp_transMor t
  apply Subtype.ext
  have hlhs : (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom z)) ≫
      (Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom) ≫
        Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one')) ≫
        Proj.map (transGradedHom t) (irrelevant_le_map_trans t) =
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom z)) ≫
        Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom) ≫
        (Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one' ≫
          Proj.map (transGradedHom t) (irrelevant_le_map_trans t)) := by
    rw [Category.assoc, Category.assoc]
  change (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom z)) ≫
      (Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom) ≫
        Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one')) ≫
        Proj.map (transGradedHom t) (irrelevant_le_map_trans t) =
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (z + t))) ≫
      (Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom) ≫
        Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one')
  rw [hlhs, hstep]
  have hrhs1 : Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom z)) ≫
      Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom (transAway1 t)) ≫
        Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one') =
      ((Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom z)) ≫
        Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom)) ≫
        Spec.map (CommRingCat.ofHom (transAway1 t))) ≫
        Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one' := by
    rw [Category.assoc, Category.assoc]
  rw [hrhs1, ← Category.assoc]
  rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1; congr 1; apply CommRingCat.hom_ext
  apply RingHom.ext; intro x
  rw [← away1EquivPoly.symm_apply_apply x]
  set p := away1EquivPoly x
  change Polynomial.eval z (away1EquivPoly (transAway1 t (away1EquivPoly.symm p))) =
    Polynomial.eval (z + t) (away1EquivPoly (away1EquivPoly.symm p))
  rw [RingEquiv.apply_symm_apply]
  induction p using Polynomial.induction_on with
  | C c =>
    have hc : away1EquivPoly.symm (Polynomial.C c) =
        fromZeroRingHom 𝒜 (Submonoid.powers (X 1 : R)) (algebraMap ℂ (𝒜 0) c) :=
      Polynomial.eval₂_C _ _
    have hL : transAway1 t
        (fromZeroRingHom 𝒜 (Submonoid.powers (X 1 : R)) (algebraMap ℂ (𝒜 0) c)) =
        fromZeroRingHom 𝒜 (Submonoid.powers (X 1 : R)) (algebraMap ℂ (𝒜 0) c) := by
      apply HomogeneousLocalization.val_injective
      change (HomogeneousLocalization.map (transGradedHom t) _ (HomogeneousLocalization.mk
        { deg := 0, num := algebraMap ℂ (𝒜 0) c, den := 1, den_mem := Submonoid.one_mem _ })).val = _
      rw [HomogeneousLocalization.map_mk]
      simp [HomogeneousLocalization.val_mk, map_one, transGradedHom]
      rfl
    rw [hc, hL, away1EquivPoly_const]; simp
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | monomial n c ih =>
    have hX : away1EquivPoly.symm Polynomial.X = zCoord := Polynomial.eval₂_X _ _
    have hmapX : transAway1 t zCoord =
        zCoord + fromZeroRingHom 𝒜 (Submonoid.powers (X 1 : R)) (algebraMap ℂ (𝒜 0) t) := by
      apply HomogeneousLocalization.val_injective
      change (HomogeneousLocalization.map (transGradedHom t) _ zCoord).val = _
      rw [show zCoord = HomogeneousLocalization.mk
        { deg := 1, num := ⟨X 0, X_mem_one 0⟩, den := ⟨X 1, X_mem_one 1⟩,
          den_mem := (⟨1, pow_one _⟩ : (X 1 : R) ∈ Submonoid.powers (X 1 : R)) } from rfl,
        HomogeneousLocalization.map_mk]
      have h0 : transGradedHom t (X 0) = X 0 + C t * X 1 := by simp [transGradedHom]
      have h1 : transGradedHom t (X 1) = X 1 := by simp [transGradedHom]
      rw [HomogeneousLocalization.val_add, HomogeneousLocalization.val_mk]
      change Localization.mk (transGradedHom t (X 0)) ⟨transGradedHom t (X 1), _⟩ =
        Localization.mk (X 0) ⟨X 1, _⟩ + Localization.mk (C t) 1
      rw [Localization.add_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp [h0, h1]; ring⟩
    have hz : Polynomial.eval z (away1EquivPoly
        (transAway1 t (away1EquivPoly.symm Polynomial.X))) = z + t := by
      rw [hX, hmapX, map_add, away1EquivPoly_zCoord, away1EquivPoly_const]; simp
    have hmul : Polynomial.C c * Polynomial.X ^ (n + 1) =
        (Polynomial.C c * Polynomial.X ^ n) * Polynomial.X := by ring
    rw [hmul, map_mul (away1EquivPoly.symm), map_mul (transAway1 t),
        map_mul away1EquivPoly, Polynomial.eval_mul, Polynomial.eval_mul, ih, hz]
    simp

private lemma transMor_pt0_zero (t : ℂ) : mapComplexPts (transMor t) (pt0 0) = pt0 0 := by
  by_contra hne
  have hmem1 : (mapComplexPts (transMor t) (pt0 0)).1.base (IsLocalRing.closedPoint ℂ) ∈ chartOpen 1 := by
    by_contra hnot
    have h0 := (mem_chartOpen_or _).resolve_left hnot
    obtain ⟨w, hw⟩ := exists_ptChart_of_mem_chartOpen 0 _ h0
    by_cases hw0 : w = 0
    · subst hw0; exact hne hw
    · apply hnot
      have hw' : mapComplexPts (transMor t) (pt0 0) = pt1 w⁻¹ :=
        hw.trans (pt1_eq_pt0 (inv_mul_cancel₀ hw0)).symm
      rw [hw']
      exact ptChart_mem_chartOpen 1 w⁻¹
  obtain ⟨z, hz⟩ := exists_ptChart_of_mem_chartOpen 1 _ hmem1
  have hinv : mapComplexPts (transMor (-t)) (pt1 z) = pt0 0 := by
    change mapComplexPts (transMor (-t)) (ptChart 1 z) = pt0 0
    rw [← hz]
    apply Subtype.ext
    change ((pt0 0).1 ≫ (transMor t).1) ≫ (transMor (-t)).1 = (pt0 0).1
    rw [Category.assoc, transMor_comp, add_neg_cancel, transMor_zero, Category.comp_id]
  rw [transMor_pt1] at hinv
  exact pt1_ne_pt0_zero (z + -t) hinv

private def transOnePoint (t : ℂ) : OnePoint ℂ → OnePoint ℂ
  | some z => some (z + t)
  | OnePoint.infty => OnePoint.infty

private lemma p1Homeo_transMor (t : ℂ) (y : OnePoint ℂ) :
    p1Homeo.symm (mapComplexPts (transMor t) (p1Homeo y)) = transOnePoint t y := by
  apply p1Homeo.injective
  rw [Homeomorph.apply_symm_apply]
  cases y with
  | coe z => exact transMor_pt1 t z
  | infty => exact transMor_pt0_zero t

private lemma continuous_transOnePoint :
    Continuous (fun p : ℂ × OnePoint ℂ => transOnePoint p.1 p.2) := by
  rw [continuous_def]
  intro A hA
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨t₀, y₀⟩ hmem
  cases y₀ with
  | coe z₀ =>
    have hA1 : IsOpen (OnePoint.some ⁻¹' A) := OnePoint.continuous_coe.isOpen_preimage A hA
    have hopen : IsOpen ((fun p : ℂ × ℂ => p.2 + p.1) ⁻¹' (OnePoint.some ⁻¹' A)) :=
      hA1.preimage (continuous_snd.add continuous_fst)
    obtain ⟨U, V, hU, hV, ht₀, hz₀, hUV⟩ := isOpen_prod_iff.mp hopen t₀ z₀ hmem
    refine ⟨U ×ˢ (OnePoint.some '' V), ?_,
      hU.prod (OnePoint.isOpenEmbedding_coe.isOpenMap V hV), ⟨ht₀, z₀, hz₀, rfl⟩⟩
    rintro ⟨t, y⟩ ⟨ht, z, hz, rfl⟩
    exact hUV (Set.mk_mem_prod ht hz)
  | infty =>
    have hcomp : IsCompact (OnePoint.some ⁻¹' A)ᶜ :=
      (OnePoint.isOpen_iff_of_mem' hmem).mp hA |>.1
    obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : ℂ)
    let M : ℝ := max R 0 + ‖t₀‖ + 1
    let U : Set ℂ := Metric.ball t₀ 1
    let V : Set (OnePoint ℂ) := (OnePoint.some '' Metric.closedBall (0 : ℂ) M)ᶜ
    have hV : IsOpen V :=
      (isCompact_closedBall (0 : ℂ) M |>.image OnePoint.continuous_coe).isClosed.isOpen_compl
    have hinfV : (OnePoint.infty : OnePoint ℂ) ∈ V := by rintro ⟨z, _, hz⟩; cases hz
    refine ⟨U ×ˢ V, ?_, Metric.isOpen_ball.prod hV, ⟨Metric.mem_ball_self zero_lt_one, hinfV⟩⟩
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    cases y with
    | infty => exact hmem
    | coe z =>
      have hz_gt : M < ‖z‖ := by
        by_contra hle; push Not at hle
        exact hy ⟨z, by simpa [Metric.mem_closedBall, dist_zero_right] using hle, rfl⟩
      have ht_lt : ‖t - t₀‖ < 1 := by simpa [U, Metric.mem_ball, dist_eq_norm] using ht
      have ht_bound : ‖t‖ < ‖t₀‖ + 1 := by
        have := norm_add_le (t - t₀) t₀
        simp only [sub_add_cancel] at this
        linarith
      have hzt_gt : R < ‖z + t‖ := by
        have htri : ‖z‖ - ‖t‖ ≤ ‖z + t‖ := by
          have := norm_sub_le (z + t) t
          simp only [add_sub_cancel_right] at this
          linarith
        linarith [le_max_left R 0]
      by_contra hnot
      have hle : ‖z + t‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hnot
      linarith

/-- Joint continuity of `(t, x) ↦ mapComplexPts (transMor t) x`. -/
theorem continuous_transMor_eval :
    Continuous (fun p : ℂ × ComplexPts sP1 => mapComplexPts (transMor p.1) p.2) := by
  have heq : (fun p : ℂ × ComplexPts sP1 => mapComplexPts (transMor p.1) p.2) =
      fun p => p1Homeo (transOnePoint p.1 (p1Homeo.symm p.2)) := by
    funext ⟨t, x⟩
    rw [← p1Homeo_transMor t (p1Homeo.symm x), Homeomorph.apply_symm_apply,
      Homeomorph.apply_symm_apply]
  rw [heq]
  exact p1Homeo.continuous.comp
    (continuous_transOnePoint.comp (continuous_fst.prodMk (p1Homeo.symm.continuous.comp continuous_snd)))

private lemma isOpen_preimage_mapsTo {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (eval : α × β → β) (heval : Continuous eval)
    (K V : Set β) (hK : IsCompact K) (hV : IsOpen V) :
    IsOpen {a : α | Set.MapsTo (fun b => eval (a, b)) K V} := by
  rw [isOpen_iff_forall_mem_open]
  intro a₀ ha₀
  have hsub : ({a₀} : Set α) ×ˢ K ⊆ eval ⁻¹' V := by
    rintro ⟨a, b⟩ ⟨rfl, hb⟩
    exact ha₀ hb
  obtain ⟨U, U', hU, _, ha₀U, hKU', hUU'⟩ :=
    generalized_tube_lemma isCompact_singleton hK (heval.isOpen_preimage V hV) hsub
  exact ⟨U, fun a ha b hb => hUU' (Set.mk_mem_prod ha (hKU' hb)), hU, ha₀U rfl⟩

/-- Continuity of `transMor : ℂ → OverCMor sP1 sP1` in the compact-open topology `overCMorTop`. -/
theorem continuous_transMor : Continuous transMor := by
  refine continuous_def.mpr fun W hW => ?_
  induction hW with
  | basic S hS =>
    rcases hS with ⟨K, V, hK, hV, rfl⟩
    exact isOpen_preimage_mapsTo (fun p => mapComplexPts (transMor p.1) p.2)
      continuous_transMor_eval K V hK hV
  | univ => exact isOpen_univ
  | inter _ _ _ _ ih1 ih2 => exact ih1.inter ih2
  | sUnion _ _ ih =>
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun S hS => ih S hS

/-- **Step 4 main theorem:** For every open neighborhood `W` of `id : ℙ¹_ℂ ⟶ ℙ¹_ℂ` in
`overCMorTop`, there exists `ε > 0` such that `∀ t : ℂ, ‖t‖ < ε → transMor t ∈ W`. -/
theorem transMor_mem_nhds_id (W : Set (OverCMor sP1 sP1))
    (hW : IsOpen W) (hid : (⟨𝟙 P1, Category.id_comp sP1⟩ : OverCMor sP1 sP1) ∈ W) :
    ∃ ε > 0, ∀ t : ℂ, ‖t‖ < ε → transMor t ∈ W := by
  have h0 : (0 : ℂ) ∈ transMor ⁻¹' W := by
    show transMor 0 ∈ W
    rwa [transMor_zero']
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (continuous_transMor.isOpen_preimage W hW) 0 h0
  exact ⟨ε, hε, fun t ht => hball (by simpa [Metric.mem_ball, dist_zero_right] using ht)⟩

end Sec4

/-! ### Sections 5-6: Etale point and Nakayama parity contradiction -/

namespace Sec56

noncomputable abbrev P1 : Scheme.{0} := projC 1
noncomputable abbrev sP1 : P1 ⟶ baseC := projCStruct 1

/-- Squaring endomorphism `T ↦ T^2` of `ℂ[T]`. -/
noncomputable def polySq : Polynomial ℂ →+* Polynomial ℂ :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 2)

/-- Translation endomorphism `T ↦ T + t` of `ℂ[T]`. -/
noncomputable def polyShift (t : ℂ) : Polynomial ℂ →+* Polynomial ℂ :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + Polynomial.C t)

/-- The `ℂ`-point `Spec ℂ ⟶ Spec ℂ[T]` corresponding to `a : ℂ` (evaluation at `a`). -/
noncomputable def cPtPoly (a : ℂ) : baseC ⟶ Spec (.of (Polynomial ℂ)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))

/-- The maximal ideal `(T - a)` as a point of `Spec ℂ[T]`. -/
noncomputable def polyPt (a : ℂ) : PrimeSpectrum (Polynomial ℂ) :=
  ⟨Ideal.span {Polynomial.X - Polynomial.C a},
    ((Ideal.span_singleton_prime (Polynomial.X_sub_C_ne_zero a)).mpr
      (Polynomial.irreducible_X_sub_C a).prime)⟩

lemma polyPt_isMaximal (a : ℂ) : (polyPt a).asIdeal.IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (Polynomial.irreducible_X_sub_C a).prime.irreducible

lemma mem_polyPt_iff (a : ℂ) (p : Polynomial ℂ) :
    p ∈ (polyPt a).asIdeal ↔ p.eval a = 0 := by
  change p ∈ Ideal.span {Polynomial.X - Polynomial.C a} ↔ p.eval a = 0
  rw [Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]

lemma cPtPoly_base_eq (a : ℂ) (x : baseC) :
    (cPtPoly a).base x = polyPt a := by
  have hx : x.asIdeal = ⊥ :=
    (Ideal.eq_bot_or_top x.asIdeal).resolve_right x.isPrime.ne_top
  apply PrimeSpectrum.ext
  ext p
  change Polynomial.eval a p ∈ x.asIdeal ↔ p ∈ (polyPt a).asIdeal
  rw [hx, Ideal.mem_bot, mem_polyPt_iff]

lemma polySq_X : polySq Polynomial.X = Polynomial.X ^ 2 := by
  simp [polySq]

lemma polySq_eval_zero (p : Polynomial ℂ) : (polySq p).eval 0 = p.eval 0 := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp [map_add, Polynomial.eval_add, ha, hb]
  | monomial n c =>
    cases n with
    | zero => simp [polySq]
    | succ k => simp [polySq, Polynomial.eval_monomial]

lemma polyShift_eval (t a : ℂ) (p : Polynomial ℂ) :
    (polyShift t p).eval a = p.eval (a + t) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
  | monomial n c => simp [polyShift, Polynomial.eval_monomial]

lemma cPtPoly_comp_polyShift (t : ℂ) :
    cPtPoly (-t) ≫ Spec.map (CommRingCat.ofHom (polyShift t)) = cPtPoly 0 := by
  change Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (-t))) ≫
    Spec.map (CommRingCat.ofHom (polyShift t)) =
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  change (polyShift t p).eval (-t) = p.eval 0
  rw [polyShift_eval, neg_add_cancel]

/-- Every open subset of `Spec ℂ[T]` is a principal basic open `D(f)`. -/
lemma spec_poly_open_eq_basicOpen (V : Set (PrimeSpectrum (Polynomial ℂ))) (hV : IsOpen V) :
    ∃ f : Polynomial ℂ, V = (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum (Polynomial ℂ))) := by
  obtain ⟨S, hS⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hV.isClosed_compl
  obtain ⟨f, hf⟩ := (inferInstance : S.IsPrincipal).principal
  refine ⟨f, ?_⟩
  ext p
  change p ∈ V ↔ f ∉ p.asIdeal
  rw [← not_iff_not, not_not, ← Set.mem_compl_iff, hS, PrimeSpectrum.mem_zeroLocus]
  change S ≤ p.asIdeal ↔ f ∈ p.asIdeal
  rw [hf, Ideal.span_singleton_le_iff_mem]

/-- A nonzero polynomial over `ℂ` does not vanish identically on any open disk `{a : ℂ | ‖a‖ < ε}`. -/
lemma exists_small_nonroot {f : Polynomial ℂ} (hf : f ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℂ, ‖a‖ < ε ∧ f.eval a ≠ 0 := by
  have hfin : (f.roots.toFinset : Set ℂ).Finite := f.roots.toFinset.finite_toSet
  have hinf : ({a : ℂ | ‖a‖ < ε}).Infinite := by
    let g : ℕ → ℂ := fun n => ((ε / ((n : ℝ) + 2) : ℝ) : ℂ)
    have hginj : Function.Injective g := by
      intro m n hmn
      have hr : ε / ((m : ℝ) + 2) = ε / ((n : ℝ) + 2) :=
        Complex.ofReal_injective hmn
      have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hden : (m : ℝ) + 2 = (n : ℝ) + 2 := by
        field_simp [hm.ne', hn.ne', hε.ne'] at hr
        linarith
      exact_mod_cast (by linarith : (m : ℝ) = (n : ℝ))
    have hsub : Set.range g ⊆ {a : ℂ | ‖a‖ < ε} := by
      rintro _ ⟨n, rfl⟩
      simp only [Set.mem_ofPred_eq, g, Complex.norm_real, Real.norm_eq_abs]
      have hd : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      rw [abs_of_pos (div_pos hε hd)]
      exact div_lt_self hε (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact (Set.infinite_range_of_injective hginj).mono hsub
  obtain ⟨a, ha_disk, ha_nroot⟩ := (hinf.sdiff hfin).nonempty
  refine ⟨a, ha_disk, ?_⟩
  intro hev
  apply ha_nroot
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hf]
  exact hev

/-- Helper: given a `ℂ`-algebra `A` of finite type and a maximal ideal `𝔪` of `A`,
the quotient `A ⧸ 𝔪` is isomorphic to `ℂ` as a `ℂ`-algebra, giving a `ℂ`-algebra hom `A →ₐ[ℂ] ℂ`
whose kernel is `𝔪`. -/
lemma exists_algHom_ℂ_of_isMaximal {A : Type} [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] (𝔪 : Ideal A) (h𝔪 : 𝔪.IsMaximal) :
    ∃ ψ : A →ₐ[ℂ] ℂ, RingHom.ker ψ.toRingHom = 𝔪 := by
  let _ : Field (A ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have _ : Algebra.FiniteType ℂ (A ⧸ 𝔪) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ 𝔪) Ideal.Quotient.mk_surjective
  have _ : Module.Finite ℂ (A ⧸ 𝔪) :=
    finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ 𝔪)
  have _ : Algebra.IsIntegral ℂ (A ⧸ 𝔪) := Algebra.IsIntegral.of_finite ℂ (A ⧸ 𝔪)
  have hbij : Function.Bijective (algebraMap ℂ (A ⧸ 𝔪)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := A ⧸ 𝔪)
  let e : ℂ ≃ₐ[ℂ] (A ⧸ 𝔪) := AlgEquiv.ofBijective (Algebra.ofId ℂ (A ⧸ 𝔪)) hbij
  let ψ : A →ₐ[ℂ] ℂ := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ 𝔪)
  refine ⟨ψ, ?_⟩
  ext x
  change e.symm (Ideal.Quotient.mk 𝔪 x) = 0 ↔ x ∈ 𝔪
  rw [map_eq_zero_iff e.symm e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]

/-- Helper: given a finite-type ring hom `φ : ℂ[T] →+* A` and a point `x : Spec A`
lying over `polyPt a`, there is a `ℂ`-point `u : baseC ⟶ Spec A` such that
`u ≫ Spec.map φ = cPtPoly a` and `u ≫ Spec.map (φ.comp C) = 𝟙 baseC`. -/
lemma exists_cPoint_spec_over_polyPt {A : Type} [CommRing A]
    (φ : Polynomial ℂ →+* A) (hft : φ.FiniteType)
    (a : ℂ) (x : Spec (.of A))
    (hx : (Spec.map (CommRingCat.ofHom φ)).base x = polyPt a) :
    ∃ u : baseC ⟶ Spec (.of A),
      u ≫ Spec.map (CommRingCat.ofHom φ) = cPtPoly a ∧
      u ≫ Spec.map (CommRingCat.ofHom (φ.comp Polynomial.C)) = 𝟙 baseC := by
  let _ : Algebra ℂ A := (φ.comp Polynomial.C).toAlgebra
  have hC_ft : (Polynomial.C : ℂ →+* Polynomial ℂ).FiniteType := by
    rw [show (Polynomial.C : ℂ →+* Polynomial ℂ) = algebraMap ℂ (Polynomial ℂ) from rfl]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have _ : Algebra.FiniteType ℂ A :=
    RingHom.finiteType_algebraMap.mp (hft.comp hC_ft)
  obtain ⟨𝔪, h𝔪_max, hle⟩ := Ideal.exists_le_maximal x.asIdeal x.isPrime.ne_top
  obtain ⟨ψ, hker⟩ := exists_algHom_ℂ_of_isMaximal 𝔪 h𝔪_max
  have hψ_C : ∀ c : ℂ, ψ (φ (Polynomial.C c)) = c := fun c => ψ.commutes c
  have hX_mem : φ (Polynomial.X - Polynomial.C a) ∈ 𝔪 := by
    apply hle
    have hx' : Polynomial.X - Polynomial.C a ∈
        ((Spec.map (CommRingCat.ofHom φ)).base x).asIdeal := by
      rw [hx, mem_polyPt_iff]
      simp
    exact hx'
  have hψ_X : ψ (φ Polynomial.X) = a := by
    have h0 : ψ.toRingHom (φ (Polynomial.X - Polynomial.C a)) = 0 := by
      rw [← RingHom.mem_ker, hker]
      exact hX_mem
    change ψ (φ (Polynomial.X - Polynomial.C a)) = 0 at h0
    rw [map_sub, map_sub, hψ_C] at h0
    exact sub_eq_zero.mp h0
  have hcomp : ψ.toRingHom.comp φ = Polynomial.evalRingHom a := by
    apply Polynomial.ringHom_ext
    · intro c; simp [RingHom.comp_apply, hψ_C c]
    · simp [RingHom.comp_apply, hψ_X]
  refine ⟨Spec.map (CommRingCat.ofHom ψ.toRingHom), ?_, ?_⟩
  · change Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom φ) =
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact hcomp
  · change Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (φ.comp Polynomial.C)) = 𝟙 (Spec (CommRingCat.of ℂ))
    rw [← Spec.map_comp]
    have hid : ψ.toRingHom.comp (φ.comp Polynomial.C) = RingHom.id ℂ := by
      apply RingHom.ext
      intro c
      exact hψ_C c
    change Spec.map (CommRingCat.ofHom (ψ.toRingHom.comp (φ.comp Polynomial.C))) = 𝟙 _
    rw [hid]
    exact Spec.map_id (CommRingCat.of ℂ)

/-- **Step 5**: Given any connected quasi-projective complex variety `U` and any étale
`ℂ`-morphism `h : U ⟶ ℙ¹_ℂ`, and any `ε > 0`, there exist `t : ℂ` with `‖t‖ < ε`
and a `ℂ`-point `u : U(ℂ)` such that `u ≫ h` maps to `-t` on the affine chart `D₊(x₁) ≅ 𝔸¹_ℂ`. -/
theorem exists_cpoint_over_small_disk
    (U : Scheme.{0}) (sU : U ⟶ baseC) (hU : IsConnQuasiProjVariety U sU)
    (h : OverCMor sU sP1) (hh : Etale h.1)
    (polyChart1 : Spec (.of (Polynomial ℂ)) ⟶ P1) [IsOpenImmersion polyChart1]
    (hchart_struct : polyChart1 ≫ sP1 = Spec.map (CommRingCat.ofHom Polynomial.C))
    [IrreducibleSpace P1]
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (t : ℂ) (u : ComplexPts sU),
      ‖t‖ < ε ∧ u.1 ≫ h.1 = cPtPoly (-t) ≫ polyChart1 := by
  have _ : Etale h.1 := hh
  have _ : ConnectedSpace U := hU.2.1
  -- `h.1` is étale, hence universally open, so its range is a nonempty open subset of `P1`.
  have hrange_open : IsOpen (Set.range h.1.base) := h.1.isOpenMap.isOpen_range
  have hrange_ne : (Set.range h.1.base).Nonempty := Set.range_nonempty h.1.base
  -- `range polyChart1` is also nonempty open in the irreducible space `P1`.
  have hchart_open : IsOpen (Set.range polyChart1.base) := polyChart1.isOpenEmbedding.isOpen_range
  have hchart_ne : (Set.range polyChart1.base).Nonempty := Set.range_nonempty polyChart1.base
  have hinter : (Set.range h.1.base ∩ Set.range polyChart1.base).Nonempty := by
    have := (IrreducibleSpace.isIrreducible_univ (X := P1)).isPreirreducible
      (Set.range h.1.base) (Set.range polyChart1.base) hrange_open hchart_open
      (by simpa using hrange_ne) (by simpa using hchart_ne)
    simpa using this
  -- Pull back to a nonempty open subset `V` of `Spec ℂ[T]`.
  let V : Set (PrimeSpectrum (Polynomial ℂ)) := polyChart1.base ⁻¹' Set.range h.1.base
  have hV_open : IsOpen V := hrange_open.preimage polyChart1.continuous
  have hV_ne : V.Nonempty := by
    obtain ⟨_, hq1, ⟨p, rfl⟩⟩ := hinter
    exact ⟨p, hq1⟩
  obtain ⟨f, hf_eq⟩ := spec_poly_open_eq_basicOpen V hV_open
  have hf_ne : f ≠ 0 := by
    intro hf0
    obtain ⟨p, hp⟩ := hV_ne
    rw [hf_eq, hf0] at hp
    exact hp p.asIdeal.zero_mem
  obtain ⟨a, ha_disk, ha_nroot⟩ := exists_small_nonroot hf_ne hε
  have hpa_mem : polyPt a ∈ V := by
    rw [hf_eq]
    change f ∉ (polyPt a).asIdeal
    rw [mem_polyPt_iff]
    exact ha_nroot
  obtain ⟨x, hx⟩ := hpa_mem
  -- Take an affine open neighborhood `W` of `x` contained in `h⁻¹(range polyChart1)`.
  let chartOpens : P1.Opens := ⟨Set.range polyChart1.base, hchart_open⟩
  have hx_pre : x ∈ (h.1 ⁻¹ᵁ chartOpens : Set U) := by
    change h.1.base x ∈ Set.range polyChart1.base
    rw [hx]
    exact ⟨polyPt a, rfl⟩
  obtain ⟨_, ⟨W, hW_aff, rfl⟩, hxW, hW_le⟩ :=
    (Scheme.isBasis_affineOpens U).exists_subset_of_mem_open hx_pre (h.1 ⁻¹ᵁ chartOpens).isOpen
  let W' : U.Opens := W
  let eW : Spec Γ(U, W') ≅ (W' : Scheme.{0}) := hW_aff.isoSpec.symm
  -- Compose `Spec Γ(U, W') ⟶ W' ↪ U ⟶ P1` and factor through the open immersion `polyChart1`.
  have hfactor : ∀ y : Spec Γ(U, W'),
      (eW.hom ≫ W'.ι ≫ h.1).base y ∈ Set.range polyChart1.base := by
    intro y
    exact hW_le (eW.hom.base y).2
  let g : Spec Γ(U, W') ⟶ Spec (.of (Polynomial ℂ)) :=
    IsOpenImmersion.lift polyChart1 (eW.hom ≫ W'.ι ≫ h.1) (by
      rintro _ ⟨y, rfl⟩
      exact hfactor y)
  have hg_fac : g ≫ polyChart1 = eW.hom ≫ W'.ι ≫ h.1 :=
    IsOpenImmersion.lift_fac _ _ _
  -- Recover the ring hom `φ : ℂ[T] →+* Γ(U, W')` corresponding to `g`.
  obtain ⟨φhom, hφ⟩ := Spec.map_surjective g
  let φ : Polynomial ℂ →+* Γ(U, W') := φhom.hom
  have hg_eq : Spec.map (CommRingCat.ofHom φ) = g := hφ
  -- `φ` is finite type because `g` is étale (hence locally of finite type).
  have _ : Etale (g ≫ polyChart1) := by
    rw [hg_fac]
    infer_instance
  have _ : Etale g := Etale.of_comp g polyChart1
  have _ : LocallyOfFiniteType g := inferInstance
  have hft : φ.FiniteType := by
    rw [← hg_eq] at *
    have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom φ)) := inferInstance
    exact HasRingHomProperty.Spec_iff.mp this
  -- Find the point `x' ∈ Spec Γ(U, W')` mapping to `x` and over `polyPt a`.
  let x' : Spec Γ(U, W') := eW.inv.base ⟨x, hxW⟩
  have hx'_img : (eW.hom ≫ W'.ι).base x' = x := by
    change W'.ι.base ((eW.inv ≫ eW.hom).base ⟨x, hxW⟩) = x
    rw [Iso.inv_hom_id]
    rfl
  have hx'_over : (Spec.map (CommRingCat.ofHom φ)).base x' = polyPt a := by
    apply polyChart1.isOpenEmbedding.injective
    have hc := congrArg (fun k : Spec Γ(U, W') ⟶ P1 => k.base x') (hg_eq.symm ▸ hg_fac)
    change polyChart1.base ((Spec.map (CommRingCat.ofHom φ)).base x') =
      h.1.base ((eW.hom ≫ W'.ι).base x') at hc
    rw [hc, hx'_img, hx]
  obtain ⟨u0, hu0_h, hu0_s⟩ := exists_cPoint_spec_over_polyPt φ hft a x' hx'_over
  let uMor : baseC ⟶ U := u0 ≫ eW.hom ≫ W'.ι
  have hu_struct : uMor ≫ sU = 𝟙 baseC := by
    dsimp [uMor]
    have hcomp_s : eW.hom ≫ W'.ι ≫ sU = Spec.map (CommRingCat.ofHom (φ.comp Polynomial.C)) := by
      have h1 : eW.hom ≫ W'.ι ≫ sU = (g ≫ polyChart1) ≫ sP1 := by
        rw [← h.2, hg_fac]
        simp only [Category.assoc]
      have h2 : (g ≫ polyChart1) ≫ sP1 = Spec.map (CommRingCat.ofHom (φ.comp Polynomial.C)) := by
        rw [Category.assoc, hchart_struct, ← hg_eq]
        exact (Spec.map_comp _ _).symm
      exact h1.trans h2
    rw [Category.assoc, Category.assoc, hcomp_s]
    exact hu0_s
  have hu_h : uMor ≫ h.1 = cPtPoly a ≫ polyChart1 := by
    dsimp [uMor]
    rw [Category.assoc, Category.assoc, ← hg_fac, ← Category.assoc, ← hg_eq, hu0_h]
  refine ⟨-a, ⟨uMor, hu_struct⟩, by simpa using ha_disk, by simpa using hu_h⟩

/-- Helper: a ring equivalence maps the maximal ideal of a local ring onto the maximal ideal
of the target local ring. -/
lemma ringEquiv_map_maximalIdeal {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B) :
    (IsLocalRing.maximalIdeal A).map e.toRingHom = IsLocalRing.maximalIdeal B := by
  ext r
  rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
  simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · rintro ⟨s, hs, rfl⟩ hu
    exact hs (by simpa using hu.map e.symm.toRingHom)
  · intro hr
    exact ⟨e.symm r, fun hu => hr (by simpa using hu.map e.toRingHom), e.apply_symm_apply r⟩

lemma polySq_comap_polyPt0 :
    (Spec.map (CommRingCat.ofHom polySq)).base (polyPt 0) = polyPt 0 := by
  apply PrimeSpectrum.ext; ext p
  change polySq p ∈ (polyPt 0).asIdeal ↔ p ∈ (polyPt 0).asIdeal
  rw [mem_polyPt_iff, mem_polyPt_iff, polySq_eval_zero]

lemma stalkMap_polySq_X :
    let p0 : PrimeSpectrum (Polynomial ℂ) := polyPt 0
    let sqHom : Spec (.of (Polynomial ℂ)) ⟶ Spec (.of (Polynomial ℂ)) :=
      Spec.map (CommRingCat.ofHom polySq)
    let zSpec : (Spec (.of (Polynomial ℂ))).presheaf.stalk p0 :=
      (StructureSheaf.toStalk (Polynomial ℂ) p0).hom Polynomial.X
    (sqHom.stalkMap p0).hom
      (((Spec (.of (Polynomial ℂ))).presheaf.stalkCongr
        (Inseparable.of_eq polySq_comap_polyPt0.symm)).hom.hom zSpec) = zSpec ^ 2 := by
  intro p0 sqHom zSpec
  have hto : StructureSheaf.toStalk (Polynomial ℂ) (PrimeSpectrum.comap polySq p0) ≫
      sqHom.stalkMap p0 =
      CommRingCat.ofHom polySq ≫ StructureSheaf.toStalk (Polynomial ℂ) p0 :=
    AlgebraicGeometry.stalkMap_toStalk (CommRingCat.ofHom polySq) p0
  have hcongr : StructureSheaf.toStalk (Polynomial ℂ) p0 ≫
      ((Spec (.of (Polynomial ℂ))).presheaf.stalkCongr
        (Inseparable.of_eq polySq_comap_polyPt0.symm)).hom =
      StructureSheaf.toStalk (Polynomial ℂ) (PrimeSpectrum.comap polySq p0) := by
    exact StructureSheaf.toStalk_stalkSpecializes (specializes_of_eq polySq_comap_polyPt0)
  have hcomp : StructureSheaf.toStalk (Polynomial ℂ) p0 ≫
      ((Spec (.of (Polynomial ℂ))).presheaf.stalkCongr
        (Inseparable.of_eq polySq_comap_polyPt0.symm)).hom ≫
      sqHom.stalkMap p0 =
      CommRingCat.ofHom polySq ≫ StructureSheaf.toStalk (Polynomial ℂ) p0 :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ sqHom.stalkMap p0) hcongr).trans hto)
  have hc := congrArg (fun k => k.hom Polynomial.X) hcomp
  have hrhs : (CommRingCat.ofHom polySq ≫ StructureSheaf.toStalk (Polynomial ℂ) p0).hom Polynomial.X =
      zSpec ^ 2 := by
    rw [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom, polySq_X, map_pow]
    rfl
  exact hc.trans hrhs

lemma stalkMap_eq_of_comp {X Y Z W : Scheme.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ W) (k : W ⟶ Z) (heq : f ≫ g = h ≫ k)
    (x : X) (y : Y) (w : W) (z : Z)
    (hfx : f.base x = y) (hhx : h.base x = w) (hgy : g.base y = z) (hkw : k.base w = z) :
    ((Z.presheaf.stalkCongr (Inseparable.of_eq hgy.symm)).hom ≫ g.stalkMap y) ≫
      ((Y.presheaf.stalkCongr (Inseparable.of_eq hfx.symm)).hom ≫ f.stalkMap x) =
    ((Z.presheaf.stalkCongr (Inseparable.of_eq hkw.symm)).hom ≫ k.stalkMap w) ≫
      ((W.presheaf.stalkCongr (Inseparable.of_eq hhx.symm)).hom ≫ h.stalkMap x) := by
  subst hfx; subst hhx; subst hgy
  have h1 := Scheme.Hom.stalkMap_comp f g x
  have h2 := Scheme.Hom.stalkMap_comp h k x
  have h3 := Scheme.Hom.stalkMap_congr_hom _ _ heq x
  rw [h1, h2] at h3
  simp only [TopCat.Presheaf.stalkCongr_hom, Category.assoc,
    TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp] at h3 ⊢
  exact h3

lemma stalkMap_eq_of_comp_eq {X Y Z : Scheme.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (heq : f ≫ g = h)
    (x : X) (y : Y) (z : Z)
    (hfx : f.base x = y) (hgy : g.base y = z) (hhx : h.base x = z) :
    ((Z.presheaf.stalkCongr (Inseparable.of_eq hgy.symm)).hom ≫ g.stalkMap y) ≫
      ((Y.presheaf.stalkCongr (Inseparable.of_eq hfx.symm)).hom ≫ f.stalkMap x) =
    (Z.presheaf.stalkCongr (Inseparable.of_eq hhx.symm)).hom ≫ h.stalkMap x := by
  subst hfx; subst hgy
  have h1 := Scheme.Hom.stalkMap_comp f g x
  have h3 := Scheme.Hom.stalkMap_congr_hom _ _ heq x
  rw [h1] at h3
  simp only [TopCat.Presheaf.stalkCongr_hom, Category.assoc,
    TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp] at h3 ⊢
  exact h3

/-- **Step 6 (Local-ring Nakayama parity contradiction)**:
Suppose `u : U(ℂ)` lies over `polyChart1(-t)` along an étale `ℂ`-morphism `h : U ⟶ ℙ¹_ℂ`.
Then `h ≫ transMor t` does NOT lift along `piMor` (which looks like `T ↦ T^2` on `D₊(x₁)`). -/
theorem no_lift_over_etale_simple_zero
    (U : Scheme.{0}) (sU : U ⟶ baseC)
    (h : OverCMor sU sP1) (hh : Etale h.1)
    (polyChart1 : Spec (.of (Polynomial ℂ)) ⟶ P1) [IsOpenImmersion polyChart1]
    (piMor : OverCMor sP1 sP1)
    (hpi_chart : polyChart1 ≫ piMor.1 = Spec.map (CommRingCat.ofHom polySq) ≫ polyChart1)
    (hpi_pre : ∀ y : P1, piMor.1.base y = polyChart1.base (polyPt 0) → y ∈ Set.range polyChart1.base)
    (t : ℂ) (transT : OverCMor sP1 sP1) [IsIso transT.1]
    (htrans_chart : polyChart1 ≫ transT.1 = Spec.map (CommRingCat.ofHom (polyShift t)) ≫ polyChart1)
    (u : ComplexPts sU)
    (hu : u.1 ≫ h.1 = cPtPoly (-t) ≫ polyChart1) :
    ¬ LiftsAlong piMor (overCComp h transT) := by
  rintro ⟨fLift, hfLift⟩
  have _ : Etale h.1 := hh
  have _ : Etale transT.1 := inferInstance
  let f : OverCMor sU sP1 := overCComp h transT
  have hf_et : Etale f.1 := by
    change Etale (h.1 ≫ transT.1)
    infer_instance
  -- Let `x ∈ U` be the image of `u`, `q0 = polyChart1(polyPt 0) ∈ P1`.
  let pt0 : baseC := ⟨⊥, Ideal.isPrime_bot⟩
  let x : U := u.1.base pt0
  let p0 : PrimeSpectrum (Polynomial ℂ) := polyPt 0
  let q0 : P1 := polyChart1.base p0
  -- Show `f.1 x = q0`.
  have hfx : f.1.base x = q0 := by
    have hc := congrArg (fun k : baseC ⟶ P1 => k.base pt0) (show u.1 ≫ f.1 = cPtPoly 0 ≫ polyChart1 by
      change u.1 ≫ h.1 ≫ transT.1 = cPtPoly 0 ≫ polyChart1
      rw [← Category.assoc, hu, Category.assoc, htrans_chart, ← Category.assoc,
        cPtPoly_comp_polyShift])
    change f.1.base x = polyChart1.base ((cPtPoly 0).base pt0) at hc
    rw [cPtPoly_base_eq] at hc
    exact hc
  -- Show `fLift.1 x = q0`.
  have hpi_fx : piMor.1.base (fLift.1.base x) = q0 := by
    have hc := congrArg (fun k : U ⟶ P1 => k.base x) hfLift
    change piMor.1.base (fLift.1.base x) = f.1.base x at hc
    rw [hc, hfx]
  obtain ⟨pL, hpL⟩ := hpi_pre _ hpi_fx
  have hpL_eq : pL = p0 := by
    have hsq_pt : (Spec.map (CommRingCat.ofHom polySq)).base pL = p0 := by
      apply polyChart1.isOpenEmbedding.injective
      have hc := congrArg (fun k : Spec (.of (Polynomial ℂ)) ⟶ P1 => k.base pL) hpi_chart
      change piMor.1.base (polyChart1.base pL) =
        polyChart1.base ((Spec.map (CommRingCat.ofHom polySq)).base pL) at hc
      rw [← hc, hpL, hpi_fx]
    have hX2 : Polynomial.X ^ 2 ∈ pL.asIdeal := by
      have : Polynomial.X ∈ ((Spec.map (CommRingCat.ofHom polySq)).base pL).asIdeal := by
        rw [hsq_pt, mem_polyPt_iff]; simp
      change polySq Polynomial.X ∈ pL.asIdeal at this
      rwa [polySq_X] at this
    have hX : Polynomial.X ∈ pL.asIdeal := pL.isPrime.mem_of_pow_mem 2 hX2
    have hle : p0.asIdeal ≤ pL.asIdeal := by
      change Ideal.span {Polynomial.X - Polynomial.C 0} ≤ pL.asIdeal
      rw [map_zero, sub_zero, Ideal.span_singleton_le_iff_mem]
      exact hX
    apply PrimeSpectrum.ext
    exact ((polyPt_isMaximal 0).eq_of_le pL.isPrime.ne_top hle).symm
  have hfLx : fLift.1.base x = q0 := by
    rw [← hpL, hpL_eq]
  -- `polyChart1` is an open immersion, so `polyChart1.stalkMap p0` is an isomorphism.
  haveI hpolyIso : IsIso (polyChart1.stalkMap p0) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion polyChart1)).2 p0
  -- Define the uniformizer `z ∈ 𝒪_{P1, q0}` directly as the germ of `X ∈ ℂ[T]` transported along `polyChart1.stalkMap`.
  let eChart : (Spec (.of (Polynomial ℂ))).presheaf.stalk p0 ≃+* P1.presheaf.stalk q0 :=
    (@asIso _ _ _ _ (polyChart1.stalkMap p0) hpolyIso).symm.commRingCatIsoToRingEquiv
  let eSpecIso : (Spec (.of (Polynomial ℂ))).presheaf.stalk p0 ≅
      CommRingCat.of (Localization.AtPrime p0.asIdeal) :=
    Spec.stalkIso (CommRingCat.of (Polynomial ℂ)) p0
  let eSpec : Localization.AtPrime p0.asIdeal ≃+* (Spec (.of (Polynomial ℂ))).presheaf.stalk p0 :=
    eSpecIso.symm.commRingCatIsoToRingEquiv
  let xLoc : Localization.AtPrime p0.asIdeal :=
    algebraMap (Polynomial ℂ) (Localization.AtPrime p0.asIdeal) Polynomial.X
  let zSpec : (Spec (.of (Polynomial ℂ))).presheaf.stalk p0 :=
    (StructureSheaf.toStalk (Polynomial ℂ) p0).hom Polynomial.X
  let z : P1.presheaf.stalk q0 := eChart zSpec
  have hz_spec : eSpec xLoc = zSpec := by
    letI : Algebra (Polynomial ℂ) ((structurePresheafInCommRingCat (Polynomial ℂ)).stalk p0) :=
      (StructureSheaf.toStalk (Polynomial ℂ) p0).hom.toAlgebra
    exact (StructureSheaf.stalkIso (Polynomial ℂ) p0).commutes Polynomial.X
  -- 1. `z ≠ 0` because `ℂ[T]` is a domain and `X ≠ 0`.
  have hz_ne : z ≠ 0 := by
    intro hz0
    have h1 : zSpec = 0 := eChart.injective (by simpa [z] using hz0)
    have h2 : xLoc = 0 := eSpec.injective (by rw [hz_spec, h1, map_zero])
    have hinj := IsLocalization.injective (Localization.AtPrime p0.asIdeal)
      p0.asIdeal.primeCompl_le_nonZeroDivisors
    exact Polynomial.X_ne_zero (hinj (by simp [xLoc] at h2 ⊢))
  -- 2. `𝔪_{q0} = Ideal.span {z}`.
  haveI : Nontrivial ((Spec (.of (Polynomial ℂ))).presheaf.stalk p0) :=
    eSpec.symm.nontrivial
  haveI : IsLocalRing ((Spec (.of (Polynomial ℂ))).presheaf.stalk p0) :=
    eSpec.isLocalRing
  have hmax_q0 : IsLocalRing.maximalIdeal (P1.presheaf.stalk q0) = Ideal.span {z} := by
    have hloc_max : IsLocalRing.maximalIdeal (Localization.AtPrime p0.asIdeal) =
        Ideal.span {xLoc} := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      change Ideal.map _ (Ideal.span {Polynomial.X - Polynomial.C 0}) = _
      rw [map_zero, sub_zero, Ideal.map_span, Set.image_singleton]
    calc IsLocalRing.maximalIdeal (P1.presheaf.stalk q0)
        = (IsLocalRing.maximalIdeal ((Spec (.of (Polynomial ℂ))).presheaf.stalk p0)).map eChart.toRingHom :=
          (ringEquiv_map_maximalIdeal eChart).symm
      _ = ((IsLocalRing.maximalIdeal (Localization.AtPrime p0.asIdeal)).map eSpec.toRingHom).map eChart.toRingHom := by
          rw [ringEquiv_map_maximalIdeal eSpec]
      _ = Ideal.span {z} := by
          rw [hloc_max, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
          congr 1; exact congrArg (fun u => ({eChart u} : Set _)) hz_spec
  -- 3. `piMor.1.stalkMap q0` sends `z ↦ z^2`.
  let sqHom : Spec (.of (Polynomial ℂ)) ⟶ Spec (.of (Polynomial ℂ)) :=
    Spec.map (CommRingCat.ofHom polySq)
  have hsq_p0 : sqHom.base p0 = p0 := polySq_comap_polyPt0
  have hpi_q0 : piMor.1.base q0 = q0 := by
    have hc := congrArg (fun k : Spec (.of (Polynomial ℂ)) ⟶ P1 => k.base p0) hpi_chart
    change piMor.1.base q0 = polyChart1.base (sqHom.base p0) at hc
    rw [hc, hsq_p0]
  have hsq_zSpec : (sqHom.stalkMap p0).hom
      (((Spec (.of (Polynomial ℂ))).presheaf.stalkCongr (Inseparable.of_eq hsq_p0.symm)).hom.hom zSpec) =
      zSpec ^ 2 :=
    stalkMap_polySq_X
  let piStalkHom : P1.presheaf.stalk q0 ⟶ P1.presheaf.stalk q0 :=
    (P1.presheaf.stalkCongr (Inseparable.of_eq hpi_q0.symm)).hom ≫ piMor.1.stalkMap q0
  have hpi_z : piStalkHom.hom z = z ^ 2 := by
    have hcomm : piStalkHom ≫ polyChart1.stalkMap p0 =
        polyChart1.stalkMap p0 ≫
          ((Spec (.of (Polynomial ℂ))).presheaf.stalkCongr (Inseparable.of_eq hsq_p0.symm)).hom ≫
          sqHom.stalkMap p0 := by
      have h := stalkMap_eq_of_comp polyChart1 piMor.1 sqHom polyChart1 hpi_chart
        p0 q0 p0 q0 rfl hsq_p0 hpi_q0 rfl
      simp only [piStalkHom, Category.assoc, TopCat.Presheaf.stalkCongr_hom,
        TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp] at h ⊢
      exact h
    have hc := congrArg (fun k => k.hom z) hcomm
    apply eChart.symm.injective
    have hleft : eChart.symm (piStalkHom.hom z) =
        (sqHom.stalkMap p0).hom
          ((((Spec (.of (Polynomial ℂ))).presheaf.stalkCongr (Inseparable.of_eq hsq_p0.symm)).hom).hom zSpec) := by
      change (polyChart1.stalkMap p0).hom (piStalkHom.hom z) = _
      have hz_eq : (polyChart1.stalkMap p0).hom z = zSpec := eChart.symm_apply_apply zSpec
      simpa [hz_eq] using hc
    rw [hleft, hsq_zSpec, map_pow]
    exact (congrArg (fun u => u ^ 2) (eChart.symm_apply_apply zSpec)).symm
  -- 4. Factor `f.1.stalkMap x` through `piStalkHom` and `fLift.1.stalkMap x`.
  let fStalkHom : P1.presheaf.stalk q0 ⟶ U.presheaf.stalk x :=
    (P1.presheaf.stalkCongr (Inseparable.of_eq hfx.symm)).hom ≫ f.1.stalkMap x
  let fLStalkHom : P1.presheaf.stalk q0 ⟶ U.presheaf.stalk x :=
    (P1.presheaf.stalkCongr (Inseparable.of_eq hfLx.symm)).hom ≫ fLift.1.stalkMap x
  let fStalk : P1.presheaf.stalk q0 →+* U.presheaf.stalk x := fStalkHom.hom
  let fLStalk : P1.presheaf.stalk q0 →+* U.presheaf.stalk x := fLStalkHom.hom
  let w : U.presheaf.stalk x := fStalk z
  let v : U.presheaf.stalk x := fLStalk z
  have hw_eq : w = v ^ 2 := by
    have hfac : fStalkHom = piStalkHom ≫ fLStalkHom :=
      (stalkMap_eq_of_comp_eq fLift.1 piMor.1 f.1 hfLift x q0 q0 hfLx hpi_q0 hfx).symm
    change fStalkHom.hom z = (fLStalkHom.hom z) ^ 2
    rw [hfac, CommRingCat.hom_comp, RingHom.comp_apply, hpi_z, map_pow]
  -- 5. `fLStalk` is local, so `v ∈ 𝔪_x`.
  have hv_mem : v ∈ IsLocalRing.maximalIdeal (U.presheaf.stalk x) := by
    let eL : P1.presheaf.stalk q0 ≃+* P1.presheaf.stalk (fLift.1.base x) :=
      (P1.presheaf.stalkCongr (Inseparable.of_eq hfLx.symm)).commRingCatIsoToRingEquiv
    haveI : IsLocalHom eL.toRingHom :=
      isLocalHom_of_isIso (P1.presheaf.stalkCongr (Inseparable.of_eq hfLx.symm)).hom
    haveI : IsLocalHom fLStalk := by
      rw [show fLStalk = (fLift.1.stalkMap x).hom.comp eL.toRingHom from rfl]
      infer_instance
    have hz_mem : z ∈ IsLocalRing.maximalIdeal (P1.presheaf.stalk q0) := by
      rw [hmax_q0]; exact Ideal.mem_span_singleton_self z
    have hle := ((IsLocalRing.local_hom_TFAE fLStalk).out 0 3).mp (inferInstance : IsLocalHom fLStalk)
    exact Ideal.mem_comap.mp (hle hz_mem)
  -- 6. `f.1` is étale at `x`, hence formally unramified, so `𝔪_x = Ideal.span {w}`.
  have hmax_x : IsLocalRing.maximalIdeal (U.presheaf.stalk x) = Ideal.span {w} := by
    have hf_unr : (f.1.stalkMap x).hom.FormallyUnramified :=
      FormallyUnramified.stalkMap f.1 x
    let eCongr : P1.presheaf.stalk q0 ≃+* P1.presheaf.stalk (f.1.base x) :=
      (P1.presheaf.stalkCongr (Inseparable.of_eq hfx.symm)).commRingCatIsoToRingEquiv
    have _ : fStalk.FormallyUnramified := by
      rw [show fStalk = (f.1.stalkMap x).hom.comp eCongr.toRingHom from rfl]
      exact (RingHom.FormallyUnramified.of_surjective eCongr.surjective).comp hf_unr
    haveI : IsLocalHom eCongr.toRingHom :=
      isLocalHom_of_isIso (P1.presheaf.stalkCongr (Inseparable.of_eq hfx.symm)).hom
    haveI : IsLocalHom fStalk := by
      rw [show fStalk = (f.1.stalkMap x).hom.comp eCongr.toRingHom from rfl]
      infer_instance
    haveI : LocallyOfFiniteType f.1 := inferInstance
    have hf_ess : (f.1.stalkMap x).hom.EssFiniteType := LocallyOfFiniteType.stalkMap f.1 x
    have _ : fStalk.EssFiniteType := by
      rw [show fStalk = (f.1.stalkMap x).hom.comp eCongr.toRingHom from rfl]
      have he_ft : eCongr.toRingHom.FiniteType :=
        RingHom.FiniteType.of_surjective eCongr.toRingHom eCongr.surjective
      exact RingHom.EssFiniteType.comp (RingHom.FiniteType.essFiniteType he_ft) hf_ess
    algebraize [fStalk]
    haveI : Algebra.FormallyUnramified (P1.presheaf.stalk q0) (U.presheaf.stalk x) := inferInstance
    haveI : Algebra.EssFiniteType (P1.presheaf.stalk q0) (U.presheaf.stalk x) := inferInstance
    have hmap := Algebra.FormallyUnramified.map_maximalIdeal
      (R := P1.presheaf.stalk q0) (S := U.presheaf.stalk x)
    rw [← hmap, hmax_q0, Ideal.map_span, Set.image_singleton]
    rfl
  -- 7. Nakayama in 3 lines: `w ∈ 𝔪_x = (w)` and `w = v^2 ∈ (w)^2 = (w^2)` ⇒ `w = 0`!
  have hw_zero : w = 0 := by
    have hw_mem_sq : w ∈ Ideal.span {w ^ 2} := by
      have hv_span : v ∈ Ideal.span {w} := hmax_x ▸ hv_mem
      rw [Ideal.mem_span_singleton] at hv_span ⊢
      rcases hv_span with ⟨r, hr⟩
      exact ⟨r ^ 2, by conv_lhs => rw [hw_eq, hr]; ring⟩
    rw [Ideal.mem_span_singleton] at hw_mem_sq
    rcases hw_mem_sq with ⟨r, hr⟩
    have hmul : w * (1 - r * w) = 0 := by linear_combination hr
    have hw_max : w ∈ IsLocalRing.maximalIdeal (U.presheaf.stalk x) := by
      rw [hmax_x]; exact Ideal.mem_span_singleton_self w
    have hunit : IsUnit (1 - r * w) := by
      have hrw : r * w ∈ IsLocalRing.maximalIdeal (U.presheaf.stalk x) :=
        Ideal.mul_mem_left _ r hw_max
      by_contra hnu
      have h1 : (1 : U.presheaf.stalk x) ∈ IsLocalRing.maximalIdeal (U.presheaf.stalk x) := by
        have := (IsLocalRing.maximalIdeal (U.presheaf.stalk x)).add_mem hnu hrw
        simp at this
      exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
        (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    exact hunit.mul_right_eq_zero.mp (by rwa [mul_comm])
  -- 8. `f.1` is flat + local, hence faithfully flat, hence `fStalk` is injective, so `z = 0`, contradiction!
  have hinj : Function.Injective fStalk := by
    have _ : (f.1.stalkMap x).hom.Flat := Flat.stalkMap f.1 x
    have _ : fStalk.Flat := by
      let eCongr : P1.presheaf.stalk q0 ≃+* P1.presheaf.stalk (f.1.base x) :=
        (P1.presheaf.stalkCongr (Inseparable.of_eq hfx.symm)).commRingCatIsoToRingEquiv
      rw [show fStalk = (f.1.stalkMap x).hom.comp eCongr.toRingHom from rfl]
      exact (RingHom.Flat.of_bijective (f := eCongr.toRingHom) eCongr.bijective).comp (Flat.stalkMap f.1 x)
    have _ : IsLocalHom fStalk := by
      change IsLocalHom ((P1.presheaf.stalkCongr _).hom ≫ f.1.stalkMap x).hom
      infer_instance
    algebraize [fStalk]
    have _ : Module.FaithfullyFlat (P1.presheaf.stalk q0) (U.presheaf.stalk x) :=
      Module.FaithfullyFlat.of_flat_of_isLocalHom
    exact FaithfulSMul.algebraMap_injective (P1.presheaf.stalk q0) (U.presheaf.stalk x)
  exact hz_ne (hinj (by simp [w, hw_zero]))

end Sec56

/-! ### Final bridging lemmas and main disproof -/

private lemma irreducibleSpace_P1 : IrreducibleSpace P1 := by
  have hP1 : IsProjVariety P1 sP1 := isProjVariety_P1
  haveI : IsIntegral P1 := hP1.1
  infer_instance

private lemma polyChart1_struct :
    polyChart 1 ≫ sP1 = Spec.map (CommRingCat.ofHom Polynomial.C) :=
  Sec4.polyChart_comp_sP1 1

private lemma polyChart1_comp_transMor (t : ℂ) :
    polyChart 1 ≫ (transMor t).1 =
      Spec.map (CommRingCat.ofHom (Sec56.polyShift t)) ≫ polyChart 1 := by
  have hstep := Sec4.awayι_comp_transMor t
  change (Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom) ≫
      Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one') ≫
        Proj.map (transGradedHom t) (irrelevant_le_map_trans t) =
    Spec.map (CommRingCat.ofHom (Sec56.polyShift t)) ≫
      (Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom) ≫
        Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one')
  have hassoc1 : (Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom) ≫
      Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one') ≫
        Proj.map (transGradedHom t) (irrelevant_le_map_trans t) =
      Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom) ≫
        (Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one' ≫
          Proj.map (transGradedHom t) (irrelevant_le_map_trans t)) :=
    Category.assoc _ _ _
  rw [hassoc1, hstep]
  have hassoc2 : Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom (Sec4.transAway1 t)) ≫
        Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one') =
      (Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Sec4.transAway1 t))) ≫
        Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one' :=
    (Category.assoc _ _ _).symm
  have hassoc3 : Spec.map (CommRingCat.ofHom (Sec56.polyShift t)) ≫
      (Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom) ≫
        Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one') =
      (Spec.map (CommRingCat.ofHom (Sec56.polyShift t)) ≫
        Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom)) ≫
        Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one' :=
    (Category.assoc _ _ _).symm
  rw [hassoc2, hassoc3, ← Spec.map_comp, ← Spec.map_comp]
  congr 1; congr 1; apply CommRingCat.hom_ext
  apply RingHom.ext; intro x
  rw [← away1EquivPoly.symm_apply_apply x]
  set p := away1EquivPoly x
  change away1EquivPoly (Sec4.transAway1 t (away1EquivPoly.symm p)) =
    Sec56.polyShift t (away1EquivPoly (away1EquivPoly.symm p))
  rw [RingEquiv.apply_symm_apply]
  induction p using Polynomial.induction_on with
  | C c =>
    have hc : away1EquivPoly.symm (Polynomial.C c) =
        fromZeroRingHom 𝒜 (Submonoid.powers (X 1 : R)) (algebraMap ℂ (𝒜 0) c) :=
      Polynomial.eval₂_C _ _
    have hL : Sec4.transAway1 t
        (fromZeroRingHom 𝒜 (Submonoid.powers (X 1 : R)) (algebraMap ℂ (𝒜 0) c)) =
        fromZeroRingHom 𝒜 (Submonoid.powers (X 1 : R)) (algebraMap ℂ (𝒜 0) c) := by
      apply HomogeneousLocalization.val_injective
      change (HomogeneousLocalization.map (transGradedHom t) _ (HomogeneousLocalization.mk
        { deg := 0, num := algebraMap ℂ (𝒜 0) c, den := 1, den_mem := Submonoid.one_mem _ })).val = _
      rw [HomogeneousLocalization.map_mk]
      simp [HomogeneousLocalization.val_mk, map_one, transGradedHom]
      rfl
    rw [hc, hL, Sec4.away1EquivPoly_const]; simp [Sec56.polyShift]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | monomial n c ih =>
    have hX : away1EquivPoly.symm Polynomial.X = zCoord := Polynomial.eval₂_X _ _
    have hmapX : Sec4.transAway1 t zCoord =
        zCoord + fromZeroRingHom 𝒜 (Submonoid.powers (X 1 : R)) (algebraMap ℂ (𝒜 0) t) := by
      apply HomogeneousLocalization.val_injective
      change (HomogeneousLocalization.map (transGradedHom t) _ zCoord).val = _
      rw [show zCoord = HomogeneousLocalization.mk
        { deg := 1, num := ⟨X 0, X_mem_one 0⟩, den := ⟨X 1, X_mem_one 1⟩,
          den_mem := (⟨1, pow_one _⟩ : (X 1 : R) ∈ Submonoid.powers (X 1 : R)) } from rfl,
        HomogeneousLocalization.map_mk]
      have h0 : transGradedHom t (X 0) = X 0 + C t * X 1 := by simp [transGradedHom]
      have h1 : transGradedHom t (X 1) = X 1 := by simp [transGradedHom]
      rw [HomogeneousLocalization.val_add, HomogeneousLocalization.val_mk]
      change Localization.mk (transGradedHom t (X 0)) ⟨transGradedHom t (X 1), _⟩ =
        Localization.mk (X 0) ⟨X 1, _⟩ + Localization.mk (C t) 1
      rw [Localization.add_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp [h0, h1]; ring⟩
    have hz : away1EquivPoly (Sec4.transAway1 t (away1EquivPoly.symm Polynomial.X)) =
        Sec56.polyShift t Polynomial.X := by
      rw [hX, hmapX, map_add, Sec4.away1EquivPoly_zCoord, Sec4.away1EquivPoly_const]
      simp [Sec56.polyShift]
    have hmul : Polynomial.C c * Polynomial.X ^ (n + 1) =
        (Polynomial.C c * Polynomial.X ^ n) * Polynomial.X := by ring
    rw [hmul, map_mul (away1EquivPoly.symm), map_mul (Sec4.transAway1 t),
        map_mul away1EquivPoly, map_mul (Sec56.polyShift t), ih, hz]

private lemma piMor_preimage_zero :
    ∀ y : P1, piMor.1.base y = (polyChart 1).base (Sec56.polyPt 0) →
      y ∈ Set.range (polyChart 1).base := by
  intro y hy
  obtain ⟨i, x, hx⟩ := p1Cover.openCover.exists_eq y
  match i with
  | ⟨0, _⟩ =>
    exfalso
    have hq_in0 : piMor.1.base y ∈ Set.range (Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one').base := by
      rw [← hx]
      have hpi := p1Cover_ι_comp_piMor 0
      change (Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one' ≫ piMor.1).base x ∈ _
      rw [hpi]
      exact ⟨(Spec.map (CommRingCat.ofHom (awaySqX 0))).base x, rfl⟩
    rw [hy] at hq_in0
    obtain ⟨w, hw⟩ := hq_in0
    let p1 : Spec (.of (Away 𝒜 (X 1))) :=
      (Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom)).base (Sec56.polyPt 0)
    have hp1_eq : (Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one').base p1 =
        (Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one').base w := hw.symm
    let e := Proj.pullbackAwayιIso 𝒜 (X_mem_one 1) zero_lt_one' (X_mem_one 0) zero_lt_one'
      (mul_comm (X 0 : R) (X 1))
    obtain ⟨q, hfst, _⟩ := Scheme.Pullback.exists_preimage_pullback p1 w hp1_eq
    let pt : Spec (.of (Away 𝒜 (X 0 * X 1))) := e.hom.base q
    have hpt : (Spec.map (CommRingCat.ofHom awayMapRight)).base pt = p1 := by
      have hfac : Spec.map (CommRingCat.ofHom awayMapRight) =
          e.inv ≫ Limits.pullback.fst (Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one')
            (Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one') :=
        (Proj.pullbackAwayιIso_inv_fst 𝒜 (X_mem_one 1) zero_lt_one'
          (X_mem_one 0) zero_lt_one' (mul_comm (X 0 : R) (X 1))).symm
      have hstep1 : (Spec.map (CommRingCat.ofHom awayMapRight)).base pt =
          (Limits.pullback.fst (Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one')
            (Proj.awayι 𝒜 (X 0) (X_mem_one 0) zero_lt_one')).base (e.inv.base (e.hom.base q)) :=
        congrArg (fun k => k.base pt) hfac
      have hstep2 : e.inv.base (e.hom.base q) = q :=
        congrArg (fun k => k.base q) e.hom_inv_id
      rw [hstep1, hstep2]; exact hfst
    have hmem_z : zCoord ∈ p1.asIdeal := by
      change away1EquivPoly zCoord ∈ (Sec56.polyPt 0).asIdeal
      rw [Sec4.away1EquivPoly_zCoord, Sec56.mem_polyPt_iff]; simp
    have hmem_pt : awayMapRight zCoord ∈ pt.asIdeal := by
      change zCoord ∈ ((Spec.map (CommRingCat.ofHom awayMapRight)).base pt).asIdeal
      rwa [hpt]
    have h1_mem : (1 : Away 𝒜 (X 0 * X 1)) ∈ pt.asIdeal := by
      rw [← awayMap_z_mul_w]
      exact pt.asIdeal.mul_mem_right _ hmem_pt
    exact pt.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem pt.asIdeal h1_mem isUnit_one)
  | ⟨1, _⟩ =>
    refine ⟨(Spec.map (CommRingCat.ofHom away1EquivPoly.symm.toRingHom)).base x, ?_⟩
    have hcomp : Spec.map (CommRingCat.ofHom away1EquivPoly.symm.toRingHom) ≫ polyChart 1 =
        Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one' := by
      change Spec.map (CommRingCat.ofHom away1EquivPoly.symm.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom away1EquivPoly.toRingHom) ≫
          Proj.awayι 𝒜 (X 1) (X_mem_one 1) zero_lt_one') = _
      rw [← Category.assoc, ← Spec.map_comp]
      have hid : away1EquivPoly.symm.toRingHom.comp away1EquivPoly.toRingHom = RingHom.id (Away 𝒜 (X 1)) := by
        apply RingHom.ext; intro u; simp
      change Spec.map (CommRingCat.ofHom (away1EquivPoly.symm.toRingHom.comp away1EquivPoly.toRingHom)) ≫ _ = _
      rw [hid, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
    exact (congrArg (fun k : Spec (.of (Away 𝒜 (X 1))) ⟶ P1 => k.base x) hcomp).trans hx

end OMA.Disproof_mo_429231

/-- Disproof of `OMA.S_mo_429231.main`: the counterexample is `X = Y = Q = ℙ¹_ℂ` with the
`ZMod 2`-action `z ↦ -z`, quotient `π : z ↦ z²`, and `g₀ = id`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429231.main) := by
  intro hmain
  let idP1 : OverCMor OMA.Disproof_mo_429231.sP1 OMA.Disproof_mo_429231.sP1 :=
    ⟨𝟙 OMA.Disproof_mo_429231.P1, Category.id_comp OMA.Disproof_mo_429231.sP1⟩
  obtain ⟨W, hW_open, hid_mem, U, sU, h, hU, hh_et, hW_lift⟩ :=
    hmain OMA.Disproof_mo_429231.P1 OMA.Disproof_mo_429231.P1 OMA.Disproof_mo_429231.P1
      OMA.Disproof_mo_429231.sP1 OMA.Disproof_mo_429231.sP1 OMA.Disproof_mo_429231.sP1
      OMA.Disproof_mo_429231.isProjVariety_P1
      OMA.Disproof_mo_429231.isProjVariety_P1
      OMA.Disproof_mo_429231.isProjVariety_P1
      (Multiplicative (ZMod 2))
      OMA.Disproof_mo_429231.z2ActionG OMA.Disproof_mo_429231.piMor
      OMA.Disproof_mo_429231.piMor_isCatQuotient idP1
  obtain ⟨ε, hε, hball⟩ := OMA.Disproof_mo_429231.Sec4.transMor_mem_nhds_id W hW_open hid_mem
  haveI : IsOpenImmersion (OMA.Disproof_mo_429231.polyChart 1) :=
    OMA.Disproof_mo_429231.polyChart_isOpenImmersion 1
  haveI : IrreducibleSpace OMA.Disproof_mo_429231.P1 :=
    OMA.Disproof_mo_429231.irreducibleSpace_P1
  obtain ⟨t, u, ht_lt, hu⟩ := OMA.Disproof_mo_429231.Sec56.exists_cpoint_over_small_disk
    U sU hU h hh_et (OMA.Disproof_mo_429231.polyChart 1)
    OMA.Disproof_mo_429231.polyChart1_struct ε hε
  have hmem : OMA.Disproof_mo_429231.transMor t ∈ W := hball t ht_lt
  have hlift : LiftsAlong OMA.Disproof_mo_429231.piMor
      (overCComp h (OMA.Disproof_mo_429231.transMor t)) :=
    hW_lift (OMA.Disproof_mo_429231.transMor t) hmem
  exact OMA.Disproof_mo_429231.Sec56.no_lift_over_etale_simple_zero
    U sU h hh_et (OMA.Disproof_mo_429231.polyChart 1) OMA.Disproof_mo_429231.piMor
    (OMA.Disproof_mo_429231.polyChart_comp_piMor 1)
    OMA.Disproof_mo_429231.piMor_preimage_zero t (OMA.Disproof_mo_429231.transMor t)
    (OMA.Disproof_mo_429231.polyChart1_comp_transMor t) u hu hlift
