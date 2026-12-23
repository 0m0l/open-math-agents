import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H1_R1

/-!
# Non-vanishing of meromorphic continuations of elliptic curve L-series

For an elliptic curve `E` over a number field `K`, any meromorphic continuation `L` of `E.LSeries`
has finite meromorphic order at `1` (`meromorphicOrderAt L 1 ≠ ⊤`).

We prove that the formal Dirichlet series `E.LFunction` is multiplicative with `E.LFunction 1 = 1`
and satisfies a polynomial coefficient bound `|E.LFunction n| ≤ n ^ (d + 3)`, where
`d = Module.finrank ℤ (𝓞 K)`. Hence its abscissa of absolute convergence is finite, so
`E.LSeries x → 1` as `x → +∞` along the real axis. In particular `L` is nonzero on a ray
`(M, ∞) ⊂ {Re s > 3 / 2}`, so `meromorphicOrderAt L (M + 1) ≠ ⊤`, and by the identity theorem for
meromorphic functions on `ℂ`, `meromorphicOrderAt L 1 ≠ ⊤`.
-/

namespace WeakBSDNonvanishing

open Filter IsDedekindDomain NumberField WeierstrassCurve ArithmeticFunction
open scoped Topology BigOperators

section ResidueField

variable {K : Type*} [Field K] [NumberField K]

/-- The canonical ring homomorphism from `𝓞 K` to the residue field of the completion at `p`. -/
private noncomputable def toResidueField (p : HeightOneSpectrum (𝓞 K)) :
    𝓞 K →+* IsLocalRing.ResidueField (p.adicCompletionIntegers K) :=
  (IsLocalRing.residue (p.adicCompletionIntegers K)).comp
    (algebraMap (𝓞 K) (p.adicCompletionIntegers K))

private lemma ker_toResidueField (p : HeightOneSpectrum (𝓞 K)) :
    RingHom.ker (toResidueField p) = p.asIdeal := by
  ext r
  simp only [RingHom.mem_ker, toResidueField, RingHom.comp_apply,
    IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one,
    HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply]
  change ¬ Valued.v (((algebraMap (𝓞 K) K r : K) : p.adicCompletion K)) = 1 ↔ r ∈ p.asIdeal
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation' p,
    HeightOneSpectrum.valuation_eq_one_iff_notMem, not_not]

private lemma surjective_toResidueField (p : HeightOneSpectrum (𝓞 K)) :
    Function.Surjective (toResidueField p) := by
  intro y
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  have hmem : {z : p.adicCompletion K | Valued.v (z - (x : p.adicCompletion K)) < 1} ∈
      𝓝 (x : p.adicCompletion K) := by
    rw [Valued.mem_nhds]
    exact ⟨1, fun z hz => by
      change Valued.v (z - (x : p.adicCompletion K)) < 1
      rw [← Valuation.restrict_lt_one_iff]
      simpa using hz⟩
  have hcl : (x : p.adicCompletion K) ∈ closure (Set.range (algebraMap K (p.adicCompletion K))) :=
    HeightOneSpectrum.denseRange_algebraMap K p (x : p.adicCompletion K)
  obtain ⟨z, hz_ball, k, rfl⟩ := mem_closure_iff_nhds.mp hcl _ hmem
  have hkx : Valued.v (algebraMap K (p.adicCompletion K) k - (x : p.adicCompletion K)) < 1 := hz_ball
  have hx1 : Valued.v (x : p.adicCompletion K) ≤ 1 :=
    (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K p).mp x.2
  have hk_le : p.valuation K k ≤ 1 := by
    rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation' p k]
    have hadd : (k : p.adicCompletion K) =
        (algebraMap K (p.adicCompletion K) k - (x : p.adicCompletion K)) +
        (x : p.adicCompletion K) := by
      change algebraMap K (p.adicCompletion K) k = _
      ring
    rw [hadd]
    exact le_trans (Valued.v.map_add _ _) (max_le hkx.le hx1)
  obtain ⟨r, hr⟩ := p.exists_valuation_sub_lt_of_integer hk_le 1
  refine ⟨r, ?_⟩
  change IsLocalRing.residue (p.adicCompletionIntegers K)
      (algebraMap (𝓞 K) (p.adicCompletionIntegers K) r) =
    IsLocalRing.residue (p.adicCompletionIntegers K) x
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
  apply ne_of_lt
  have hsub : ((algebraMap (𝓞 K) (p.adicCompletionIntegers K) r - x :
      p.adicCompletionIntegers K) : p.adicCompletion K) =
      (((algebraMap (𝓞 K) K r - k : K) : p.adicCompletion K)) +
      (algebraMap K (p.adicCompletion K) k - (x : p.adicCompletion K)) := by
    change ((algebraMap (𝓞 K) (p.adicCompletionIntegers K) r : p.adicCompletionIntegers K) :
      p.adicCompletion K) - (x : p.adicCompletion K) = _
    rw [HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply]
    change algebraMap K (p.adicCompletion K) (algebraMap (𝓞 K) K r) - (x : p.adicCompletion K) =
      algebraMap K (p.adicCompletion K) (algebraMap (𝓞 K) K r - k) +
      (algebraMap K (p.adicCompletion K) k - (x : p.adicCompletion K))
    rw [map_sub]
    ring
  rw [hsub]
  refine lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt ?_ hkx)
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation' p]
  exact hr

/-- The residue field of `p.adicCompletionIntegers K` is isomorphic to `𝓞 K ⧸ p.asIdeal`. -/
private noncomputable def residueFieldEquiv (p : HeightOneSpectrum (𝓞 K)) :
    (𝓞 K ⧸ p.asIdeal) ≃+* IsLocalRing.ResidueField (p.adicCompletionIntegers K) :=
  (Ideal.quotientEquivAlgOfEq ℤ (ker_toResidueField p).symm).toRingEquiv.trans
    (RingHom.quotientKerEquivOfSurjective (surjective_toResidueField p))

private lemma card_residueField_eq_absNorm (p : HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) = Ideal.absNorm p.asIdeal := by
  rw [← Nat.card_congr (residueFieldEquiv p).toEquiv, Ideal.absNorm_apply, Submodule.cardQuot_apply]

private lemma finite_residueField (p : HeightOneSpectrum (𝓞 K)) :
    Finite (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) := by
  have hpos : 0 < Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) := by
    rw [card_residueField_eq_absNorm]
    exact lt_trans Nat.zero_lt_one (HeightOneSpectrum.one_lt_absNorm p)
  exact Nat.finite_of_card_ne_zero hpos.ne'

private lemma one_lt_card_residueField (p : HeightOneSpectrum (𝓞 K)) :
    1 < Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) := by
  rw [card_residueField_eq_absNorm]
  exact HeightOneSpectrum.one_lt_absNorm p

private lemma isPrimePow_card_residueField (p : HeightOneSpectrum (𝓞 K)) :
    IsPrimePow (Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K))) := by
  have : Finite (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) := finite_residueField p
  let : Fintype (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact FiniteField.isPrimePow_card (IsLocalRing.ResidueField (p.adicCompletionIntegers K))

private lemma northcott_card_residueField :
    Northcott (fun p : HeightOneSpectrum (𝓞 K) =>
      Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K))) := by
  constructor
  intro N
  have hsub : {p : HeightOneSpectrum (𝓞 K) |
      Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) ≤ N} =
      HeightOneSpectrum.asIdeal ⁻¹' {I : Ideal (𝓞 K) | Ideal.absNorm I ≤ N} := by
    ext p
    simp [card_residueField_eq_absNorm]
  rw [hsub]
  exact (Ideal.finite_setOfPred_absNorm_le N).preimage
    (fun _ _ _ _ h => HeightOneSpectrum.ext h)

end ResidueField

section LocalPowerSeries

private lemma card_affine_point_le {κ : Type*} [Field κ] [Finite κ]
    (W : WeierstrassCurve.Affine κ) :
    Nat.card W.Point ≤ 1 + (Nat.card κ) ^ 2 := by
  let f : W.Point → Option (κ × κ) := fun P =>
    match P with
    | .zero => none
    | .some x y _ => some (x, y)
  have hf : Function.Injective f := by
    intro P Q h
    cases P <;> cases Q <;> simp [f] at h ⊢
    exact h
  let : Fintype κ := Fintype.ofFinite κ
  have hle : Nat.card W.Point ≤ Nat.card (Option (κ × κ)) :=
    Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card (α := Option (κ × κ)), Fintype.card_option, Fintype.card_prod,
    ← sq, add_comm] at hle
  rw [Nat.card_eq_fintype_card (α := κ)]
  exact hle

private lemma localPolynomial_props {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
    (W : WeierstrassCurve F)
    (hfin : Finite (IsLocalRing.ResidueField R))
    (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) :
    let P := W.localPolynomial R
    let q : ℤ := Nat.card (IsLocalRing.ResidueField R)
    P.coeff 0 = 1 ∧ |P.coeff 1| ≤ q ^ 2 ∧ |P.coeff 2| ≤ q ∧ ∀ j, 3 ≤ j → P.coeff j = 0 := by
  intro P q
  have hq2 : (2 : ℤ) ≤ q := by
    change (2 : ℤ) ≤ (Nat.card (IsLocalRing.ResidueField R) : ℤ)
    omega
  dsimp only [P, WeierstrassCurve.localPolynomial]
  split_ifs with h1 h2 h3
  · have hcard : Nat.card ((W.minimal R).reduction R).toAffine.Point ≤
        1 + (Nat.card (IsLocalRing.ResidueField R)) ^ 2 :=
      card_affine_point_le _
    have ha_le : |(q + 1 - (Nat.card ((W.minimal R).reduction R).toAffine.Point : ℤ))| ≤ q ^ 2 := by
      have hcard' : (Nat.card ((W.minimal R).reduction R).toAffine.Point : ℤ) ≤ 1 + q ^ 2 := by
        change (Nat.card ((W.minimal R).reduction R).toAffine.Point : ℤ) ≤
          1 + (Nat.card (IsLocalRing.ResidueField R) : ℤ) ^ 2
        exact_mod_cast hcard
      have hnonneg : (0 : ℤ) ≤ Nat.card ((W.minimal R).reduction R).toAffine.Point :=
        Nat.cast_nonneg _
      rw [abs_le]
      constructor <;> nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Polynomial.coeff_one, Polynomial.coeff_X]
    · simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
      norm_num
      rw [abs_sub_comm]
      exact ha_le
    · simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
      norm_num
      exact le_rfl
    · intro j hj
      have hj0 : j ≠ 0 := by omega
      have hj1 : 1 ≠ j := by omega
      have hj2 : j ≠ 2 := by omega
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
      simp [hj0, hj1, hj2]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Polynomial.coeff_one, Polynomial.coeff_X]
    · simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X]
      norm_num
      rw [abs_of_nonneg (by omega)]
      omega
    · simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X]
      norm_num
      omega
    · intro j hj
      have hj0 : j ≠ 0 := by omega
      have hj1 : 1 ≠ j := by omega
      simp [Polynomial.coeff_one, Polynomial.coeff_X, hj0, hj1]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Polynomial.coeff_one, Polynomial.coeff_X]
    · simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
      norm_num
      rw [abs_of_nonneg (by omega)]
      omega
    · simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
      norm_num
      omega
    · intro j hj
      have hj0 : j ≠ 0 := by omega
      have hj1 : 1 ≠ j := by omega
      simp [Polynomial.coeff_one, Polynomial.coeff_X, hj0, hj1]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp
    · simp only [Polynomial.coeff_one]
      norm_num
      nlinarith
    · simp only [Polynomial.coeff_one]
      norm_num
      omega
    · intro j hj
      have hj0 : j ≠ 0 := by omega
      simp [Polynomial.coeff_one, hj0]

private lemma localPowerSeries_constantCoeff {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
    (W : WeierstrassCurve F) :
    (W.localPowerSeries R).constantCoeff = 1 := by
  simp [WeierstrassCurve.localPowerSeries, PowerSeries.constantCoeff_invOfUnit]

private lemma localPowerSeries_coeff_bound {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
    (W : WeierstrassCurve F)
    (hfin : Finite (IsLocalRing.ResidueField R))
    (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) (k : ℕ) :
    |(W.localPowerSeries R).coeff k| ≤ ((Nat.card (IsLocalRing.ResidueField R) : ℤ) ^ 3) ^ k := by
  set q : ℤ := (Nat.card (IsLocalRing.ResidueField R) : ℤ)
  have hq2 : (2 : ℤ) ≤ q := by
    change (2 : ℤ) ≤ (Nat.card (IsLocalRing.ResidueField R) : ℤ)
    omega
  obtain ⟨hP0, hP1, hP2, hP3⟩ := localPolynomial_props W hfin hq
  set P : Polynomial ℤ := W.localPolynomial R
  set S : PowerSeries ℤ := W.localPowerSeries R
  have hPconst : (P : PowerSeries ℤ).constantCoeff = ((1 : ℤˣ) : ℤ) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe]
    exact hP0
  have hmul : (P : PowerSeries ℤ) * S = 1 :=
    PowerSeries.mul_invOfUnit (P : PowerSeries ℤ) 1 hPconst
  have hcoeff_P : ∀ j, (P : PowerSeries ℤ).coeff j = P.coeff j :=
    fun j => Polynomial.coeff_coe P j
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, localPowerSeries_constantCoeff]
      simp
    | 1 =>
      have h1 : ((P : PowerSeries ℤ) * S).coeff 1 = 0 := by
        rw [hmul, PowerSeries.coeff_one]
        simp
      have hS0 : S.constantCoeff = 1 := localPowerSeries_constantCoeff W
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h1
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hcoeff_P, hP0,
        Nat.sub_zero, Nat.sub_self, one_mul, PowerSeries.coeff_zero_eq_constantCoeff,
        hS0, mul_one] at h1
      have hS1 : S.coeff 1 = -P.coeff 1 := by linarith
      rw [hS1, abs_neg, pow_one]
      have : q ^ 2 ≤ q ^ 3 := by nlinarith
      exact hP1.trans this
    | n + 2 =>
      have hn : ((P : PowerSeries ℤ) * S).coeff (n + 2) = 0 := by
        rw [hmul, PowerSeries.coeff_one]
        simp
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hn
      have hsum :
          ∑ i ∈ Finset.range (n + 3), (P : PowerSeries ℤ).coeff i * S.coeff (n + 2 - i) =
          P.coeff 0 * S.coeff (n + 2) + P.coeff 1 * S.coeff (n + 1) + P.coeff 2 * S.coeff n := by
        have hsplit : Finset.range (n + 3) = Finset.range 3 ∪ Finset.Ico 3 (n + 3) := by
          ext i
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
          omega
        rw [hsplit, Finset.sum_union]
        · have htail : ∑ i ∈ Finset.Ico 3 (n + 3),
              (P : PowerSeries ℤ).coeff i * S.coeff (n + 2 - i) = 0 := by
            apply Finset.sum_eq_zero
            intro i hi
            rw [hcoeff_P, hP3 i (Finset.mem_Ico.mp hi).1, zero_mul]
          rw [htail, add_zero]
          simp [Finset.sum_range_succ, hcoeff_P]
        · rw [Finset.disjoint_left]
          intro i hi1 hi2
          rw [Finset.mem_range] at hi1
          rw [Finset.mem_Ico] at hi2
          omega
      rw [hsum, hP0, one_mul] at hn
      have hrec : S.coeff (n + 2) = -(P.coeff 1 * S.coeff (n + 1)) - P.coeff 2 * S.coeff n := by
        linarith
      have hih1 : |S.coeff (n + 1)| ≤ (q ^ 3) ^ (n + 1) := ih (n + 1) (by omega)
      have hih0 : |S.coeff n| ≤ (q ^ 3) ^ n := ih n (by omega)
      calc
        |S.coeff (n + 2)|
            = |-(P.coeff 1 * S.coeff (n + 1)) + -(P.coeff 2 * S.coeff n)| := by
              rw [hrec, sub_eq_add_neg]
        _ ≤ |-(P.coeff 1 * S.coeff (n + 1))| + |-(P.coeff 2 * S.coeff n)| := abs_add_le _ _
        _ = |P.coeff 1| * |S.coeff (n + 1)| + |P.coeff 2| * |S.coeff n| := by
              rw [abs_neg, abs_neg, abs_mul, abs_mul]
        _ ≤ q ^ 2 * (q ^ 3) ^ (n + 1) + q * (q ^ 3) ^ n := by
              gcongr
        _ = (q ^ 5 + q) * (q ^ 3) ^ n := by ring
        _ ≤ q ^ 6 * (q ^ 3) ^ n := by
              have hq_le : q ≤ q ^ 5 := le_self_pow₀ (by omega) (by norm_num)
              have hq5 : q ^ 5 + q ≤ q ^ 6 := by nlinarith
              exact mul_le_mul_of_nonneg_right hq5 (pow_nonneg (by positivity) n)
        _ = (q ^ 3) ^ (n + 2) := by ring

end LocalPowerSeries

section EulerProductBound

variable {K : Type*} [Field K] [NumberField K]

private noncomputable def localFactor (E : WeierstrassCurve K)
    (p : HeightOneSpectrum (𝓞 K)) : ArithmeticFunction ℤ :=
  (E.baseChange (p.adicCompletion K)).localEulerFactor (p.adicCompletionIntegers K)

private lemma localFactor_isMultiplicative (E : WeierstrassCurve K)
    (p : HeightOneSpectrum (𝓞 K)) :
    (localFactor E p).IsMultiplicative := by
  unfold localFactor WeierstrassCurve.localEulerFactor
  exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _
    (isPrimePow_card_residueField p) _ (localPowerSeries_constantCoeff _)

private lemma localFactor_abs_le (E : WeierstrassCurve K)
    (p : HeightOneSpectrum (𝓞 K)) (m : ℕ) :
    |localFactor E p m| ≤ (m : ℤ) ^ 3 := by
  unfold localFactor WeierstrassCurve.localEulerFactor
  have hq : 1 < Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) :=
    one_lt_card_residueField p
  rw [ArithmeticFunction.ofPowerSeries_apply hq]
  by_cases hm : ∃ k : ℕ, (Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K))) ^ k = m
  · obtain ⟨k, rfl⟩ := hm
    rw [(Nat.pow_right_injective hq).extend_apply]
    have h := localPowerSeries_coeff_bound (E.baseChange (p.adicCompletion K))
      (finite_residueField p) hq k
    simpa [← pow_mul, mul_comm, Nat.cast_pow] using h
  · rw [Function.extend_apply' _ _ _ hm, Pi.zero_apply, abs_zero]
    positivity

private lemma localFactor_apply_prime_pow_of_not_dvd (E : WeierstrassCurve K)
    (p : HeightOneSpectrum (𝓞 K)) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hndvd : ¬ ℓ ∣ Ideal.absNorm p.asIdeal) {k : ℕ} (hk : 1 ≤ k) :
    localFactor E p (ℓ ^ k) = 0 := by
  unfold localFactor WeierstrassCurve.localEulerFactor
  have hq : 1 < Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) :=
    one_lt_card_residueField p
  rw [ArithmeticFunction.ofPowerSeries_apply hq, Function.extend_apply', Pi.zero_apply]
  rintro ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    intro h0
    subst h0
    rw [pow_zero] at hr
    have h1 : 1 < ℓ ^ k := one_lt_pow₀ hℓ.one_lt (by omega)
    omega
  have hdvd_pow : Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) ∣ ℓ ^ k := by
    rw [← hr]
    exact dvd_pow_self _ hr0
  obtain ⟨m, hm1, hm2⟩ := (Nat.dvd_prime_pow hℓ).mp hdvd_pow
  rw [card_residueField_eq_absNorm] at hm2
  have hm_ne : m ≠ 0 := by
    intro h0
    subst h0
    rw [pow_zero] at hm2
    have := HeightOneSpectrum.one_lt_absNorm p
    omega
  apply hndvd
  rw [hm2]
  exact dvd_pow_self ℓ hm_ne

private lemma card_primes_dvd_absNorm_le {ℓ : ℕ} (hℓ : ℓ.Prime)
    (s : Finset (HeightOneSpectrum (𝓞 K)))
    (hs : ∀ p ∈ s, ℓ ∣ Ideal.absNorm p.asIdeal) :
    s.card ≤ Module.finrank ℤ (𝓞 K) := by
  have hdvd_each : ∀ p ∈ s, p.asIdeal ∣ Ideal.span {(ℓ : 𝓞 K)} := by
    intro p hp
    have hpp : IsPrimePow (Ideal.absNorm p.asIdeal) := by
      rw [← card_residueField_eq_absNorm]
      exact isPrimePow_card_residueField p
    obtain ⟨q, r, hq_prime, hr_pos, hqr⟩ := hpp
    have hq_nat : Nat.Prime q := Nat.prime_iff.mpr hq_prime
    have hℓq : ℓ = q := by
      have hd : ℓ ∣ q ^ r := hqr ▸ hs p hp
      exact (Nat.prime_dvd_prime_iff_eq hℓ hq_nat).mp (hℓ.dvd_of_dvd_pow hd)
    subst hℓq
    have hmem_norm : ((Ideal.absNorm p.asIdeal : ℕ) : 𝓞 K) ∈ p.asIdeal :=
      (Ideal.span_singleton_le_iff_mem p.asIdeal).mp (Ideal.span_singleton_absNorm_le p.asIdeal)
    rw [← hqr, Nat.cast_pow] at hmem_norm
    have hmem_l : (ℓ : 𝓞 K) ∈ p.asIdeal := p.isPrime.mem_of_pow_mem r hmem_norm
    exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem p.asIdeal).mpr hmem_l)
  have hprod_dvd : (∏ p ∈ s, p.asIdeal) ∣ Ideal.span {(ℓ : 𝓞 K)} := by
    apply Finset.prod_dvd_of_coprime
    · intro p₁ _ p₂ _ hne
      change IsCoprime p₁.asIdeal p₂.asIdeal
      rw [Ideal.isCoprime_iff_sup_eq]
      exact p₁.isMaximal.coprime_of_ne p₂.isMaximal (fun h => hne (HeightOneSpectrum.ext h))
    · exact hdvd_each
  have hnorm_dvd : (∏ p ∈ s, Ideal.absNorm p.asIdeal) ∣ ℓ ^ Module.finrank ℤ (𝓞 K) := by
    rw [← map_prod Ideal.absNorm, ← Ideal.absNorm_span_natCast (S := 𝓞 K) ℓ]
    exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hprod_dvd)
  have hnorm_le : ∏ p ∈ s, Ideal.absNorm p.asIdeal ≤ ℓ ^ Module.finrank ℤ (𝓞 K) :=
    Nat.le_of_dvd (pow_pos hℓ.pos _) hnorm_dvd
  have hlow : ℓ ^ s.card ≤ ∏ p ∈ s, Ideal.absNorm p.asIdeal := by
    calc
      ℓ ^ s.card = ∏ _p ∈ s, ℓ := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ s, Ideal.absNorm p.asIdeal := by
        apply Finset.prod_le_prod'
        intro p hp
        exact Nat.le_of_dvd (lt_trans Nat.zero_lt_one (HeightOneSpectrum.one_lt_absNorm p)) (hs p hp)
  exact (Nat.pow_le_pow_iff_right hℓ.one_lt).mp (hlow.trans hnorm_le)

private lemma prod_localFactor_prime_pow_eq_one_or_zero (E : WeierstrassCurve K)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (u : Finset (HeightOneSpectrum (𝓞 K)))
    (hu : ∀ p ∈ u, ¬ ℓ ∣ Ideal.absNorm p.asIdeal) :
    ∀ k : ℕ, (∏ p ∈ u, localFactor E p) (ℓ ^ k) = if k = 0 then 1 else 0 := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    intro k
    rw [Finset.prod_empty]
    cases k with
    | zero => simp
    | succ k =>
      have hne : ℓ ^ (k + 1) ≠ 1 := (one_lt_pow₀ hℓ.one_lt (Nat.succ_ne_zero k)).ne'
      simp [ArithmeticFunction.one_apply_ne hne]
  | insert p u hp ih =>
    intro k
    have hp_ndvd : ¬ ℓ ∣ Ideal.absNorm p.asIdeal := hu p (Finset.mem_insert_self p u)
    have hu' : ∀ q ∈ u, ¬ ℓ ∣ Ideal.absNorm q.asIdeal :=
      fun q hq => hu q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp, ArithmeticFunction.mul_apply]
    cases k with
    | zero =>
      simp only [pow_zero, ↓reduceIte]
      rw [Nat.divisorsAntidiagonal_one, Finset.sum_singleton]
      have h1 : localFactor E p 1 = 1 := (localFactor_isMultiplicative E p).1
      have h2 : (∏ q ∈ u, localFactor E q) 1 = 1 := by
        simpa using ih hu' 0
      simp [h1, h2]
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro ab hab
      obtain ⟨hab_mul, -⟩ := Nat.mem_divisorsAntidiagonal.mp hab
      have ha_dvd : ab.1 ∣ ℓ ^ (k + 1) := ⟨ab.2, hab_mul.symm⟩
      have hb_dvd : ab.2 ∣ ℓ ^ (k + 1) := ⟨ab.1, by rw [mul_comm, hab_mul]⟩
      obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hℓ).mp ha_dvd
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hℓ).mp hb_dvd
      rw [hi, hj] at hab_mul ⊢
      rw [← pow_add] at hab_mul
      have hij : i + j = k + 1 := (Nat.pow_right_injective hℓ.one_lt) hab_mul
      cases i with
      | zero =>
        have hj_ne : j ≠ 0 := by omega
        rw [ih hu' j, if_neg hj_ne, mul_zero]
      | succ i =>
        rw [localFactor_apply_prime_pow_of_not_dvd E p hℓ hp_ndvd (Nat.succ_pos i), zero_mul]

private lemma prod_localFactor_prime_pow_abs_le (E : WeierstrassCurve K)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (u : Finset (HeightOneSpectrum (𝓞 K))) :
    ∀ k : ℕ, |(∏ p ∈ u, localFactor E p) (ℓ ^ k)| ≤
      ((k + 1 : ℤ) ^ u.card) * ((ℓ ^ k : ℕ) : ℤ) ^ 3 := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    intro k
    rw [Finset.prod_empty, Finset.card_empty, pow_zero, one_mul]
    by_cases h : ℓ ^ k = 1
    · rw [h]
      simp
    · rw [ArithmeticFunction.one_apply_ne h, abs_zero]
      positivity
  | insert p u hp ih =>
    intro k
    rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp, ArithmeticFunction.mul_apply]
    have hsub :
        ∑ ab ∈ (ℓ ^ k).divisorsAntidiagonal,
          |localFactor E p ab.1 * (∏ q ∈ u, localFactor E q) ab.2| ≤
        ∑ _ab ∈ (ℓ ^ k).divisorsAntidiagonal,
          ((k + 1 : ℤ) ^ u.card) * ((ℓ ^ k : ℕ) : ℤ) ^ 3 := by
      apply Finset.sum_le_sum
      intro ab hab
      obtain ⟨hab_mul, -⟩ := Nat.mem_divisorsAntidiagonal.mp hab
      have hb_dvd : ab.2 ∣ ℓ ^ k := ⟨ab.1, by rw [mul_comm, hab_mul]⟩
      obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hℓ).mp hb_dvd
      have h1 : |localFactor E p ab.1| ≤ (ab.1 : ℤ) ^ 3 := localFactor_abs_le E p ab.1
      have h2 : |(∏ q ∈ u, localFactor E q) ab.2| ≤
          ((j + 1 : ℤ) ^ u.card) * ((ab.2 : ℕ) : ℤ) ^ 3 := by
        rw [hj_eq]
        exact ih j
      have hj1 : ((j + 1 : ℤ) ^ u.card) ≤ ((k + 1 : ℤ) ^ u.card) := by
        gcongr
      calc
        |localFactor E p ab.1 * (∏ q ∈ u, localFactor E q) ab.2|
            = |localFactor E p ab.1| * |(∏ q ∈ u, localFactor E q) ab.2| := abs_mul _ _
        _ ≤ (ab.1 : ℤ) ^ 3 * (((j + 1 : ℤ) ^ u.card) * (ab.2 : ℤ) ^ 3) := by gcongr
        _ = ((j + 1 : ℤ) ^ u.card) * ((ab.1 * ab.2 : ℕ) : ℤ) ^ 3 := by push_cast; ring
        _ = ((j + 1 : ℤ) ^ u.card) * ((ℓ ^ k : ℕ) : ℤ) ^ 3 := by rw [hab_mul]
        _ ≤ ((k + 1 : ℤ) ^ u.card) * ((ℓ ^ k : ℕ) : ℤ) ^ 3 := by gcongr
    have hcard : (ℓ ^ k).divisorsAntidiagonal.card ≤ k + 1 := by
      have hle : (ℓ ^ k).divisorsAntidiagonal.card ≤ (ℓ ^ k).divisors.card := by
        apply Finset.card_le_card_of_injOn Prod.fst
        · intro ab hab
          exact Nat.fst_mem_divisors_of_mem_antidiagonal hab
        · intro ab hab cd hcd hfst
          obtain ⟨hab_mul, hne0⟩ := Nat.mem_divisorsAntidiagonal.mp hab
          obtain ⟨hcd_mul, -⟩ := Nat.mem_divisorsAntidiagonal.mp hcd
          have ha0 : ab.1 ≠ 0 := by
            intro h0
            rw [h0, zero_mul] at hab_mul
            exact hne0 hab_mul.symm
          have hsnd : ab.2 = cd.2 := by
            apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha0)
            rw [hab_mul, hfst, hcd_mul]
          exact Prod.ext hfst hsnd
      rw [Nat.divisors_prime_pow hℓ, Finset.card_map, Finset.card_range] at hle
      exact hle
    calc
      |∑ ab ∈ (ℓ ^ k).divisorsAntidiagonal,
          localFactor E p ab.1 * (∏ q ∈ u, localFactor E q) ab.2|
          ≤ ∑ ab ∈ (ℓ ^ k).divisorsAntidiagonal,
              |localFactor E p ab.1 * (∏ q ∈ u, localFactor E q) ab.2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ab ∈ (ℓ ^ k).divisorsAntidiagonal,
            ((k + 1 : ℤ) ^ u.card) * ((ℓ ^ k : ℕ) : ℤ) ^ 3 := hsub
      _ = ((ℓ ^ k).divisorsAntidiagonal.card : ℤ) *
            (((k + 1 : ℤ) ^ u.card) * ((ℓ ^ k : ℕ) : ℤ) ^ 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k + 1 : ℤ)) * (((k + 1 : ℤ) ^ u.card) * ((ℓ ^ k : ℕ) : ℤ) ^ 3) := by
          have hcard' : ((ℓ ^ k).divisorsAntidiagonal.card : ℤ) ≤ k + 1 := by exact_mod_cast hcard
          gcongr
      _ = ((k + 1 : ℤ) ^ (u.card + 1)) * ((ℓ ^ k : ℕ) : ℤ) ^ 3 := by
          rw [pow_succ]
          ring

private lemma LFunction_isMultiplicative (E : WeierstrassCurve K) :
    E.LFunction.IsMultiplicative := by
  exact ArithmeticFunction.isMultiplicative_eulerProduct _ (localFactor_isMultiplicative E)

private lemma LFunction_prime_pow_abs_le (E : WeierstrassCurve K)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (e : ℕ) :
    |E.LFunction (ℓ ^ e)| ≤ ((ℓ ^ e : ℕ) : ℤ) ^ (Module.finrank ℤ (𝓞 K) + 3) := by
  classical
  have : Northcott (fun p : HeightOneSpectrum (𝓞 K) =>
      Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K))) :=
    northcott_card_residueField
  have hev := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries
    (fun p : HeightOneSpectrum (𝓞 K) =>
      Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K)))
    (fun p : HeightOneSpectrum (𝓞 K) =>
      (E.baseChange (p.adicCompletion K)).localPowerSeries (p.adicCompletionIntegers K))
    (fun p => localPowerSeries_constantCoeff _) (ℓ ^ e)
  obtain ⟨s, hs⟩ := hev.exists
  have hEq : E.LFunction (ℓ ^ e) = (∏ p ∈ s, localFactor E p) (ℓ ^ e) := hs.symm
  rw [hEq]
  let s₁ := s.filter (fun p => ℓ ∣ Ideal.absNorm p.asIdeal)
  let s₂ := s.filter (fun p => ¬ ℓ ∣ Ideal.absNorm p.asIdeal)
  have hprod_split : (∏ p ∈ s, localFactor E p) =
      (∏ p ∈ s₁, localFactor E p) * (∏ p ∈ s₂, localFactor E p) := by
    rw [← Finset.prod_filter_mul_prod_filter_not s (fun p => ℓ ∣ Ideal.absNorm p.asIdeal)]
  have heval : (∏ p ∈ s, localFactor E p) (ℓ ^ e) = (∏ p ∈ s₁, localFactor E p) (ℓ ^ e) := by
    rw [hprod_split, ArithmeticFunction.mul_apply]
    have hmem : (ℓ ^ e, 1) ∈ (ℓ ^ e).divisorsAntidiagonal := by
      rw [Nat.mem_divisorsAntidiagonal]
      exact ⟨mul_one _, pow_ne_zero e hℓ.ne_zero⟩
    rw [Finset.sum_eq_single (ℓ ^ e, 1)]
    · have h2 : (∏ p ∈ s₂, localFactor E p) 1 = 1 := by
        simpa using prod_localFactor_prime_pow_eq_one_or_zero E hℓ s₂
          (fun p hp => (Finset.mem_filter.mp hp).2) 0
      rw [h2, mul_one]
    · intro ab hab hne
      obtain ⟨hab_mul, -⟩ := Nat.mem_divisorsAntidiagonal.mp hab
      have hb_dvd : ab.2 ∣ ℓ ^ e := ⟨ab.1, by rw [mul_comm, hab_mul]⟩
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hℓ).mp hb_dvd
      have hj_ne : j ≠ 0 := by
        intro h0
        subst h0
        rw [pow_zero] at hj
        have ha_eq : ab.1 = ℓ ^ e := by rw [hj, mul_one] at hab_mul; exact hab_mul
        exact hne (Prod.ext ha_eq hj)
      rw [hj, prod_localFactor_prime_pow_eq_one_or_zero E hℓ s₂
        (fun p hp => (Finset.mem_filter.mp hp).2) j, if_neg hj_ne, mul_zero]
    · intro habs
      exact (habs hmem).elim
  rw [heval]
  have hs₁_card : s₁.card ≤ Module.finrank ℤ (𝓞 K) :=
    card_primes_dvd_absNorm_le hℓ s₁ (fun p hp => (Finset.mem_filter.mp hp).2)
  have hbound := prod_localFactor_prime_pow_abs_le E hℓ s₁ e
  have he_le : (e + 1 : ℤ) ≤ ((ℓ ^ e : ℕ) : ℤ) := by
    have h1 : e + 1 ≤ 2 ^ e := Nat.lt_two_pow_self
    have h2 : 2 ^ e ≤ ℓ ^ e := Nat.pow_le_pow_left hℓ.two_le e
    exact_mod_cast h1.trans h2
  have hpow1 : (e + 1 : ℤ) ^ s₁.card ≤ ((ℓ ^ e : ℕ) : ℤ) ^ Module.finrank ℤ (𝓞 K) := by
    calc
      (e + 1 : ℤ) ^ s₁.card ≤ ((ℓ ^ e : ℕ) : ℤ) ^ s₁.card := by gcongr
      _ ≤ ((ℓ ^ e : ℕ) : ℤ) ^ Module.finrank ℤ (𝓞 K) :=
        pow_le_pow_right₀ (by exact_mod_cast Nat.one_le_pow e ℓ hℓ.pos) hs₁_card
  calc
    |(∏ p ∈ s₁, localFactor E p) (ℓ ^ e)|
        ≤ ((e + 1 : ℤ) ^ s₁.card) * ((ℓ ^ e : ℕ) : ℤ) ^ 3 := hbound
    _ ≤ ((ℓ ^ e : ℕ) : ℤ) ^ Module.finrank ℤ (𝓞 K) * ((ℓ ^ e : ℕ) : ℤ) ^ 3 := by gcongr
    _ = ((ℓ ^ e : ℕ) : ℤ) ^ (Module.finrank ℤ (𝓞 K) + 3) := by rw [← pow_add]

private lemma LFunction_abs_le (E : WeierstrassCurve K) {n : ℕ} (hn : n ≠ 0) :
    |E.LFunction n| ≤ (n : ℤ) ^ (Module.finrank ℤ (𝓞 K) + 3) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact (hn rfl).elim
  | one =>
    rw [(LFunction_isMultiplicative E).1]
    simp
  | prime_pow p k hp hk =>
    exact LFunction_prime_pow_abs_le E hp k
  | coprime a b ha hb hcop iha ihb =>
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    rw [(LFunction_isMultiplicative E).2 hcop, abs_mul, Nat.cast_mul, mul_pow]
    exact mul_le_mul (iha ha0) (ihb hb0) (abs_nonneg _) (by positivity)

private lemma abscissaOfAbsConv_LFunction_lt_top (E : WeierstrassCurve K) :
    LSeries.abscissaOfAbsConv ((↑) ∘ E.LFunction) < ⊤ := by
  set B : ℕ := Module.finrank ℤ (𝓞 K) + 3
  have hle : LSeries.abscissaOfAbsConv ((↑) ∘ E.LFunction) ≤ ((B : ℝ) + 1 : ℝ) := by
    apply LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow (x := (B : ℝ))
    refine ⟨1, fun n hn => ?_⟩
    rw [one_mul, Function.comp_apply, Complex.norm_intCast, Real.rpow_natCast]
    have h := LFunction_abs_le E hn
    exact_mod_cast h
  exact hle.trans_lt (EReal.coe_lt_top _)

end EulerProductBound

end WeakBSDNonvanishing

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H1_R1.H1 := by
  intro K _ _ _ E _ L hL
  have ha : LSeries.abscissaOfAbsConv ((↑) ∘ E.LFunction) < ⊤ :=
    WeakBSDNonvanishing.abscissaOfAbsConv_LFunction_lt_top E
  have htend : Filter.Tendsto (fun x : ℝ => E.LSeries (x : ℂ)) Filter.atTop
      (nhds (((E.LFunction 1 : ℤ) : ℂ))) :=
    LSeries.tendsto_atTop ha
  rw [(WeakBSDNonvanishing.LFunction_isMultiplicative E).1, Int.cast_one] at htend
  have hne : ∀ᶠ x : ℝ in Filter.atTop, E.LSeries (x : ℂ) ≠ 0 :=
    htend.eventually (isOpen_ne.mem_nhds one_ne_zero)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hne
  let M' : ℝ := max M 2
  let z₀ : ℂ := ((M' + 1 : ℝ) : ℂ)
  have hz₀ : meromorphicOrderAt L z₀ ≠ ⊤ := by
    intro htop
    have hev : L =ᶠ[nhdsWithin z₀ {z₀}ᶜ] 0 := meromorphicOrderAt_eq_top_iff.mp htop
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hzero⟩ := hev
    let w : ℂ := ((M' + 1 + ε / 2 : ℝ) : ℂ)
    have hdist : dist w z₀ < ε := by
      change dist ((M' + 1 + ε / 2 : ℝ) : ℂ) ((M' + 1 : ℝ) : ℂ) < ε
      rw [Complex.dist_eq, ← Complex.ofReal_sub]
      simp only [Complex.norm_real, Real.norm_eq_abs, add_sub_cancel_left]
      rw [abs_of_pos (half_pos hε)]
      linarith
    have hw_ne : w ≠ z₀ := by
      intro h
      have hre := congrArg Complex.re h
      simp only [w, z₀, Complex.ofReal_re] at hre
      linarith
    have hw_zero : L w = 0 := hzero hdist hw_ne
    have hw_re : (3 / 2 : ℝ) < w.re := by
      simp only [w, Complex.ofReal_re, M']
      have : (2 : ℝ) ≤ max M 2 := le_max_right M 2
      linarith
    have hw_eq : L w = E.LSeries w := hL.2 w hw_re
    have hw_ge : M ≤ M' + 1 + ε / 2 := by
      have : M ≤ max M 2 := le_max_left M 2
      linarith
    have hw_ne0 : E.LSeries w ≠ 0 := hM (M' + 1 + ε / 2) hw_ge
    exact hw_ne0 (hw_eq.symm.trans hw_zero)
  exact hL.1.exists_meromorphicOrderAt_ne_top_iff_forall.mp ⟨z₀, hz₀⟩ 1
