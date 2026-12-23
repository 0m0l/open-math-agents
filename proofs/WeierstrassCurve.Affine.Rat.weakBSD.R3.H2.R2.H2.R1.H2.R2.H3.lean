import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R2
import Mathlib

namespace E27CongruentTwist

open scoped NumberField Polynomial
open WeierstrassCurve IsDedekindDomain IsLocalRing

/-- The congruent-number elliptic curve `E_d : y^2 = x^3 - d^2 x` over `ℚ`. -/
noncomputable def Ed (d : ℕ) : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, -((d : ℚ) ^ 2), 0⟩

/-- The residue field of `v.adicCompletionIntegers ℚ` is ring-isomorphic to `ZMod p` where
`p = Rat.HeightOneSpectrum.primesEquiv v`. -/
noncomputable def residueFieldEquivZMod (v : HeightOneSpectrum (𝓞 ℚ)) :
    ResidueField (v.adicCompletionIntegers ℚ) ≃+*
      ZMod (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  have : Fact (Nat.Prime (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  let e : v.adicCompletionIntegers ℚ ≃+* ℤ_[Rat.HeightOneSpectrum.primesEquiv v] :=
    Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v
  have hIJ : IsLocalRing.maximalIdeal ℤ_[Rat.HeightOneSpectrum.primesEquiv v] =
      (IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ)).map e.toRingHom :=
    (IsLocalRing.eq_maximalIdeal (Ideal.map_isMaximal_of_equiv e)).symm
  exact (Ideal.quotientEquiv _ _ e hIJ).trans PadicInt.residueField

theorem residueCard (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  have : Fact (Nat.Prime (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  rw [Nat.card_congr (residueFieldEquivZMod v).toEquiv, Nat.card_eq_fintype_card, ZMod.card]

theorem isMultiplicative_LFunction (E : WeierstrassCurve ℚ) :
    ArithmeticFunction.IsMultiplicative E.LFunction := by
  refine ArithmeticFunction.isMultiplicative_eulerProduct _ fun v => ?_
  have hpow : IsPrimePow (Nat.card (ResidueField (v.adicCompletionIntegers ℚ))) := by
    rw [residueCard v]
    exact (Rat.HeightOneSpectrum.primesEquiv v).2.isPrimePow
  have hcc : PowerSeries.constantCoeff
      ((E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)) = 1 := by
    rw [WeierstrassCurve.localPowerSeries]
    simp
  exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hpow _ hcc

private theorem northcott_residueCard :
    Northcott (fun v : HeightOneSpectrum (𝓞 ℚ) =>
      Nat.card (ResidueField (v.adicCompletionIntegers ℚ))) := by
  refine ⟨fun B => ?_⟩
  have hsub : {v : HeightOneSpectrum (𝓞 ℚ) |
      Nat.card (ResidueField (v.adicCompletionIntegers ℚ)) ≤ B} ⊆
      (fun v : HeightOneSpectrum (𝓞 ℚ) => (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) ⁻¹'
        Set.Iic B := by
    intro v hv
    simpa [residueCard v] using hv
  refine Set.Finite.subset ?_ hsub
  refine Set.Finite.preimage ?_ (Set.finite_Iic B)
  intro x _ y _ hxy
  exact Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext hxy)

/-- Helper: applying `primesEquiv` to `primesEquiv.symm (⟨p, hp⟩ : Nat.Primes)` recovers `p`. -/
private theorem primesEquiv_symm_val (p : ℕ) (hp : p.Prime) :
    let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes)
    (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := by
  intro v
  have h : Rat.HeightOneSpectrum.primesEquiv v = (⟨p, hp⟩ : Nat.Primes) :=
    Equiv.apply_symm_apply Rat.HeightOneSpectrum.primesEquiv (⟨p, hp⟩ : Nat.Primes)
  exact congrArg Subtype.val h

/-- Evaluation of `E.LFunction` at a prime power `p ^ k` equals the `k`-th coefficient of the
local power series at the height-one prime above `p`. -/
theorem LFunction_prime_pow (E : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes)
    E.LFunction (p ^ k) =
      ((E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)).coeff k := by
  intro v
  classical
  let q : HeightOneSpectrum (𝓞 ℚ) → ℕ :=
    fun w => Nat.card (ResidueField (w.adicCompletionIntegers ℚ))
  let f : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ :=
    fun w => (E.baseChange (w.adicCompletion ℚ)).localPowerSeries (w.adicCompletionIntegers ℚ)
  have : Northcott q := northcott_residueCard
  have hcc : ∀ w, (f w).constantCoeff = 1 := fun w => by
    simp [f, WeierstrassCurve.localPowerSeries]
  have hev := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q f hcc (p ^ k)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨s₀, hs₀⟩ := hev
  let s : Finset (HeightOneSpectrum (𝓞 ℚ)) := insert v s₀
  have hprod : (∏ w ∈ s, ArithmeticFunction.ofPowerSeries (q w) (f w)) (p ^ k) =
      E.LFunction (p ^ k) :=
    hs₀ s (Finset.subset_insert v s₀)
  rw [← hprod]
  have hmem : v ∈ s := Finset.mem_insert_self v s₀
  rw [← Finset.mul_prod_erase s _ hmem, ArithmeticFunction.mul_apply]
  have hqv : q v = p := by
    dsimp only [q, v]
    rw [residueCard, primesEquiv_symm_val]
  have herase : ∀ (t : Finset (HeightOneSpectrum (𝓞 ℚ))), v ∉ t →
      ∀ j : ℕ, (∏ w ∈ t, ArithmeticFunction.ofPowerSeries (q w) (f w)) (p ^ j) =
        if j = 0 then 1 else 0 := by
    intro t ht
    induction t using Finset.induction_on with
    | empty =>
      intro j
      simp only [Finset.prod_empty, ArithmeticFunction.one_apply]
      by_cases hj : j = 0
      · simp [hj]
      · simp [hj, hp.ne_one]
    | insert w t hwt ih =>
      intro j
      have hwv : w ≠ v := fun h => ht (h ▸ Finset.mem_insert_self w t)
      have hvt : v ∉ t := fun h => ht (Finset.mem_insert_of_mem h)
      have hqw_ne : q w ≠ p := by
        intro h
        apply hwv
        have : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
          rw [← residueCard w, ← residueCard v]
          exact h.trans hqv.symm
        exact Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext this)
      have hqw_prime : (q w).Prime := by
        rw [show q w = (Rat.HeightOneSpectrum.primesEquiv w : ℕ) from residueCard w]
        exact (Rat.HeightOneSpectrum.primesEquiv w).2
      rw [Finset.prod_insert hwt, ArithmeticFunction.mul_apply]
      have hterm : ∀ x ∈ (p ^ j).divisorsAntidiagonal,
          ArithmeticFunction.ofPowerSeries (q w) (f w) x.1 *
            (∏ u ∈ t, ArithmeticFunction.ofPowerSeries (q u) (f u)) x.2 =
          if x = (1, p ^ j) then (if j = 0 then 1 else 0) else 0 := by
        rintro ⟨a, b⟩ hab
        have hmul : a * b = p ^ j := (Nat.mem_divisorsAntidiagonal.mp hab).1
        have ha_dvd : a ∣ p ^ j := ⟨b, hmul.symm⟩
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp ha_dvd
        by_cases hi0 : i = 0
        · subst hi0
          simp only [pow_zero, one_mul] at hmul
          subst hmul
          simp only [pow_zero, ArithmeticFunction.ofPowerSeries_apply_one, hcc w, one_mul,
            ih hvt j, ↓reduceIte]
        · have hnotpow : ¬ ∃ r, (q w) ^ r = p ^ i := by
            rintro ⟨r, hr⟩
            have hr0 : r ≠ 0 := by
              intro h0
              rw [h0, pow_zero] at hr
              exact hi0 (Nat.pow_eq_one.mp hr.symm |>.resolve_left hp.ne_one)
            have hdvd : q w ∣ p ^ i := hr ▸ dvd_pow_self (q w) hr0
            have hdvd' : q w ∣ p := hqw_prime.dvd_of_dvd_pow hdvd
            exact hqw_ne ((Nat.prime_dvd_prime_iff_eq hqw_prime hp).mp hdvd')
          rw [ArithmeticFunction.ofPowerSeries_apply hqw_prime.one_lt,
            Function.extend_apply' _ _ _ hnotpow, Pi.zero_apply, zero_mul]
          have hne : (p ^ i, b) ≠ (1, p ^ j) := by
            intro h
            have h1 : p ^ i = 1 := congrArg Prod.fst h
            exact hi0 (Nat.pow_eq_one.mp h1 |>.resolve_left hp.ne_one)
          simp [hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      have hmem1 : (1, p ^ j) ∈ (p ^ j).divisorsAntidiagonal := by
        rw [Nat.mem_divisorsAntidiagonal]
        exact ⟨one_mul _, pow_ne_zero j hp.ne_zero⟩
      simp [hmem1]
  have hsum : ∀ x ∈ (p ^ k).divisorsAntidiagonal,
      ArithmeticFunction.ofPowerSeries (q v) (f v) x.1 *
        (∏ w ∈ s.erase v, ArithmeticFunction.ofPowerSeries (q w) (f w)) x.2 =
      if x = (p ^ k, 1) then (f v).coeff k else 0 := by
    rintro ⟨a, b⟩ hab
    have hmul : a * b = p ^ k := (Nat.mem_divisorsAntidiagonal.mp hab).1
    have hb_dvd : b ∣ p ^ k := ⟨a, (mul_comm b a).trans hmul |>.symm⟩
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hb_dvd
    rw [herase (s.erase v) (Finset.notMem_erase v s) j]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [pow_zero, mul_one] at hmul
      subst hmul
      simp only [pow_zero, ↓reduceIte, mul_one, hqv]
      exact ArithmeticFunction.ofPowerSeries_apply_pow hp.one_lt (f v) k
    · have hne : (a, p ^ j) ≠ (p ^ k, 1) := by
        intro h
        have h1 : p ^ j = 1 := congrArg Prod.snd h
        exact hj0 (Nat.pow_eq_one.mp h1 |>.resolve_left hp.ne_one)
      simp [hj0, hne]
  rw [Finset.sum_congr rfl hsum, Finset.sum_ite_eq']
  have hmem2 : (p ^ k, 1) ∈ (p ^ k).divisorsAntidiagonal := by
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨mul_one _, pow_ne_zero k hp.ne_zero⟩
  simp [hmem2, f, v]

/-! ### Section 2: Power series inversion for local polynomials -/

theorem invOfUnit_one_coeff (k : ℕ) :
    (PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1).coeff k = if k = 0 then 1 else 0 := by
  have h : PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 := by
    simpa using (PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) (1 : ℤˣ) (by simp))
  rw [h]
  simp [PowerSeries.coeff_one]

/-- Scaling the linear coefficient of `1 - a X + q X^2` by `ε` with `ε^2 = 1` multiplies the
`k`-th coefficient of its reciprocal power series by `ε^k`. -/
theorem invOfUnit_quad_scale (a q ε : ℤ) (hε : ε ^ 2 = 1) (k : ℕ) :
    (PowerSeries.invOfUnit
        (((1 - Polynomial.C (ε * a) * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 : ℤ[X]) :
          PowerSeries ℤ)) 1).coeff k =
      ε ^ k *
        (PowerSeries.invOfUnit
          (((1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 : ℤ[X]) :
            PowerSeries ℤ)) 1).coeff k := by
  let P₁ : PowerSeries ℤ :=
    ((1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 : ℤ[X]) : PowerSeries ℤ)
  let P₂ : PowerSeries ℤ :=
    ((1 - Polynomial.C (ε * a) * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 : ℤ[X]) :
      PowerSeries ℤ)
  let s₁ : PowerSeries ℤ := PowerSeries.invOfUnit P₁ 1
  let s₂ : PowerSeries ℤ := PowerSeries.invOfUnit P₂ 1
  let g : PowerSeries ℤ := PowerSeries.mk fun n => ε ^ n * s₁.coeff n
  have hP₁_cc : P₁.constantCoeff = (1 : ℤˣ) := by simp [P₁]
  have hP₂_cc : P₂.constantCoeff = (1 : ℤˣ) := by simp [P₂]
  have hmul₁ : P₁ * s₁ = 1 := PowerSeries.mul_invOfUnit P₁ 1 hP₁_cc
  have hmul₂ : P₂ * s₂ = 1 := PowerSeries.mul_invOfUnit P₂ 1 hP₂_cc
  have hpoly_coeff : ∀ (b c : ℤ) (i : ℕ),
      (((1 - Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 : ℤ[X]) :
        PowerSeries ℤ)).coeff i =
      if i = 0 then 1 else if i = 1 then -b else if i = 2 then c else 0 := by
    intro b c i
    rw [Polynomial.coeff_coe, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
    rcases i with _ | _ | _ | i <;> simp [Polynomial.coeff_one]
  have hP₂_eq : ∀ i : ℕ, P₂.coeff i = ε ^ i * P₁.coeff i := by
    intro i
    dsimp only [P₁, P₂]
    rw [hpoly_coeff a q i, hpoly_coeff (ε * a) q i]
    rcases i with _ | _ | _ | i
    · simp
    · simp
    · simp [hε]
    · simp
  have hg_mul : P₂ * g = 1 := by
    ext n
    have hmul_eq : (P₂ * g).coeff n = ε ^ n * (P₁ * s₁).coeff n := by
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hadd : p.1 + p.2 = n := by simpa using hp
      rw [hP₂_eq p.1]
      dsimp only [g]
      rw [PowerSeries.coeff_mk]
      calc (ε ^ p.1 * P₁.coeff p.1) * (ε ^ p.2 * s₁.coeff p.2)
          = (ε ^ p.1 * ε ^ p.2) * (P₁.coeff p.1 * s₁.coeff p.2) := by ring
        _ = ε ^ (p.1 + p.2) * (P₁.coeff p.1 * s₁.coeff p.2) := by rw [← pow_add]
        _ = ε ^ n * (P₁.coeff p.1 * s₁.coeff p.2) := by rw [hadd]
    rw [hmul_eq, hmul₁]
    rcases n with _ | n <;> simp [PowerSeries.coeff_one]
  have hs₂_eq : s₂ = g := by
    calc s₂ = 1 * s₂ := (one_mul s₂).symm
      _ = (g * P₂) * s₂ := by rw [mul_comm g P₂, hg_mul]
      _ = g * (P₂ * s₂) := mul_assoc g P₂ s₂
      _ = g * 1 := by rw [hmul₂]
      _ = g := mul_one g
  change s₂.coeff k = ε ^ k * s₁.coeff k
  rw [hs₂_eq, PowerSeries.coeff_mk]

theorem invOfUnit_quad_zero_odd (q : ℤ) {k : ℕ} (hk : Odd k) :
    (PowerSeries.invOfUnit
        (((1 - Polynomial.C (0 : ℤ) * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 : ℤ[X]) :
          PowerSeries ℤ)) 1).coeff k = 0 := by
  have h := invOfUnit_quad_scale 0 q (-1) (by norm_num) k
  simp only [mul_zero, hk.neg_one_pow] at h
  omega

/-! ### Section 3: Valuations at rational primes -/

private theorem val_add_eq_left {K : Type*} [Field K]
    {v : Valuation K (WithZero (Multiplicative ℤ))} {x y : K} (h : v y < v x) :
    v (x + y) = v x :=
  (v.map_add_of_distinct_val h.ne').trans (max_eq_left h.le)

private theorem valuation_irreducible_eq {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] {ϖ : R}
    (hϖ : Irreducible ϖ) :
    IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K ϖ) =
      Multiplicative.ofAdd (-1 : ℤ) := by
  rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  exact (IsDiscreteValuationRing.maximalIdeal R).intValuation_singleton hϖ.ne_zero
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ)

/-- The natural number `p` is a uniformizer of `v.adicCompletionIntegers ℚ` where `v` is the
height-one prime above `p`. -/
theorem valuation_prime_eq (p : ℕ) (hp : p.Prime) :
    let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes)
    let R := v.adicCompletionIntegers ℚ
    let K := v.adicCompletion ℚ
    IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (p : K) = Multiplicative.ofAdd (-1 : ℤ) := by
  intro v R K
  have : Fact (Nat.Prime (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  let e : R ≃+* ℤ_[Rat.HeightOneSpectrum.primesEquiv v] :=
    Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v
  have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := primesEquiv_symm_val p hp
  have hirr_padic : Irreducible ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) :
      ℤ_[Rat.HeightOneSpectrum.primesEquiv v]) :=
    PadicInt.irreducible_p
  have hirr : Irreducible (p : R) := by
    have hmap : e (p : R) = ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) :
        ℤ_[Rat.HeightOneSpectrum.primesEquiv v]) := by
      rw [map_natCast]
      exact congrArg Nat.cast hpv.symm
    have hirr_e : Irreducible (e (p : R)) := hmap ▸ hirr_padic
    exact (MulEquiv.irreducible_iff e.toMulEquiv).mp hirr_e
  simpa [map_natCast] using valuation_irreducible_eq (R := R) (K := K) hirr

/-- If `¬ p ∣ m`, then `m` has valuation `1` in `v.adicCompletion ℚ`. -/
theorem valuation_nat_eq_one_of_not_dvd {p m : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) :
    let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes)
    let R := v.adicCompletionIntegers ℚ
    let K := v.adicCompletion ℚ
    IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (m : K) = 1 := by
  intro v R K
  have hnotmem : (m : R) ∉ IsLocalRing.maximalIdeal R := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    intro h0
    have hz : residueFieldEquivZMod v (IsLocalRing.residue R (m : R)) = 0 := by
      rw [h0, map_zero]
    have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := primesEquiv_symm_val p hp
    rw [map_natCast] at hz
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ∣ m :=
      (ZMod.natCast_eq_zero_iff m _).mp (by simpa using hz)
    rw [hpv] at hdvd
    exact hnd hdvd
  have hle : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K (m : R)) ≤ 1 :=
    IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  have hnotlt : ¬ IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K (m : R)) < 1 := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hnotmem
  have heq : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K (m : R)) = 1 :=
    le_antisymm hle (not_lt.mp hnotlt)
  simpa using heq

/-- If `d` is squarefree and `p ∣ d`, then `valuation (d : K) = ofAdd (-1)`. -/
theorem valuation_of_squarefree_dvd {p d : ℕ} (hp : p.Prime) (hd : Squarefree d) (hdvd : p ∣ d) :
    let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes)
    let R := v.adicCompletionIntegers ℚ
    let K := v.adicCompletion ℚ
    IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (d : K) = Multiplicative.ofAdd (-1 : ℤ) := by
  intro v R K
  obtain ⟨m, rfl⟩ := hdvd
  have hnd : ¬ p ∣ m := by
    intro hm
    have hsq : p * p ∣ p * m := mul_dvd_mul_left p hm
    exact hp.not_isUnit (hd p hsq)
  rw [Nat.cast_mul, map_mul, valuation_prime_eq p hp, valuation_nat_eq_one_of_not_dvd hp hnd,
    mul_one]

/-- Helper: `x ∈ K` has `val x ≤ 1` iff `x` lifts to `R`. -/
private theorem mem_ring_of_valuation_le_one {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] {x : K}
    (hx : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) x ≤ 1) :
    ∃ r : R, algebraMap R K r = x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hb0 : (b : R) ≠ 0 := nonZeroDivisors.ne_zero hb
  by_cases ha0 : a = 0
  · exact ⟨0, by simp [ha0]⟩
  · have hval : IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K a) ≤
        IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K b) := by
      rw [map_div₀] at hx
      have hbp : (0 : WithZero (Multiplicative ℤ)) <
          IsDedekindDomain.HeightOneSpectrum.valuation K
            (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K b) := by
        rw [zero_lt_iff, map_ne_zero]
        simpa using (FaithfulSMul.algebraMap_injective R K).ne hb0
      exact (div_le_one₀ hbp).mp hx
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hϖ
    obtain ⟨n, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hϖ
    have hvu : IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K (u : R)) = 1 := by
      have hle : IsDedekindDomain.HeightOneSpectrum.valuation K
          (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K (u : R)) ≤ 1 :=
        IsDedekindDomain.HeightOneSpectrum.valuation_le_one
          (IsDiscreteValuationRing.maximalIdeal R) (u : R)
      have hnotlt : ¬ IsDedekindDomain.HeightOneSpectrum.valuation K
          (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K (u : R)) < 1 := by
        rw [IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
        exact IsLocalRing.notMem_maximalIdeal.mpr u.isUnit
      exact le_antisymm hle (not_lt.mp hnotlt)
    have hvv : IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K (v : R)) = 1 := by
      have hle : IsDedekindDomain.HeightOneSpectrum.valuation K
          (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K (v : R)) ≤ 1 :=
        IsDedekindDomain.HeightOneSpectrum.valuation_le_one
          (IsDiscreteValuationRing.maximalIdeal R) (v : R)
      have hnotlt : ¬ IsDedekindDomain.HeightOneSpectrum.valuation K
          (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K (v : R)) < 1 := by
        rw [IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
        exact IsLocalRing.notMem_maximalIdeal.mpr v.isUnit
      exact le_antisymm hle (not_lt.mp hnotlt)
    have hvϖ := valuation_irreducible_eq (R := R) (K := K) hϖ
    simp only [map_mul, map_pow, hvu, hvv, one_mul, hvϖ] at hval
    have hnm : n ≤ m := by
      rw [← WithZero.coe_pow, ← WithZero.coe_pow, WithZero.coe_le_coe,
        ← ofAdd_nsmul, ← ofAdd_nsmul, Multiplicative.ofAdd_le] at hval
      simp only [nsmul_eq_mul, mul_neg, mul_one, neg_le_neg_iff] at hval
      exact_mod_cast hval
    refine ⟨(u * v⁻¹ : Rˣ) * ϖ ^ (m - n), ?_⟩
    have hpow : ϖ ^ m = ϖ ^ (m - n) * ϖ ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hnm]
    have hbv : algebraMap R K ((v : R) * ϖ ^ n) ≠ 0 := by
      simpa using (FaithfulSMul.algebraMap_injective R K).ne hb0
    rw [eq_div_iff hbv]
    have : (u : R) * ϖ ^ m = ((u * v⁻¹ : Rˣ) * ϖ ^ (m - n)) * ((v : R) * ϖ ^ n) := by
      rw [hpow, Units.val_mul]
      calc (u : R) * (ϖ ^ (m - n) * ϖ ^ n)
          = (u : R) * ((v⁻¹ : Rˣ) * (v : R)) * (ϖ ^ (m - n) * ϖ ^ n) := by
              rw [Units.inv_mul, mul_one]
        _ = (u : R) * (v⁻¹ : Rˣ) * ϖ ^ (m - n) * ((v : R) * ϖ ^ n) := by ring
    simpa [map_mul] using congrArg (algebraMap R K) this.symm

/-! ### Section 4A: Additive reduction of `E_d` at `p = 2` and odd `p ∣ d` -/

/-- For any squarefree `d`, `E_d` has additive reduction at `p = 2`, hence `localPolynomial = 1`. -/
theorem localPolynomial_Ed_two {d : ℕ} (hd : Squarefree d) :
    let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm (⟨2, Nat.prime_two⟩ : Nat.Primes)
    let R := v.adicCompletionIntegers ℚ
    let K := v.adicCompletion ℚ
    ((Ed d).baseChange K).localPolynomial R = 1 := by
  intro v R K
  let W := (Ed d).baseChange K
  let W' := W.minimal R
  let C : VariableChange K := (W.exists_isMinimal R).choose
  have hW'eq : W' = C • W := rfl
  let val := IsDedekindDomain.HeightOneSpectrum.valuation K
    (IsDiscreteValuationRing.maximalIdeal R)
  have hv2 : val (2 : K) = Multiplicative.ofAdd (-1 : ℤ) := valuation_prime_eq 2 Nat.prime_two
  have hv3 : val (3 : K) = 1 := valuation_nat_eq_one_of_not_dvd Nat.prime_two (by decide)
  have ha₁ : val W'.a₁ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_a₁_eq R W']
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  have ha₂ : val W'.a₂ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_a₂_eq R W']
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  have ha₃ : val W'.a₃ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_a₃_eq R W']
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  have ha₄ : val W'.a₄ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_a₄_eq R W']
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  have hW_a₁ : W.a₁ = 0 := by simp [W, Ed]
  have hW_a₂ : W.a₂ = 0 := by simp [W, Ed]
  have hW_a₃ : W.a₃ = 0 := by simp [W, Ed]
  have hW_a₄ : W.a₄ = -((d : K) ^ 2) := by simp [W, Ed]
  have hucancel : ∀ (n : ℕ) (x : K), (C.u : K) ^ n * ((↑(C.u⁻¹) : K) ^ n * x) = x := by
    intro n x
    rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have hu1 : (C.u : K) * W'.a₁ = 2 * C.s := by
    rw [hW'eq, variableChange_a₁, hW_a₁]
    simp
  have hu2 : (C.u : K) ^ 2 * W'.a₂ = 3 * C.r - C.s ^ 2 := by
    rw [hW'eq, variableChange_a₂, hW_a₁, hW_a₂, hucancel 2]
    ring
  have hu3 : (C.u : K) ^ 3 * W'.a₃ = 2 * C.t := by
    rw [hW'eq, variableChange_a₃, hW_a₁, hW_a₃, hucancel 3]
    ring
  have hu4 : (C.u : K) ^ 4 * W'.a₄ = -(d : K) ^ 2 + 3 * C.r ^ 2 - 2 * C.s * C.t := by
    rw [hW'eq, variableChange_a₄, hW_a₁, hW_a₂, hW_a₃, hW_a₄, hucancel 4]
    ring
  have hval_u : 1 ≤ val (C.u : K) := by
    by_contra hlt
    push Not at hlt
    have hu_le : val (C.u : K) ≤ val (2 : K) := by
      have hu_ne : val (C.u : K) ≠ 0 := by simp [val, C.u.ne_zero]
      obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hu_ne
      rw [← hg] at hlt ⊢
      rw [hv2, WithZero.coe_le_coe]
      rw [← WithZero.coe_one, WithZero.coe_lt_coe] at hlt
      change Multiplicative.toAdd g ≤ -1
      have : Multiplicative.toAdd g < 0 := hlt
      omega
    have hv_s : val C.s ≤ 1 := by
      have h1 : val (2 : K) * val C.s = val (C.u : K) * val W'.a₁ := by
        rw [← map_mul, ← map_mul, hu1]
      have h2 : val (2 : K) * val C.s ≤ val (2 : K) * 1 :=
        h1.le.trans (mul_le_mul' hu_le ha₁)
      have hv2_pos : (0 : WithZero (Multiplicative ℤ)) < val (2 : K) := by
        rw [hv2]; exact WithZero.zero_lt_coe _
      exact le_of_mul_le_mul_left h2 hv2_pos
    have hv_t : val C.t ≤ val (2 : K) ^ 2 := by
      have h1 : val (2 : K) * val C.t = val (C.u : K) ^ 3 * val W'.a₃ := by
        rw [← map_pow, ← map_mul, ← map_mul, hu3]
      have h2 : val (2 : K) * val C.t ≤ val (2 : K) ^ 3 * 1 :=
        h1.le.trans (mul_le_mul' (pow_le_pow_left' hu_le 3) ha₃)
      have h3 : val (2 : K) * val C.t ≤ val (2 : K) * val (2 : K) ^ 2 := by
        simpa [pow_succ', mul_one] using h2
      have hv2_pos : (0 : WithZero (Multiplicative ℤ)) < val (2 : K) := by
        rw [hv2]; exact WithZero.zero_lt_coe _
      exact le_of_mul_le_mul_left h3 hv2_pos
    have hv_2st : val (2 * C.s * C.t) ≤ val (2 : K) ^ 3 := by
      rw [map_mul, map_mul]
      calc val (2 : K) * val C.s * val C.t
          ≤ val (2 : K) * 1 * val (2 : K) ^ 2 :=
            mul_le_mul' (mul_le_mul' le_rfl hv_s) hv_t
        _ = val (2 : K) ^ 3 := by rw [mul_one, ← pow_succ']
    have hv_u4a4 : val ((C.u : K) ^ 4 * W'.a₄) ≤ val (2 : K) ^ 4 := by
      rw [map_mul, map_pow]
      calc val (C.u : K) ^ 4 * val W'.a₄
          ≤ val (2 : K) ^ 4 * 1 := mul_le_mul' (pow_le_pow_left' hu_le 4) ha₄
        _ = val (2 : K) ^ 4 := mul_one _
    have h2_lt_1 : val (2 : K) < 1 := by
      rw [hv2, ← WithZero.coe_one, WithZero.coe_lt_coe]
      decide
    have h4_le_3 : val (2 : K) ^ 4 ≤ val (2 : K) ^ 3 := by
      rw [pow_succ]
      exact mul_le_of_le_one_right zero_le h2_lt_1.le
    have hv_rhs : val (2 * C.s * C.t + (C.u : K) ^ 4 * W'.a₄) ≤ val (2 : K) ^ 3 :=
      (val.map_add _ _).trans (max_le hv_2st (hv_u4a4.trans h4_le_3))
    have h3r2 : 3 * C.r ^ 2 = (d : K) ^ 2 + (2 * C.s * C.t + (C.u : K) ^ 4 * W'.a₄) := by
      linear_combination -hu4
    by_cases h2d : 2 ∣ d
    · have hvd : val (d : K) = val (2 : K) := by
        rw [valuation_of_squarefree_dvd Nat.prime_two hd h2d, hv2]
      have hv_d2 : val ((d : K) ^ 2) = val (2 : K) ^ 2 := by rw [map_pow, hvd]
      have h3_lt_2 : val (2 : K) ^ 3 < val (2 : K) ^ 2 := by
        rw [pow_succ]
        have hpos : (0 : WithZero (Multiplicative ℤ)) < val (2 : K) ^ 2 := by
          rw [hv2, ← WithZero.coe_pow]; exact WithZero.zero_lt_coe _
        exact mul_lt_of_lt_one_right hpos h2_lt_1
      have hv_3r2 : val (3 * C.r ^ 2) = val (2 : K) ^ 2 := by
        rw [h3r2, val_add_eq_left (hv_rhs.trans_lt (hv_d2 ▸ h3_lt_2)), hv_d2]
      have hv_r2 : val C.r ^ 2 = val (2 : K) ^ 2 := by
        rwa [map_mul, hv3, one_mul, map_pow] at hv_3r2
      have hv_r : val C.r = val (2 : K) := by
        have hr0 : val C.r ≠ 0 := by
          intro h0; rw [h0, zero_pow (by decide), hv2] at hv_r2
          exact pow_ne_zero 2 WithZero.coe_ne_zero hv_r2.symm
        obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hr0
        rw [← hg, hv2] at hv_r2 ⊢
        rw [← WithZero.coe_pow, ← WithZero.coe_pow, WithZero.coe_inj] at hv_r2
        rw [WithZero.coe_inj]
        have : 2 * Multiplicative.toAdd g = 2 * (-1 : ℤ) := by
          simpa [pow_two, toAdd_mul, two_mul] using congrArg Multiplicative.toAdd hv_r2
        have hg_eq : Multiplicative.toAdd g = -1 := by omega
        exact Multiplicative.toAdd.injective (by simpa using hg_eq)
      have hv_u2a2 : val ((C.u : K) ^ 2 * W'.a₂) ≤ val (2 : K) ^ 2 := by
        rw [map_mul, map_pow]
        calc val (C.u : K) ^ 2 * val W'.a₂
            ≤ val (2 : K) ^ 2 * 1 := mul_le_mul' (pow_le_pow_left' hu_le 2) ha₂
          _ = val (2 : K) ^ 2 := mul_one _
      have h2_lt_1' : val (2 : K) ^ 2 < val (2 : K) := by
        rw [pow_two]
        have hpos : (0 : WithZero (Multiplicative ℤ)) < val (2 : K) := by
          rw [hv2]; exact WithZero.zero_lt_coe _
        exact mul_lt_of_lt_one_right hpos h2_lt_1
      have hs2_eq : C.s ^ 2 = 3 * C.r + -((C.u : K) ^ 2 * W'.a₂) := by linear_combination hu2
      have hv_s2 : val (C.s ^ 2) = val (2 : K) := by
        have hv_3r : val (3 * C.r) = val (2 : K) := by rw [map_mul, hv3, one_mul, hv_r]
        have hv_neg : val (-((C.u : K) ^ 2 * W'.a₂)) < val (3 * C.r) := by
          rw [Valuation.map_neg, hv_3r]; exact hv_u2a2.trans_lt h2_lt_1'
        rw [hs2_eq, val_add_eq_left hv_neg, hv_3r]
      rw [map_pow] at hv_s2
      have hs0 : val C.s ≠ 0 := by
        intro h0; rw [h0, zero_pow (by decide), hv2] at hv_s2
        exact WithZero.coe_ne_zero hv_s2.symm
      obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hs0
      rw [← hg, hv2, ← WithZero.coe_pow, WithZero.coe_inj] at hv_s2
      have : 2 * Multiplicative.toAdd g = -1 := by
        simpa [pow_two, toAdd_mul, two_mul] using congrArg Multiplicative.toAdd hv_s2
      omega
    · have hvd : val (d : K) = 1 := valuation_nat_eq_one_of_not_dvd Nat.prime_two h2d
      have hv_d2 : val ((d : K) ^ 2) = 1 := by rw [map_pow, hvd, one_pow]
      have h3_lt_1 : val (2 : K) ^ 3 < 1 := by
        rw [hv2, ← WithZero.coe_pow, ← WithZero.coe_one, WithZero.coe_lt_coe]
        decide
      have hv_3r2 : val (3 * C.r ^ 2) = 1 := by
        rw [h3r2, val_add_eq_left (hv_rhs.trans_lt (hv_d2 ▸ h3_lt_1)), hv_d2]
      have hv_r2 : val C.r ^ 2 = 1 := by
        rwa [map_mul, hv3, one_mul, map_pow] at hv_3r2
      have hv_r : val C.r = 1 := by
        have hr0 : val C.r ≠ 0 := by
          intro h0; rw [h0, zero_pow (by decide)] at hv_r2; exact zero_ne_one hv_r2
        obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hr0
        rw [← hg] at hv_r2 ⊢
        rw [← WithZero.coe_pow, ← WithZero.coe_one, WithZero.coe_inj] at hv_r2
        rw [← WithZero.coe_one, WithZero.coe_inj]
        have : 2 * Multiplicative.toAdd g = 0 := by
          simpa [pow_two, toAdd_mul, two_mul] using congrArg Multiplicative.toAdd hv_r2
        have hg_eq : Multiplicative.toAdd g = 0 := by omega
        exact Multiplicative.toAdd.injective (by simpa using hg_eq)
      obtain ⟨rR, hrR⟩ := mem_ring_of_valuation_le_one (R := R) hv_r.le
      have hr_not_mem : rR ∉ IsLocalRing.maximalIdeal R := by
        intro hmem
        have hlt1 : val (algebraMap R K rR) < 1 :=
          (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem _ _).mpr hmem
        rw [hrR, hv_r] at hlt1
        exact lt_irrefl 1 hlt1
      have hd_not_mem : (d : R) ∉ IsLocalRing.maximalIdeal R := by
        intro hmem
        have hlt1 : val (algebraMap R K (d : R)) < 1 :=
          (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem _ _).mpr hmem
        rw [map_natCast, hvd] at hlt1
        exact lt_irrefl 1 hlt1
      have hpv2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2 := primesEquiv_symm_val 2 Nat.prime_two
      have hz2 : ∀ x : R, x ∉ IsLocalRing.maximalIdeal R →
          residueFieldEquivZMod v (IsLocalRing.residue R x) = 1 := by
        intro x hx
        have hne : residueFieldEquivZMod v (IsLocalRing.residue R x) ≠ 0 := by
          intro h0
          apply hx
          rw [← IsLocalRing.residue_eq_zero_iff]
          exact (residueFieldEquivZMod v).injective (by simpa using h0)
        have hcast : ∀ (q : ℕ) (hq : q = 2) (y : ZMod q), y ≠ 0 → y = 1 := by
          rintro _ rfl y hy; revert y hy; decide
        exact hcast _ hpv2 _ hne
      have hsub_mem : rR - (d : R) ∈ IsLocalRing.maximalIdeal R := by
        rw [← IsLocalRing.residue_eq_zero_iff]
        apply (residueFieldEquivZMod v).injective
        rw [map_zero, map_sub, map_sub, hz2 rR hr_not_mem, hz2 (d : R) hd_not_mem, sub_self]
      have hadd_mem : rR + (d : R) ∈ IsLocalRing.maximalIdeal R := by
        rw [← IsLocalRing.residue_eq_zero_iff]
        apply (residueFieldEquivZMod v).injective
        rw [map_zero, map_add, map_add, hz2 rR hr_not_mem, hz2 (d : R) hd_not_mem]
        revert hpv2
        generalize (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = q
        rintro rfl
        decide
      have hv_sub : val (C.r - (d : K)) ≤ val (2 : K) := by
        have hlt1 : val (C.r - (d : K)) < 1 := by
          have : algebraMap R K (rR - (d : R)) = C.r - (d : K) := by
            rw [map_sub, hrR, map_natCast]
          rw [← this]
          exact (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem _ _).mpr hsub_mem
        by_cases h0 : val (C.r - (d : K)) = 0
        · rw [h0]; exact zero_le
        · obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp h0
          rw [← hg] at hlt1 ⊢
          rw [hv2, WithZero.coe_le_coe]
          rw [← WithZero.coe_one, WithZero.coe_lt_coe] at hlt1
          change Multiplicative.toAdd g ≤ -1
          have : Multiplicative.toAdd g < 0 := hlt1
          omega
      have hv_add : val (C.r + (d : K)) ≤ val (2 : K) := by
        have hlt1 : val (C.r + (d : K)) < 1 := by
          have : algebraMap R K (rR + (d : R)) = C.r + (d : K) := by
            rw [map_add, hrR, map_natCast]
          rw [← this]
          exact (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem _ _).mpr hadd_mem
        by_cases h0 : val (C.r + (d : K)) = 0
        · rw [h0]; exact zero_le
        · obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp h0
          rw [← hg] at hlt1 ⊢
          rw [hv2, WithZero.coe_le_coe]
          rw [← WithZero.coe_one, WithZero.coe_lt_coe] at hlt1
          change Multiplicative.toAdd g ≤ -1
          have : Multiplicative.toAdd g < 0 := hlt1
          omega
      have h2r2_id : 2 * C.r ^ 2 =
          (2 * C.s * C.t + (C.u : K) ^ 4 * W'.a₄) + -((C.r - (d : K)) * (C.r + (d : K))) := by
        linear_combination -hu4
      have hv_2r2 : val (2 * C.r ^ 2) ≤ val (2 : K) ^ 2 := by
        rw [h2r2_id]
        refine (val.map_add _ _).trans (max_le ?_ ?_)
        · exact hv_rhs.trans (by
            rw [pow_succ]; exact mul_le_of_le_one_right zero_le h2_lt_1.le)
        · rw [Valuation.map_neg, map_mul, pow_two]
          exact mul_le_mul' hv_sub hv_add
      rw [map_mul, map_pow, hv_r, one_pow, mul_one, pow_two] at hv_2r2
      have hpos : (0 : WithZero (Multiplicative ℤ)) < val (2 : K) := by
        rw [hv2]; exact WithZero.zero_lt_coe _
      exact not_lt_of_ge hv_2r2 (mul_lt_of_lt_one_right hpos h2_lt_1)
  have hW_Δ : W.Δ = 64 * (d : K) ^ 6 := by
    simp [W, Ed, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hW_c₄ : W.c₄ = 48 * (d : K) ^ 2 := by
    simp [W, Ed, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  have hvd_le : val (d : K) ≤ 1 := by
    simpa using IsDedekindDomain.HeightOneSpectrum.valuation_le_one
      (IsDiscreteValuationRing.maximalIdeal R) (d : R)
  have h2_lt_1 : val (2 : K) < 1 := by
    rw [hv2, ← WithZero.coe_one, WithZero.coe_lt_coe]; decide
  have hΔ_lt : val W'.Δ < 1 := by
    rw [hW'eq, variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hW_Δ,
      show (64 : K) = (2 : K) ^ 6 by norm_num, map_mul, map_pow, map_pow]
    have hu_inv : (val (C.u : K))⁻¹ ^ 12 ≤ 1 :=
      pow_le_one₀ zero_le (inv_le_one_of_one_le₀ hval_u)
    have h6 : val (2 : K) ^ 6 < 1 := pow_lt_one₀ zero_le h2_lt_1 (by decide)
    have hd6 : val (d : K) ^ 6 ≤ 1 := pow_le_one₀ zero_le hvd_le
    calc (val (C.u : K))⁻¹ ^ 12 * (val (2 : K) ^ 6 * val (d : K) ^ 6)
        ≤ 1 * (val (2 : K) ^ 6 * 1) := mul_le_mul' hu_inv (mul_le_mul' le_rfl hd6)
      _ = val (2 : K) ^ 6 := by rw [one_mul, mul_one]
      _ < 1 := h6
  have hc₄_lt : val W'.c₄ < 1 := by
    rw [hW'eq, variableChange_c₄, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hW_c₄,
      show (48 : K) = (2 : K) ^ 4 * (3 : K) by norm_num, map_mul, map_mul, map_pow, map_pow, hv3]
    have hu_inv : (val (C.u : K))⁻¹ ^ 4 ≤ 1 :=
      pow_le_one₀ zero_le (inv_le_one_of_one_le₀ hval_u)
    have h4 : val (2 : K) ^ 4 < 1 := pow_lt_one₀ zero_le h2_lt_1 (by decide)
    have hd2 : val (d : K) ^ 2 ≤ 1 := pow_le_one₀ zero_le hvd_le
    calc (val (C.u : K))⁻¹ ^ 4 * (val (2 : K) ^ 4 * 1 * val (d : K) ^ 2)
        ≤ 1 * (val (2 : K) ^ 4 * 1 * 1) :=
          mul_le_mul' hu_inv (mul_le_mul' le_rfl hd2)
      _ = val (2 : K) ^ 4 := by rw [one_mul, mul_one, mul_one]
      _ < 1 := h4
  have hadd : W'.HasAdditiveReduction R := ⟨hΔ_lt, hc₄_lt⟩
  have hng : ¬ W'.HasGoodReduction R := hadd.not_hasGoodReduction R
  have hnm : ¬ W'.HasMultiplicativeReduction R := hadd.not_hasMultiplicativeReduction R
  have hnsm : ¬ W'.HasSplitMultiplicativeReduction R :=
    fun h => hnm h.toHasMultiplicativeReduction
  classical
  change W.localPolynomial R = 1
  rw [WeierstrassCurve.localPolynomial]
  change (if W'.HasGoodReduction R then _ else if W'.HasSplitMultiplicativeReduction R then _
    else if W'.HasMultiplicativeReduction R then _ else 1) = 1
  rw [if_neg hng, if_neg hnsm, if_neg hnm]

/-- For any squarefree `d` and odd prime `p ∣ d`, `E_d` has additive reduction at `p`. -/
theorem localPolynomial_Ed_dvd {d p : ℕ} (hd : Squarefree d) (hp : p.Prime)
    (hp2 : p ≠ 2) (hdvd : p ∣ d) :
    let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes)
    let R := v.adicCompletionIntegers ℚ
    let K := v.adicCompletion ℚ
    ((Ed d).baseChange K).localPolynomial R = 1 := by
  intro v R K
  let W := (Ed d).baseChange K
  let W' := W.minimal R
  let C : VariableChange K := (W.exists_isMinimal R).choose
  have hW'eq : W' = C • W := rfl
  let val := IsDedekindDomain.HeightOneSpectrum.valuation K
    (IsDiscreteValuationRing.maximalIdeal R)
  have hvp : val (p : K) = Multiplicative.ofAdd (-1 : ℤ) := valuation_prime_eq p hp
  have hvd : val (d : K) = val (p : K) := by
    rw [valuation_of_squarefree_dvd hp hd hdvd, hvp]
  have hv64 : val (64 : K) = 1 := by
    have hnd : ¬ p ∣ 64 := by
      intro h
      have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 6 by simpa using h)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
    simpa using valuation_nat_eq_one_of_not_dvd hp hnd
  have hv48 : val (48 : K) ≤ 1 := by
    change val (algebraMap R K (48 : R)) ≤ 1
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one
      (IsDiscreteValuationRing.maximalIdeal R) (48 : R)
  have hW_Δ : W.Δ = 64 * (d : K) ^ 6 := by
    simp [W, Ed, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hW_c₄ : W.c₄ = 48 * (d : K) ^ 2 := by
    simp [W, Ed, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  have hΔ_le : val W'.Δ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_Δ_eq R W']
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  have hval_u : 1 ≤ val (C.u : K) := by
    rw [hW'eq, variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hW_Δ,
      map_mul, hv64, one_mul, map_pow, hvd] at hΔ_le
    have hu_ne : val (C.u : K) ≠ 0 := by simp [val, C.u.ne_zero]
    obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hu_ne
    rw [← hg] at hΔ_le ⊢
    rw [hvp] at hΔ_le
    rw [← WithZero.coe_one, WithZero.coe_le_coe]
    rw [← WithZero.coe_inv, ← WithZero.coe_pow, ← WithZero.coe_pow, ← WithZero.coe_mul,
      ← WithZero.coe_one, WithZero.coe_le_coe] at hΔ_le
    have hadd : Multiplicative.toAdd (g⁻¹ ^ 12 * (Multiplicative.ofAdd (-1 : ℤ)) ^ 6) ≤
        Multiplicative.toAdd (1 : Multiplicative ℤ) := hΔ_le
    simp only [toAdd_mul, toAdd_pow, toAdd_inv, toAdd_ofAdd, toAdd_one, nsmul_eq_mul] at hadd
    change (0 : ℤ) ≤ Multiplicative.toAdd g
    omega
  have hp_lt_1 : val (p : K) < 1 := by
    rw [hvp, ← WithZero.coe_one, WithZero.coe_lt_coe]; decide
  have hΔ_lt : val W'.Δ < 1 := by
    rw [hW'eq, variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hW_Δ,
      map_mul, hv64, one_mul, map_pow, hvd]
    have hu_inv : (val (C.u : K))⁻¹ ^ 12 ≤ 1 :=
      pow_le_one₀ zero_le (inv_le_one_of_one_le₀ hval_u)
    calc (val (C.u : K))⁻¹ ^ 12 * val (p : K) ^ 6
        ≤ 1 * val (p : K) ^ 6 := mul_le_mul' hu_inv le_rfl
      _ = val (p : K) ^ 6 := one_mul _
      _ < 1 := pow_lt_one₀ zero_le hp_lt_1 (by decide)
  have hc₄_lt : val W'.c₄ < 1 := by
    rw [hW'eq, variableChange_c₄, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hW_c₄,
      map_mul, map_pow, hvd]
    have hu_inv : (val (C.u : K))⁻¹ ^ 4 ≤ 1 :=
      pow_le_one₀ zero_le (inv_le_one_of_one_le₀ hval_u)
    calc (val (C.u : K))⁻¹ ^ 4 * (val (48 : K) * val (p : K) ^ 2)
        ≤ 1 * (1 * val (p : K) ^ 2) := mul_le_mul' hu_inv (mul_le_mul' hv48 le_rfl)
      _ = val (p : K) ^ 2 := by rw [one_mul, one_mul]
      _ < 1 := pow_lt_one₀ zero_le hp_lt_1 (by decide)
  have hadd : W'.HasAdditiveReduction R := ⟨hΔ_lt, hc₄_lt⟩
  have hng : ¬ W'.HasGoodReduction R := hadd.not_hasGoodReduction R
  have hnm : ¬ W'.HasMultiplicativeReduction R := hadd.not_hasMultiplicativeReduction R
  have hnsm : ¬ W'.HasSplitMultiplicativeReduction R :=
    fun h => hnm h.toHasMultiplicativeReduction
  classical
  change W.localPolynomial R = 1
  rw [WeierstrassCurve.localPolynomial]
  change (if W'.HasGoodReduction R then _ else if W'.HasSplitMultiplicativeReduction R then _
    else if W'.HasMultiplicativeReduction R then _ else 1) = 1
  rw [if_neg hng, if_neg hnsm, if_neg hnm]

/-! ### Section 4B: Good reduction & point counting over `ZMod p` -/

/-- A ring isomorphism `e : F₁ ≃+* F₂` between fields preserves `Nat.card W.toAffine.Point`. -/
theorem natCard_point_map_equiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) (W : WeierstrassCurve F₁) :
    Nat.card (W.map e.toRingHom).toAffine.Point = Nat.card W.toAffine.Point := by
  have heq : ∀ x y : F₁, (W.map e.toRingHom).toAffine.Nonsingular (e x) (e y) ↔
      W.toAffine.Nonsingular x y := by
    intro x y
    rw [(W.map e.toRingHom).toAffine.nonsingular_iff' (e x) (e y),
      (W.map e.toRingHom).toAffine.equation_iff (e x) (e y),
      W.toAffine.nonsingular_iff' x y, W.toAffine.equation_iff x y]
    change ((e y) ^ 2 + e W.a₁ * e x * e y + e W.a₃ * e y =
        (e x) ^ 3 + e W.a₂ * (e x) ^ 2 + e W.a₄ * e x + e W.a₆ ∧
        (e W.a₁ * e y - (3 * (e x) ^ 2 + 2 * e W.a₂ * e x + e W.a₄) ≠ 0 ∨
          2 * e y + e W.a₁ * e x + e W.a₃ ≠ 0)) ↔
      (y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ ∧
        (W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) ≠ 0 ∨ 2 * y + W.a₁ * x + W.a₃ ≠ 0))
    have hmap : ∀ a b : F₁, e a = e b ↔ a = b := fun a b => e.injective.eq_iff
    have hne : ∀ a : F₁, e a ≠ 0 ↔ a ≠ 0 := fun a => not_congr (by rw [← map_zero e]; exact hmap a 0)
    constructor
    · rintro ⟨h1, h2 | h3⟩
      · refine ⟨(hmap _ _).mp (by simpa [map_add, map_mul, map_pow] using h1), Or.inl ?_⟩
        exact (hne _).mp (by simpa [map_add, map_sub, map_mul, map_pow, map_ofNat] using h2)
      · refine ⟨(hmap _ _).mp (by simpa [map_add, map_mul, map_pow] using h1), Or.inr ?_⟩
        exact (hne _).mp (by simpa [map_add, map_sub, map_mul, map_pow, map_ofNat] using h3)
    · rintro ⟨h1, h2 | h3⟩
      · refine ⟨by simpa [map_add, map_mul, map_pow] using congrArg e h1, Or.inl ?_⟩
        exact (hne _).mpr h2 |> fun h => by simpa [map_add, map_sub, map_mul, map_pow, map_ofNat] using h
      · refine ⟨by simpa [map_add, map_mul, map_pow] using congrArg e h1, Or.inr ?_⟩
        exact (hne _).mpr h3 |> fun h => by simpa [map_add, map_sub, map_mul, map_pow, map_ofNat] using h
  refine (Nat.card_congr ?_).symm
  refine
    { toFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some (e x) (e y) ((heq x y).mpr h)
      invFun := fun Q => match Q with
        | .zero => .zero
        | .some x y h =>
          .some (e.symm x) (e.symm y) ((heq (e.symm x) (e.symm y)).mp (by simpa using h))
      left_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h => simp
      right_inv := fun Q => by
        cases Q with
        | zero => rfl
        | some x y h => simp }

/-- A variable change `C` over a field `F` preserves `Nat.card W.toAffine.Point`. -/
theorem natCard_point_variableChange {F : Type*} [Field F]
    (C : VariableChange F) (W : WeierstrassCurve F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  have heq : ∀ x y : F, (C • W).toAffine.Nonsingular x y ↔
      W.toAffine.Nonsingular ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + C.s * (C.u : F) ^ 2 * x + C.t) := by
    intro x y
    rw [(C • W).toAffine.nonsingular_iff_variableChange x y,
      W.toAffine.nonsingular_iff_variableChange]
    rw [← mul_smul]
    let D : VariableChange F := VariableChange.mk C.u 0 C.s 0
    let T : VariableChange F :=
      VariableChange.mk 1 ((C.u : F) ^ 2 * x + C.r) 0
        ((C.u : F) ^ 3 * y + C.s * (C.u : F) ^ 2 * x + C.t)
    have hmul : VariableChange.mk 1 x 0 y * C = D * T := by
      simp only [D, T, VariableChange.mul_def]
      congr 1
      · simp
      · simp; ring
      · simp
      · simp; ring
    rw [hmul, mul_smul]
    set W₀ := T • W
    rw [(D • W₀).toAffine.nonsingular_zero, W₀.toAffine.nonsingular_zero]
    have hu0 : (C.u : F)⁻¹ ≠ 0 := inv_ne_zero C.u.ne_zero
    have ha6 : (D • W₀).a₆ = (C.u : F)⁻¹ ^ 6 * W₀.a₆ := by
      simp [D, variableChange_a₆, Units.val_inv_eq_inv_val]
    have ha3 : (D • W₀).a₃ = (C.u : F)⁻¹ ^ 3 * W₀.a₃ := by
      simp [D, variableChange_a₃, Units.val_inv_eq_inv_val]
    have ha4 : (D • W₀).a₄ = (C.u : F)⁻¹ ^ 4 * (W₀.a₄ - C.s * W₀.a₃) := by
      simp [D, variableChange_a₄, Units.val_inv_eq_inv_val]
    change (D • W₀).a₆ = 0 ∧ ((D • W₀).a₃ ≠ 0 ∨ (D • W₀).a₄ ≠ 0) ↔
      W₀.a₆ = 0 ∧ (W₀.a₃ ≠ 0 ∨ W₀.a₄ ≠ 0)
    rw [ha6, ha3, ha4]
    have h6 : (C.u : F)⁻¹ ^ 6 * W₀.a₆ = 0 ↔ W₀.a₆ = 0 := by simp
    have h3 : (C.u : F)⁻¹ ^ 3 * W₀.a₃ ≠ 0 ↔ W₀.a₃ ≠ 0 := by simp
    have h4 : (C.u : F)⁻¹ ^ 4 * (W₀.a₄ - C.s * W₀.a₃) ≠ 0 ↔ W₀.a₄ - C.s * W₀.a₃ ≠ 0 := by simp
    rw [h6, h3, h4]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact ⟨h1, Or.inl h2⟩
      · refine ⟨h1, ?_⟩
        by_cases h30 : W₀.a₃ = 0
        · right; simpa [h30] using h2
        · left; exact h30
    · rintro ⟨h1, h2 | h2⟩
      · exact ⟨h1, Or.inl h2⟩
      · refine ⟨h1, ?_⟩
        by_cases h30 : W₀.a₃ = 0
        · right; simpa [h30] using h2
        · left; exact h30
  refine Nat.card_congr ?_
  refine
    { toFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some _ _ ((heq x y).mp h)
      invFun := fun Q => match Q with
        | .zero => .zero
        | .some x y h =>
          .some ((C.u : F)⁻¹ ^ 2 * (x - C.r))
            ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t))
            ((heq ((C.u : F)⁻¹ ^ 2 * (x - C.r))
              ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t))).mpr (by
                have hu : (C.u : F) ≠ 0 := C.u.ne_zero
                have hx : (C.u : F) ^ 2 * ((C.u : F)⁻¹ ^ 2 * (x - C.r)) + C.r = x := by
                  field_simp [hu]; ring
                have hy : (C.u : F) ^ 3 * ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) +
                    C.s * (C.u : F) ^ 2 * ((C.u : F)⁻¹ ^ 2 * (x - C.r)) + C.t = y := by
                  field_simp [hu]; ring
                rw [hx, hy]; exact h))
      left_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          have hu : (C.u : F) ≠ 0 := C.u.ne_zero
          simp only [WeierstrassCurve.Affine.Point.some.injEq]
          constructor
          · field_simp [hu]; ring
          · field_simp [hu]; ring
      right_inv := fun Q => by
        cases Q with
        | zero => rfl
        | some x y h =>
          have hu : (C.u : F) ≠ 0 := C.u.ne_zero
          simp only [WeierstrassCurve.Affine.Point.some.injEq]
          constructor
          · field_simp [hu]; ring
          · field_simp [hu]; ring }

/-- Trichotomy helper for `legendreSym p a`. -/
private theorem legendreSym_trichotomy {p : ℕ} [Fact p.Prime] (a : ℤ) :
    legendreSym p a = 0 ∨ legendreSym p a = 1 ∨ legendreSym p a = -1 := by
  by_cases h0 : (a : ZMod p) = 0
  · left; exact (legendreSym.eq_zero_iff p a).mpr h0
  · by_cases hsq : IsSquare (a : ZMod p)
    · right; left; exact (legendreSym.eq_one_iff p h0).mpr hsq
    · right; right; exact (legendreSym.eq_neg_one_iff p).mpr hsq

/-- Counting square roots of `a : ZMod p` (`p` odd prime) via the Legendre symbol. -/
theorem card_sq_eq_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a : ZMod p) :
    haveI : Fact p.Prime := ⟨hp⟩
    (Fintype.card {y : ZMod p // y ^ 2 = a} : ℤ) = 1 + legendreSym p a.val := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases ha : a = 0
  · subst ha
    have hcard : Fintype.card {y : ZMod p // y ^ 2 = (0 : ZMod p)} = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨0, by simp⟩, fun ⟨y, hy⟩ => Subtype.ext (sq_eq_zero_iff.mp hy)⟩
    simp
  · have hcast : ((a.val : ℤ) : ZMod p) = a := by simp
    by_cases hsq : IsSquare a
    · obtain ⟨r, hr⟩ := hsq
      have hr2 : r ^ 2 = a := by simpa [sq] using hr.symm
      have hr0 : r ≠ 0 := fun h0 => ha (by rw [← hr2, h0]; simp)
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h0
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
      have hrneg : r ≠ -r := by
        intro h
        have : (2 : ZMod p) * r = 0 := by linear_combination h
        exact (mul_eq_zero.mp this).elim h2ne hr0
      have hcard : Fintype.card {y : ZMod p // y ^ 2 = a} = 2 := by
        have hfin : ({y : ZMod p // y ^ 2 = a}) ≃ ({r, -r} : Finset (ZMod p)) :=
          { toFun := fun ⟨y, hy⟩ => ⟨y, by
              have hsub : (y - r) * (y + r) = 0 := by linear_combination hy - hr2
              rcases mul_eq_zero.mp hsub with h1 | h2
              · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp h1))
              · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (eq_neg_of_add_eq_zero_left h2)))⟩
            invFun := fun ⟨y, hy⟩ => ⟨y, by
              rcases Finset.mem_insert.mp hy with rfl | h2
              · exact hr2
              · rw [Finset.mem_singleton.mp h2]; simpa using hr2⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        rw [Fintype.card_congr hfin, Fintype.card_coe, Finset.card_pair hrneg]
      have hleg : legendreSym p (a.val : ℤ) = 1 := by
        rw [legendreSym.eq_one_iff p (by rwa [hcast]), hcast]
        exact ⟨r, hr⟩
      rw [hcard, hleg]; norm_num
    · have hcard : Fintype.card {y : ZMod p // y ^ 2 = a} = 0 := by
        rw [Fintype.card_eq_zero_iff]
        exact ⟨fun ⟨y, hy⟩ => hsq ⟨y, by simpa [sq] using hy.symm⟩⟩
      have hleg : legendreSym p (a.val : ℤ) = -1 := by
        rw [legendreSym.eq_neg_one_iff p, hcast]
        exact hsq
      rw [hcard, hleg]; norm_num

/-- Point-counting formula for `y^2 = x^3 - d^2 x` over `ZMod p` (`p` odd prime, `p ∤ d`). -/
theorem card_points_Ed_mod_p {p d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hnd : ¬ p ∣ d) :
    haveI : Fact p.Prime := ⟨hp⟩
    let E : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, -((d : ZMod p) ^ 2), 0⟩
    (p : ℤ) + 1 - (Nat.card E.toAffine.Point : ℤ) =
      - ∑ x : ZMod p, legendreSym p (x ^ 3 - (d : ZMod p) ^ 2 * x).val := by
  have : Fact p.Prime := ⟨hp⟩
  intro E
  have hd0 : (d : ZMod p) ≠ 0 := by
    intro h0; exact hnd ((ZMod.natCast_eq_zero_iff d p).mp h0)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  have hns : ∀ x y : ZMod p, y ^ 2 = x ^ 3 - (d : ZMod p) ^ 2 * x →
      E.toAffine.Nonsingular x y := by
    intro x y hxy
    rw [E.toAffine.nonsingular_iff' x y, E.toAffine.equation_iff x y]
    refine ⟨by change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + -((d : ZMod p) ^ 2) * x + 0
               linear_combination hxy, ?_⟩
    by_cases hy : y = 0
    · left
      change 0 * y - (3 * x ^ 2 + 2 * 0 * x + -((d : ZMod p) ^ 2)) ≠ 0
      intro h3
      rw [hy, zero_pow (by decide)] at hxy
      have hfac : x * (x ^ 2 - (d : ZMod p) ^ 2) = 0 := by linear_combination -hxy
      rcases mul_eq_zero.mp hfac with rfl | hx2
      · have : (d : ZMod p) ^ 2 = 0 := by linear_combination h3
        exact pow_ne_zero 2 hd0 this
      · have h2d2 : (2 : ZMod p) * (d : ZMod p) ^ 2 = 0 := by
          linear_combination -(h3 + 3 * hx2)
        exact (mul_eq_zero.mp h2d2).elim h2ne (pow_ne_zero 2 hd0)
    · right
      change 2 * y + 0 * x + 0 ≠ 0
      simpa using mul_ne_zero h2ne hy
  have hsol : ∀ x y : ZMod p, E.toAffine.Nonsingular x y →
      y ^ 2 = x ^ 3 - (d : ZMod p) ^ 2 * x := by
    intro x y h
    have heq := ((E.toAffine.nonsingular_iff x y).mp h).1
    rw [E.toAffine.equation_iff x y] at heq
    change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + -((d : ZMod p) ^ 2) * x + 0 at heq
    linear_combination heq
  let S := Σ x : ZMod p, {y : ZMod p // y ^ 2 = x ^ 3 - (d : ZMod p) ^ 2 * x}
  have hequiv : E.toAffine.Point ≃ Option S :=
    { toFun := fun P => match P with
        | .zero => none
        | .some x y h => some ⟨x, ⟨y, hsol x y h⟩⟩
      invFun := fun o => match o with
        | none => .zero
        | some ⟨x, ⟨y, h⟩⟩ => .some x y (hns x y h)
      left_inv := fun P => by cases P <;> rfl
      right_inv := fun o => by rcases o with _ | ⟨x, ⟨y, h⟩⟩ <;> rfl }
  have hcard : Nat.card E.toAffine.Point = 1 + Fintype.card S := by
    rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_option, add_comm]
  rw [hcard, Nat.cast_add, Nat.cast_one, Fintype.card_sigma, Nat.cast_sum]
  have hsum : ∑ x : ZMod p, (Fintype.card {y : ZMod p // y ^ 2 = x ^ 3 - (d : ZMod p) ^ 2 * x} : ℤ) =
      (p : ℤ) + ∑ x : ZMod p, legendreSym p (x ^ 3 - (d : ZMod p) ^ 2 * x).val := by
    calc ∑ x : ZMod p, (Fintype.card {y : ZMod p // y ^ 2 = x ^ 3 - (d : ZMod p) ^ 2 * x} : ℤ)
        = ∑ x : ZMod p, (1 + legendreSym p (x ^ 3 - (d : ZMod p) ^ 2 * x).val) :=
          Finset.sum_congr rfl fun x _ => card_sq_eq_zmod hp hp2 _
      _ = (∑ _x : ZMod p, (1 : ℤ)) +
            ∑ x : ZMod p, legendreSym p (x ^ 3 - (d : ZMod p) ^ 2 * x).val :=
          Finset.sum_add_distrib
      _ = (p : ℤ) + ∑ x : ZMod p, legendreSym p (x ^ 3 - (d : ZMod p) ^ 2 * x).val := by
          simp [ZMod.card]
  rw [hsum]
  ring

/-- Helper: `legendreSym p (a * b).val = legendreSym p a.val * legendreSym p b.val`. -/
private theorem legendreSym_zmod_mul {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    legendreSym p ((a * b).val : ℤ) =
      legendreSym p (a.val : ℤ) * legendreSym p (b.val : ℤ) := by
  rw [legendreSym.mod p ((a * b).val : ℤ)]
  have hmod : (((a * b).val : ℤ) % p) = ((a.val : ℤ) * (b.val : ℤ)) % p := by
    have : (((a * b).val : ℤ) : ZMod p) = (((a.val : ℤ) * (b.val : ℤ) : ℤ) : ZMod p) := by simp
    have hdvd : (p : ℤ) ∣ ((a * b).val : ℤ) - (a.val : ℤ) * (b.val : ℤ) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp this.symm
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
  rw [hmod, ← legendreSym.mod p ((a.val : ℤ) * (b.val : ℤ)), legendreSym.mul]

/-- The trace `a_p(E_d)` satisfies `a_p(E_d) = legendreSym p d * a_p(E_1)` for odd `p ∤ d`. -/
theorem ap_Ed_eq_legendre_mul {p d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hnd : ¬ p ∣ d) :
    haveI : Fact p.Prime := ⟨hp⟩
    let E_d : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, -((d : ZMod p) ^ 2), 0⟩
    let E_1 : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, -1, 0⟩
    ((p : ℤ) + 1 - (Nat.card E_d.toAffine.Point : ℤ)) =
      legendreSym p d * ((p : ℤ) + 1 - (Nat.card E_1.toAffine.Point : ℤ)) := by
  have : Fact p.Prime := ⟨hp⟩
  intro E_d E_1
  have h1 : ¬ p ∣ 1 := fun h => hp.not_dvd_one h
  rw [card_points_Ed_mod_p hp hp2 hnd]
  have hE1 : ((p : ℤ) + 1 - (Nat.card E_1.toAffine.Point : ℤ)) =
      - ∑ u : ZMod p, legendreSym p (u ^ 3 - u).val := by
    simpa [E_1] using card_points_Ed_mod_p hp hp2 h1
  rw [hE1, mul_neg, Finset.mul_sum]
  congr 1
  have hd0 : (d : ZMod p) ≠ 0 := fun h => hnd ((ZMod.natCast_eq_zero_iff d p).mp h)
  let e : ZMod p ≃ ZMod p := Equiv.mulLeft₀ (d : ZMod p) hd0
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun u _ => ?_
  have halg : ((d : ZMod p) * u) ^ 3 - (d : ZMod p) ^ 2 * ((d : ZMod p) * u) =
      (d : ZMod p) ^ 3 * (u ^ 3 - u) := by ring
  change legendreSym p (((d : ZMod p) * u) ^ 3 - (d : ZMod p) ^ 2 * ((d : ZMod p) * u)).val = _
  rw [halg, legendreSym_zmod_mul]
  have hd3 : legendreSym p (((d : ZMod p) ^ 3).val : ℤ) = legendreSym p d := by
    have hpow : legendreSym p (((d : ZMod p) ^ 3).val : ℤ) =
        (legendreSym p ((d : ZMod p).val : ℤ)) ^ 3 := by
      rw [pow_three, legendreSym_zmod_mul, legendreSym_zmod_mul, pow_three]
    have hd_cast : legendreSym p ((d : ZMod p).val : ℤ) = legendreSym p (d : ℤ) := by
      rw [legendreSym.mod p ((d : ZMod p).val : ℤ), legendreSym.mod p (d : ℤ)]
      congr 1
      have : (((d : ZMod p).val : ℤ) : ZMod p) = ((d : ℤ) : ZMod p) := by simp
      have hdvd : (p : ℤ) ∣ ((d : ZMod p).val : ℤ) - (d : ℤ) :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp this.symm
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
    rw [hpow, hd_cast]
    rcases legendreSym_trichotomy (p := p) (d : ℤ) with h | h | h <;> rw [h] <;> ring
  rw [hd3]

/-- For `p ≡ 3 (mod 4)`, `a_p(E_1) = 0`. -/
theorem ap_E1_eq_zero_of_mod_four_eq_three {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) :
    haveI : Fact p.Prime := ⟨hp⟩
    let E_1 : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, -1, 0⟩
    ((p : ℤ) + 1 - (Nat.card E_1.toAffine.Point : ℤ)) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  intro E_1
  have hp2 : p ≠ 2 := by omega
  have h1 : ¬ p ∣ 1 := fun h => hp.not_dvd_one h
  have hE1 : ((p : ℤ) + 1 - (Nat.card E_1.toAffine.Point : ℤ)) =
      - ∑ u : ZMod p, legendreSym p (u ^ 3 - u).val := by
    simpa [E_1] using card_points_Ed_mod_p hp hp2 h1
  rw [hE1, neg_eq_zero]
  have hneg : ∑ u : ZMod p, legendreSym p (u ^ 3 - u).val =
      - ∑ u : ZMod p, legendreSym p (u ^ 3 - u).val := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.neg (ZMod p))]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have halg : (-u) ^ 3 - (-u) = (-1 : ZMod p) * (u ^ 3 - u) := by ring
    change legendreSym p (((-u) ^ 3 - (-u)).val : ℤ) = _
    rw [halg, legendreSym_zmod_mul]
    have hneg1 : legendreSym p ((-1 : ZMod p).val : ℤ) = -1 := by
      have hcast : legendreSym p ((-1 : ZMod p).val : ℤ) = legendreSym p (-1 : ℤ) := by
        rw [legendreSym.mod p ((-1 : ZMod p).val : ℤ), legendreSym.mod p (-1 : ℤ)]
        congr 1
        have : (((-1 : ZMod p).val : ℤ) : ZMod p) = ((-1 : ℤ) : ZMod p) := by simp
        have hdvd : (p : ℤ) ∣ ((-1 : ZMod p).val : ℤ) - (-1 : ℤ) :=
          (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp this.symm
        exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
      rw [hcast, legendreSym.at_neg_one hp2, ZMod.χ₄_nat_three_mod_four hp4]
    rw [hneg1, neg_one_mul]
  omega

/-- At an odd prime `p ∤ d`, `E_d` has good reduction and its local polynomial is
`1 - a_p X + p X^2` where `a_p = p + 1 - Nat.card (E_d mod p).Point`. -/
theorem localPolynomial_Ed_good {d p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hnd : ¬ p ∣ d) :
    let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes)
    let R := v.adicCompletionIntegers ℚ
    let K := v.adicCompletion ℚ
    let E_mod : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, -((d : ZMod p) ^ 2), 0⟩
    let a_p : ℤ := (p : ℤ) + 1 - (Nat.card E_mod.toAffine.Point : ℤ)
    ((Ed d).baseChange K).localPolynomial R =
      1 - Polynomial.C a_p * Polynomial.X + Polynomial.C (p : ℤ) * Polynomial.X ^ 2 := by
  intro v R K E_mod a_p
  let W := (Ed d).baseChange K
  let W' := W.minimal R
  let C : VariableChange K := (W.exists_isMinimal R).choose
  have hW'eq : W' = C • W := rfl
  let val := IsDedekindDomain.HeightOneSpectrum.valuation K
    (IsDiscreteValuationRing.maximalIdeal R)
  have hv2 : val (2 : K) = 1 := valuation_nat_eq_one_of_not_dvd hp (by
    intro h; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have hvd : val (d : K) = 1 := valuation_nat_eq_one_of_not_dvd hp hnd
  have hv64 : val (64 : K) = 1 := by
    rw [show (64 : K) = (2 : K) ^ 6 by norm_num, map_pow, hv2, one_pow]
  let W_int : WeierstrassCurve R := ⟨0, 0, 0, -((d : R) ^ 2), 0⟩
  have hW_int : W = W_int.baseChange K := by
    ext <;> simp [W, Ed, W_int, WeierstrassCurve.baseChange]
  have hW_isInt : W.IsIntegral R := ⟨⟨W_int, hW_int⟩⟩
  have hW_Δ : val W.Δ = 1 := by
    have hΔ : W.Δ = 64 * (d : K) ^ 6 := by
      simp [W, Ed, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [hΔ, map_mul, hv64, one_mul, map_pow, hvd, one_pow]
  have hW'_Δ : val W'.Δ = 1 := by
    have hle : val W'.Δ ≤ 1 := by
      rw [← WeierstrassCurve.integralModel_Δ_eq R W']
      exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
    have hge : 1 ≤ val W'.Δ := by
      have hmax := (inferInstance : W'.IsMinimal R).val_Δ_maximal
      have h1_int : ((C⁻¹ : VariableChange K) • W').IsIntegral R := by
        simpa [hW'eq] using hW_isInt
      have h1 : W'.IsIntegral R := inferInstance
      have haux_W' : (WeierstrassCurve.valuation_Δ_aux R W').1 = val W'.Δ := by
        simp [WeierstrassCurve.valuation_Δ_aux, h1, val]
      have haux_W : (WeierstrassCurve.valuation_Δ_aux R (C⁻¹ • W')).1 = 1 := by
        have hCW : C⁻¹ • W' = W := by simp [hW'eq]
        rw [WeierstrassCurve.valuation_Δ_aux, dif_pos h1_int]
        change val (C⁻¹ • W').Δ = 1
        rw [hCW, hW_Δ]
      have hcmp := hmax.2 h1_int
      have hle_aux : WeierstrassCurve.valuation_Δ_aux R W' ≤
          WeierstrassCurve.valuation_Δ_aux R (C⁻¹ • W') := by
        change (WeierstrassCurve.valuation_Δ_aux R W').1 ≤
          (WeierstrassCurve.valuation_Δ_aux R (C⁻¹ • W')).1
        rw [haux_W', haux_W]
        exact hle
      have hge_aux : WeierstrassCurve.valuation_Δ_aux R (C⁻¹ • W') ≤
          WeierstrassCurve.valuation_Δ_aux R W' := by
        simpa [one_smul] using hcmp (by simpa [one_smul] using hle_aux)
      change (WeierstrassCurve.valuation_Δ_aux R (C⁻¹ • W')).1 ≤
        (WeierstrassCurve.valuation_Δ_aux R W').1 at hge_aux
      rwa [haux_W', haux_W] at hge_aux
    exact le_antisymm hle hge
  have hgood : W'.HasGoodReduction R := ⟨hW'_Δ⟩
  have hval_u : val (C.u : K) = 1 := by
    have h1 : (val (C.u : K))⁻¹ ^ 12 = 1 := by
      have := hW'_Δ
      rwa [hW'eq, variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀,
        hW_Δ, mul_one] at this
    have hu0 : val (C.u : K) ≠ 0 := by simp [val, C.u.ne_zero]
    obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hu0
    rw [← hg] at h1 ⊢
    rw [← WithZero.coe_inv, ← WithZero.coe_pow, ← WithZero.coe_one, WithZero.coe_inj] at h1
    rw [← WithZero.coe_one, WithZero.coe_inj]
    have : (12 : ℤ) * (-Multiplicative.toAdd g) = 0 := by
      simpa [toAdd_pow, toAdd_inv] using congrArg Multiplicative.toAdd h1
    have hg_eq : Multiplicative.toAdd g = 0 := by omega
    exact Multiplicative.toAdd.injective (by simpa using hg_eq)
  have ha₁ : val W'.a₁ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_a₁_eq R W']
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  have ha₃ : val W'.a₃ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_a₃_eq R W']
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  have ha₆ : val W'.a₆ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_a₆_eq R W']
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  have hW_a₁ : W.a₁ = 0 := by simp [W, Ed]
  have hW_a₂ : W.a₂ = 0 := by simp [W, Ed]
  have hW_a₃ : W.a₃ = 0 := by simp [W, Ed]
  have hW_a₄ : W.a₄ = -((d : K) ^ 2) := by simp [W, Ed]
  have hW_a₆ : W.a₆ = 0 := by simp [W, Ed]
  have hucancel : ∀ (n : ℕ) (x : K), (C.u : K) ^ n * ((↑(C.u⁻¹) : K) ^ n * x) = x := by
    intro n x
    rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have hv_s : val C.s ≤ 1 := by
    have hu1 : 2 * C.s = (C.u : K) * W'.a₁ := by
      rw [hW'eq, variableChange_a₁, hW_a₁]; simp
    have := congrArg val hu1
    rw [map_mul, hv2, one_mul, map_mul, hval_u, one_mul] at this
    exact this.le.trans ha₁
  have hv_t : val C.t ≤ 1 := by
    have hu3 : 2 * C.t = (C.u : K) ^ 3 * W'.a₃ := by
      rw [hW'eq, variableChange_a₃, hW_a₁, hW_a₃, hucancel 3]; ring
    have := congrArg val hu3
    rw [map_mul, hv2, one_mul, map_mul, map_pow, hval_u, one_pow, one_mul] at this
    exact this.le.trans ha₃
  have hv_r : val C.r ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hu6 : C.r ^ 3 + -((d : K) ^ 2 * C.r) = C.t ^ 2 + (C.u : K) ^ 6 * W'.a₆ := by
      have h6 : (C.u : K) ^ 6 * W'.a₆ = -(d : K) ^ 2 * C.r + C.r ^ 3 - C.t ^ 2 := by
        rw [hW'eq, variableChange_a₆, hW_a₁, hW_a₂, hW_a₃, hW_a₄, hW_a₆, hucancel 6]; ring
      linear_combination -h6
    have hr_pos : (0 : WithZero (Multiplicative ℤ)) < val C.r := lt_trans zero_lt_one hgt
    have hr2_pos : (0 : WithZero (Multiplicative ℤ)) < val C.r ^ 2 := by
      rw [pow_two]; exact mul_pos hr_pos hr_pos
    have hlt : val (-((d : K) ^ 2 * C.r)) < val (C.r ^ 3) := by
      rw [Valuation.map_neg, map_mul, map_pow, hvd, one_pow, one_mul, map_pow]
      have h1 : val C.r < val C.r ^ 2 := by
        rw [pow_two]; exact lt_mul_of_one_lt_right hr_pos hgt
      have h2 : val C.r ^ 2 < val C.r ^ 3 := by
        rw [pow_succ (val C.r) 2]; exact lt_mul_of_one_lt_right hr2_pos hgt
      exact lt_trans h1 h2
    have hlhs : val (C.r ^ 3 + -((d : K) ^ 2 * C.r)) = val C.r ^ 3 := by
      rw [val_add_eq_left hlt, map_pow]
    have hrhs : val (C.t ^ 2 + (C.u : K) ^ 6 * W'.a₆) ≤ 1 := by
      refine (val.map_add _ _).trans (max_le ?_ ?_)
      · rw [map_pow]; exact pow_le_one₀ zero_le hv_t
      · rw [map_mul, map_pow, hval_u, one_pow, one_mul]; exact ha₆
    have hgt3 : 1 < val C.r ^ 3 := one_lt_pow₀ hgt (by decide)
    rw [hu6] at hlhs
    exact not_lt_of_ge (hlhs ▸ hrhs) hgt3
  obtain ⟨uR, huR⟩ := mem_ring_of_valuation_le_one (R := R) hval_u.le
  obtain ⟨uInvR, huInvR⟩ := mem_ring_of_valuation_le_one (R := R)
    (show val ((C.u : K)⁻¹) ≤ 1 by rw [map_inv₀, hval_u, inv_one])
  obtain ⟨rR, hrR⟩ := mem_ring_of_valuation_le_one (R := R) hv_r
  obtain ⟨sR, hsR⟩ := mem_ring_of_valuation_le_one (R := R) hv_s
  obtain ⟨tR, htR⟩ := mem_ring_of_valuation_le_one (R := R) hv_t
  have hu_mul : uR * uInvR = 1 := (FaithfulSMul.algebraMap_injective R K) (by
    rw [map_mul, map_one, huR, huInvR, mul_inv_cancel₀ C.u.ne_zero])
  have hu_mul' : uInvR * uR = 1 := by rw [mul_comm, hu_mul]
  let C_R : VariableChange R := ⟨⟨uR, uInvR, hu_mul, hu_mul'⟩, rR, sR, tR⟩
  have hC_map : C_R.map (algebraMap R K) = C := by
    have hmk : C = VariableChange.mk C.u C.r C.s C.t := rfl
    rw [hmk]
    simp only [VariableChange.map, C_R]
    congr 1
    exact Units.ext huR
  have hint_eq : W'.integralModel R = C_R • W_int := by
    have hinj := FaithfulSMul.algebraMap_injective R K
    have hmap_eq : (W'.integralModel R).baseChange K = (C_R • W_int).baseChange K := by
      rw [WeierstrassCurve.baseChange_integralModel_eq R W', hW'eq, hW_int, ← hC_map]
      simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_variableChange]
    have ha1 : algebraMap R K (W'.integralModel R).a₁ = algebraMap R K (C_R • W_int).a₁ :=
      congrArg WeierstrassCurve.a₁ hmap_eq
    have ha2 : algebraMap R K (W'.integralModel R).a₂ = algebraMap R K (C_R • W_int).a₂ :=
      congrArg WeierstrassCurve.a₂ hmap_eq
    have ha3 : algebraMap R K (W'.integralModel R).a₃ = algebraMap R K (C_R • W_int).a₃ :=
      congrArg WeierstrassCurve.a₃ hmap_eq
    have ha4 : algebraMap R K (W'.integralModel R).a₄ = algebraMap R K (C_R • W_int).a₄ :=
      congrArg WeierstrassCurve.a₄ hmap_eq
    have ha6 : algebraMap R K (W'.integralModel R).a₆ = algebraMap R K (C_R • W_int).a₆ :=
      congrArg WeierstrassCurve.a₆ hmap_eq
    cases hW1 : W'.integralModel R
    cases hW2 : C_R • W_int
    rw [hW1, hW2] at ha1 ha2 ha3 ha4 ha6
    congr 1
    · exact hinj ha1
    · exact hinj ha2
    · exact hinj ha3
    · exact hinj ha4
    · exact hinj ha6
  have hcard_eq : Nat.card (W'.reduction R).toAffine.Point = Nat.card E_mod.toAffine.Point := by
    have : Fact p.Prime := ⟨hp⟩
    let e := residueFieldEquivZMod v
    have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := primesEquiv_symm_val p hp
    let e' : ResidueField R ≃+* ZMod p := e.trans (ZMod.ringEquivCongr hpv)
    rw [← natCard_point_map_equiv e' (W'.reduction R)]
    have hred : (W'.reduction R).map e'.toRingHom =
        (C_R.map (e'.toRingHom.comp (IsLocalRing.residue R))) • E_mod := by
      rw [WeierstrassCurve.reduction, hint_eq, WeierstrassCurve.map_map,
        ← WeierstrassCurve.map_variableChange]
      congr 1
      ext <;> simp [W_int, E_mod]
    rw [hred, natCard_point_variableChange]
  have hq : (Nat.card (ResidueField R) : ℤ) = (p : ℤ) := by
    rw [residueCard v, primesEquiv_symm_val p hp]
  classical
  change W.localPolynomial R = _
  rw [WeierstrassCurve.localPolynomial]
  change (if W'.HasGoodReduction R then
      1 - Polynomial.C ((Nat.card (ResidueField R) : ℤ) + 1 -
        (Nat.card (W'.reduction R).toAffine.Point : ℤ)) * Polynomial.X +
        Polynomial.C (Nat.card (ResidueField R) : ℤ) * Polynomial.X ^ 2
    else _) = _
  rw [if_pos hgood, hq, hcard_eq]

/-! ### Section 5: Global L-function relation, Gauss sums, and final assembly -/

theorem LFunction_Ed_prime_pow_two {d k : ℕ} (hd : Squarefree d) (hk : 1 ≤ k) :
    (Ed d).LFunction (2 ^ k) = 0 := by
  rw [LFunction_prime_pow (Ed d) Nat.prime_two k]
  simp only [WeierstrassCurve.localPowerSeries, localPolynomial_Ed_two hd, Polynomial.coe_one]
  rw [invOfUnit_one_coeff k]
  simp [show k ≠ 0 by omega]

theorem LFunction_Ed_prime_pow_dvd {d p k : ℕ} (hd : Squarefree d) (hp : p.Prime)
    (hp2 : p ≠ 2) (hdvd : p ∣ d) (hk : 1 ≤ k) :
    (Ed d).LFunction (p ^ k) = 0 := by
  rw [LFunction_prime_pow (Ed d) hp k]
  simp only [WeierstrassCurve.localPowerSeries, localPolynomial_Ed_dvd hd hp hp2 hdvd,
    Polynomial.coe_one]
  rw [invOfUnit_one_coeff k]
  simp [show k ≠ 0 by omega]

theorem LFunction_Ed_prime_pow_twist {d p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hnd : ¬ p ∣ d) :
    haveI : Fact p.Prime := ⟨hp⟩
    (Ed d).LFunction (p ^ k) = (legendreSym p d) ^ k * (Ed 1).LFunction (p ^ k) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [LFunction_prime_pow (Ed d) hp k, LFunction_prime_pow (Ed 1) hp k]
  simp only [WeierstrassCurve.localPowerSeries]
  rw [localPolynomial_Ed_good hp hp2 hnd, localPolynomial_Ed_good hp hp2 (fun h => hp.not_dvd_one h)]
  have h1 : (⟨0, 0, 0, -((1 : ℕ) : ZMod p) ^ 2, 0⟩ : WeierstrassCurve (ZMod p)) =
      ⟨0, 0, 0, -1, 0⟩ := by simp
  rw [h1]
  have hap := ap_Ed_eq_legendre_mul hp hp2 hnd
  rw [hap]
  have hsq : (legendreSym p d) ^ 2 = 1 := by
    have hne : legendreSym p d ≠ 0 := by
      intro h0
      have hz : ((d : ℤ) : ZMod p) = 0 := (legendreSym.eq_zero_iff p d).mp h0
      exact hnd ((ZMod.natCast_eq_zero_iff d p).mp (by simpa using hz))
    rcases legendreSym_trichotomy (p := p) (d : ℤ) with h | h | h
    · exact (hne h).elim
    · rw [h]; norm_num
    · rw [h]; norm_num
  exact invOfUnit_quad_scale _ (p : ℤ) (legendreSym p d) hsq k

theorem LFunction_E1_prime_pow_zero_of_mod4_three {p k : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (hk : Odd k) :
    (Ed 1).LFunction (p ^ k) = 0 := by
  have hp2 : p ≠ 2 := by omega
  rw [LFunction_prime_pow (Ed 1) hp k]
  simp only [WeierstrassCurve.localPowerSeries]
  rw [localPolynomial_Ed_good hp hp2 (fun h => hp.not_dvd_one h)]
  have h1 : (⟨0, 0, 0, -((1 : ℕ) : ZMod p) ^ 2, 0⟩ : WeierstrassCurve (ZMod p)) =
      ⟨0, 0, 0, -1, 0⟩ := by simp
  rw [h1, ap_E1_eq_zero_of_mod_four_eq_three hp hp4]
  exact invOfUnit_quad_zero_odd (p : ℤ) hk

/-- Global vanishing: if `2 ∣ N`, then `(Ed d).LFunction N = 0` (for squarefree `d`). -/
theorem LFunction_Ed_eq_zero_of_even {d N : ℕ} (hd : Squarefree d) (h2 : 2 ∣ N) :
    (Ed d).LFunction N = 0 := by
  by_cases hN0 : N = 0
  · subst hN0; simp
  · have hpos : 0 < N.factorization 2 :=
      Nat.Prime.factorization_pos_of_dvd Nat.prime_two hN0 h2
    have hsplit := Nat.ordProj_mul_ordCompl_eq_self N 2
    have hcop : Nat.Coprime (2 ^ N.factorization 2) (N / 2 ^ N.factorization 2) :=
      (Nat.coprime_ordCompl Nat.prime_two hN0).pow_left _
    rw [← hsplit, (isMultiplicative_LFunction (Ed d)).map_mul_of_coprime hcop,
      LFunction_Ed_prime_pow_two hd hpos, zero_mul]

/-- Global vanishing: if `p` is an odd prime with `p ∣ d` and `p ∣ N`, then `(Ed d).LFunction N = 0`. -/
theorem LFunction_Ed_eq_zero_of_prime_dvd {d p N : ℕ} (hd : Squarefree d) (hp : p.Prime)
    (hp2 : p ≠ 2) (hdvd : p ∣ d) (hN : p ∣ N) :
    (Ed d).LFunction N = 0 := by
  by_cases hN0 : N = 0
  · subst hN0; simp
  · have hpos : 0 < N.factorization p := Nat.Prime.factorization_pos_of_dvd hp hN0 hN
    have hsplit := Nat.ordProj_mul_ordCompl_eq_self N p
    have hcop : Nat.Coprime (p ^ N.factorization p) (N / p ^ N.factorization p) :=
      (Nat.coprime_ordCompl hp hN0).pow_left _
    rw [← hsplit, (isMultiplicative_LFunction (Ed d)).map_mul_of_coprime hcop,
      LFunction_Ed_prime_pow_dvd hd hp hp2 hdvd hpos, zero_mul]

/-- Every odd `N ≡ 3 (mod 4)` has a prime factor `p ≡ 3 (mod 4)` with odd multiplicity. -/
private theorem exists_prime_mod4_three_odd_val {N : ℕ} (hN : N % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ Odd (N.factorization p) := by
  by_contra hall
  push Not at hall
  have hN0 : N ≠ 0 := by omega
  have hmod : ∀ p ∈ N.primeFactors, (p ^ N.factorization p) % 4 = 1 := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      intro h2; subst h2; omega
    have hodd : p % 4 = 1 ∨ p % 4 = 3 := by
      have := hpp.eq_two_or_odd
      rcases this with h2 | hodd
      · exact (hp2 h2).elim
      · omega
    rcases hodd with hp1 | hp3
    · rw [Nat.pow_mod, hp1, one_pow]; norm_num
    · have heven : Even (N.factorization p) := Nat.not_odd_iff_even.mp (hall p hpp hp3)
      obtain ⟨r, hr⟩ := heven
      rw [hr, ← two_mul, pow_mul, Nat.pow_mod]
      have hsq : (p ^ 2) % 4 = 1 := by rw [Nat.pow_mod, hp3]
      rw [hsq, one_pow]; rfl
  have hprod : (∏ p ∈ N.primeFactors, p ^ N.factorization p) % 4 = 1 := by
    have : ∀ s : Finset ℕ, (∀ p ∈ s, (p ^ N.factorization p) % 4 = 1) →
        (∏ p ∈ s, p ^ N.factorization p) % 4 = 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s has ih =>
        intro hs
        rw [Finset.prod_insert has, Nat.mul_mod, hs a (Finset.mem_insert_self a s),
          ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))]
    exact this N.primeFactors hmod
  have hN_eq : ∏ p ∈ N.primeFactors, p ^ N.factorization p = N :=
    (Nat.prod_primeFactors_pow_factorization hN0).symm
  rw [hN_eq] at hprod
  omega

/-- Global vanishing: if `N % 4 = 3`, then `(Ed 1).LFunction N = 0`. -/
theorem LFunction_E1_eq_zero_of_mod4_three {N : ℕ} (hN : N % 4 = 3) :
    (Ed 1).LFunction N = 0 := by
  have hN0 : N ≠ 0 := by omega
  obtain ⟨p, hp, hp4, hodd⟩ := exists_prime_mod4_three_odd_val hN
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self N p
  have hcop : Nat.Coprime (p ^ N.factorization p) (N / p ^ N.factorization p) :=
    (Nat.coprime_ordCompl hp hN0).pow_left _
  rw [← hsplit, (isMultiplicative_LFunction (Ed 1)).map_mul_of_coprime hcop,
    LFunction_E1_prime_pow_zero_of_mod4_three hp hp4 hodd, zero_mul]

/-- Helper: `jacobiSym a p = legendreSym p a` for a prime `p`. -/
private theorem jacobiSym_prime_eq_legendreSym (a : ℤ) {p : ℕ} (hp : p.Prime) :
    haveI : Fact p.Prime := ⟨hp⟩
    jacobiSym a p = legendreSym p a := by
  have : Fact p.Prime := ⟨hp⟩
  simp [jacobiSym, Nat.primeFactorsList_prime hp]

/-- Global twist identity: if `N` is odd and coprime to `d`, then
`(Ed d).LFunction N = jacobiSym d N * (Ed 1).LFunction N`. -/
theorem LFunction_Ed_eq_jacobiSym_mul {d N : ℕ} (hN_odd : Odd N) (hcop : Nat.Coprime N d) :
    (Ed d).LFunction N = jacobiSym d N * (Ed 1).LFunction N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN1 : N = 1
    · subst hN1
      simp [(isMultiplicative_LFunction (Ed d)).map_one,
        (isMultiplicative_LFunction (Ed 1)).map_one]
    · have hN0 : N ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hN_odd
      let p := N.minFac
      have hp : p.Prime := Nat.minFac_prime hN1
      have hp_dvd : p ∣ N := Nat.minFac_dvd N
      have hp2 : p ≠ 2 := by
        intro h2
        rw [h2] at hp_dvd
        exact (Nat.not_even_iff_odd.mpr hN_odd) (even_iff_two_dvd.mpr hp_dvd)
      have hnd : ¬ p ∣ d := fun hpd => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd hpd)
      have hpos : 0 < N.factorization p := Nat.Prime.factorization_pos_of_dvd hp hN0 hp_dvd
      let k := N.factorization p
      let q := N / p ^ k
      have hsplit : p ^ k * q = N := Nat.ordProj_mul_ordCompl_eq_self N p
      have hcop_pq : Nat.Coprime (p ^ k) q := (Nat.coprime_ordCompl hp hN0).pow_left _
      have hq_lt : q < N := by
        have hpk_gt : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        exact Nat.div_lt_self (Nat.pos_of_ne_zero hN0) hpk_gt
      have hq_odd : Odd q := by
        have hq_dvd : q ∣ N := ⟨p ^ k, by linarith⟩
        exact hN_odd.of_dvd_nat hq_dvd
      have hq_cop : Nat.Coprime q d :=
        hcop.coprime_dvd_left ⟨p ^ k, by linarith⟩
      rw [← hsplit, (isMultiplicative_LFunction (Ed d)).map_mul_of_coprime hcop_pq,
        (isMultiplicative_LFunction (Ed 1)).map_mul_of_coprime hcop_pq,
        LFunction_Ed_prime_pow_twist hp hp2 hnd, ih q hq_lt hq_odd hq_cop]
      have : Fact p.Prime := ⟨hp⟩
      have : NeZero q := ⟨by intro h0; rw [h0] at hq_odd; exact Nat.not_odd_zero hq_odd⟩
      have hjac : jacobiSym (d : ℤ) (p ^ k * q) = (legendreSym p d) ^ k * jacobiSym (d : ℤ) q := by
        rw [jacobiSym.mul_right, jacobiSym.pow_right, jacobiSym_prime_eq_legendreSym (d : ℤ) hp]
      rw [hjac]
      ring

/-! ### Section 5B: Gauss sums and quadratic reciprocity -/

/-- The character `χ p x` in `H3` equals `legendreSym p x.val` for any odd prime `p`. -/
theorem chi_eq_legendreSym {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (x : Fin p) :
    haveI : Fact p.Prime := ⟨hp⟩
    (if (x.val : ZMod p) = 0 then 0 else if (x.val : ZMod p) ^ (p / 2) = 1 then 1 else -1 : ℤ) =
      legendreSym p (x.val : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  have heuler : (legendreSym p (x.val : ℤ) : ZMod p) = (x.val : ZMod p) ^ (p / 2) := by
    simpa using legendreSym.eq_pow p (x.val : ℤ)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  have h1ne : (-1 : ZMod p) ≠ (1 : ZMod p) := by
    intro h; exact h2ne (by linear_combination -h)
  by_cases hx0 : (x.val : ZMod p) = 0
  · rw [if_pos hx0]
    exact ((legendreSym.eq_zero_iff p (x.val : ℤ)).mpr (by simpa using hx0)).symm
  · rw [if_neg hx0]
    have hne0 : legendreSym p (x.val : ℤ) ≠ 0 := by
      intro h0
      have hz : ((x.val : ℤ) : ZMod p) = 0 := (legendreSym.eq_zero_iff p (x.val : ℤ)).mp h0
      exact hx0 (by simpa using hz)
    rcases legendreSym_trichotomy (p := p) (x.val : ℤ) with h | h | h
    · exact (hne0 h).elim
    · rw [h] at heuler ⊢
      rw [if_pos (by simpa using heuler.symm)]
    · rw [h] at heuler ⊢
      rw [if_neg (by simpa [← heuler] using h1ne)]

/-- For an odd prime `p`, the sum of `legendreSym p x` over `x : ZMod p` is `0`. -/
theorem sum_legendreSym_eq_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    haveI : Fact p.Prime := ⟨hp⟩
    ∑ x : ZMod p, legendreSym p (x.val : ℤ) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ : ∃ g : ZMod p, legendreSym p (g.val : ℤ) = -1 := by
    obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
      rw [ZMod.ringChar_zmod_n]; exact hp2)
    refine ⟨u, ?_⟩
    rw [legendreSym.eq_neg_one_iff p]
    simpa using hu
  have hg0 : g ≠ 0 := by
    intro h0; subst h0; simp at hg
  have hneg : ∑ x : ZMod p, legendreSym p (x.val : ℤ) =
      - ∑ x : ZMod p, legendreSym p (x.val : ℤ) := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft₀ g hg0)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    change legendreSym p ((g * x).val : ℤ) = _
    rw [legendreSym_zmod_mul, hg, neg_one_mul]
  omega

/-- Gauss sum at `N` divisible by `p` vanishes. -/
theorem gaussSum_eq_zero_of_dvd {p N : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hdvd : p ∣ N) :
    let phase := fun (r : ℚ) => Complex.exp (2 * Real.pi * Complex.I * (N : ℂ) * (r : ℂ))
    let χ := fun (x : Fin p) =>
      (if (x.val : ZMod p) = 0 then 0 else if (x.val : ZMod p) ^ (p / 2) = 1 then 1 else -1 : ℤ)
    ∑ x : Fin p, (χ x : ℂ) * phase ((x.val : ℚ) / p) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  intro phase χ
  obtain ⟨k, rfl⟩ := hdvd
  have hphase : ∀ x : Fin p, phase ((x.val : ℚ) / p) = 1 := by
    intro x
    dsimp only [phase]
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have heq : 2 * ↑Real.pi * Complex.I * ↑(p * k) * ↑((x.val : ℚ) / p) =
        ((k * x.val : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hp0]
    rw [heq, Complex.exp_nat_mul_two_pi_mul_I]
  have hsum : ∑ x : Fin p, (χ x : ℂ) * phase ((x.val : ℚ) / p) =
      ((∑ x : Fin p, legendreSym p (x.val : ℤ) : ℤ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hphase x, mul_one]
    exact congrArg Int.cast (chi_eq_legendreSym hp hp2 x)
  rw [hsum]
  have heq_zmod : ∑ x : Fin p, legendreSym p (x.val : ℤ) =
      ∑ x : ZMod p, legendreSym p (x.val : ℤ) := by
    have : NeZero p := ⟨hp.ne_zero⟩
    let e : Fin p ≃ ZMod p :=
      { toFun := fun x => (x.val : ZMod p)
        invFun := fun z => ⟨z.val, z.val_lt⟩
        left_inv := fun x => Fin.ext (ZMod.val_natCast_of_lt x.isLt)
        right_inv := fun z => ZMod.natCast_zmod_val z }
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hv : (e x).val = x.val := ZMod.val_natCast_of_lt x.isLt
    rw [hv]
  rw [heq_zmod, sum_legendreSym_eq_zero hp hp2, Int.cast_zero]

/-- Gauss sum at `N` coprime to `p` scales by `legendreSym p N`. -/
theorem gaussSum_eq_legendre_mul {p N : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hnd : ¬ p ∣ N) :
    haveI : Fact p.Prime := ⟨hp⟩
    let χ := fun (x : Fin p) =>
      (if (x.val : ZMod p) = 0 then 0 else if (x.val : ZMod p) ^ (p / 2) = 1 then 1 else -1 : ℤ)
    ∑ x : Fin p, (χ x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (N : ℂ) * ((x.val : ℚ) / p : ℂ)) =
      (legendreSym p (N : ℤ) : ℂ) *
        ∑ y : Fin p, (χ y : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((y.val : ℚ) / p : ℂ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  intro χ
  have hN0 : (N : ZMod p) ≠ 0 := fun h => hnd ((ZMod.natCast_eq_zero_iff N p).mp h)
  have hleg_sq : legendreSym p (N : ℤ) * legendreSym p (N : ℤ) = 1 := by
    have hne : legendreSym p (N : ℤ) ≠ 0 := by
      intro h0
      have hz : ((N : ℤ) : ZMod p) = 0 := (legendreSym.eq_zero_iff p N).mp h0
      exact hN0 (by simpa using hz)
    rcases legendreSym_trichotomy (p := p) (N : ℤ) with h | h | h
    · exact (hne h).elim
    · rw [h]; norm_num
    · rw [h]; norm_num
  let eFin : ZMod p ≃ Fin p :=
    { toFun := fun z => ⟨z.val, z.val_lt⟩
      invFun := fun x => (x.val : ZMod p)
      left_inv := fun z => ZMod.natCast_zmod_val z
      right_inv := fun x => Fin.ext (ZMod.val_natCast_of_lt x.isLt) }
  rw [← Equiv.sum_comp eFin, ← Equiv.sum_comp eFin, Finset.mul_sum]
  let eMul : ZMod p ≃ ZMod p := Equiv.mulLeft₀ (N : ZMod p) hN0
  conv_rhs => rw [← Equiv.sum_comp eMul]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hval_x : (eFin x).val = x.val := rfl
  have hval_Nx : (eFin (eMul x)).val = ((N : ZMod p) * x).val := rfl
  have hchi_x : χ (eFin x) = legendreSym p (x.val : ℤ) :=
    chi_eq_legendreSym hp hp2 (eFin x)
  have hchi_Nx : χ (eFin (eMul x)) = legendreSym p (((N : ZMod p) * x).val : ℤ) :=
    chi_eq_legendreSym hp hp2 (eFin (eMul x))
  rw [hchi_x, hchi_Nx, hval_x, hval_Nx]
  have hleg_eq : legendreSym p (((N : ZMod p) * x).val : ℤ) =
      legendreSym p (N : ℤ) * legendreSym p (x.val : ℤ) := by
    rw [legendreSym_zmod_mul]
    congr 1
    rw [legendreSym.mod p ((N : ZMod p).val : ℤ), legendreSym.mod p (N : ℤ)]
    congr 1
    have : (((N : ZMod p).val : ℤ) : ZMod p) = ((N : ℤ) : ZMod p) := by simp
    have hdvd : (p : ℤ) ∣ ((N : ZMod p).val : ℤ) - (N : ℤ) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp this.symm
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
  have hexp_eq :
      Complex.exp (2 * Real.pi * Complex.I * (N : ℂ) * ((x.val : ℚ) / p : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((((N : ZMod p) * x).val : ℚ) / p : ℂ)) := by
    have hmod : (N * x.val) % p = ((N : ZMod p) * x).val := by
      have : ((N * x.val : ℕ) : ZMod p) = (N : ZMod p) * x := by simp
      rw [← this, ZMod.val_natCast]
    have hdiv : (N * x.val : ℕ) = p * ((N * x.val) / p) + ((N : ZMod p) * x).val := by
      rw [← hmod]; exact (Nat.div_add_mod (N * x.val) p).symm
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have harg : 2 * ↑Real.pi * Complex.I * (N : ℂ) * ((x.val : ℚ) / p : ℂ) =
        2 * ↑Real.pi * Complex.I * ((((N : ZMod p) * x).val : ℚ) / p : ℂ) +
          (((N * x.val) / p : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hdivC : (N : ℂ) * (x.val : ℂ) =
          (p : ℂ) * (((N * x.val) / p : ℕ) : ℂ) + (((N : ZMod p) * x).val : ℂ) := by
        exact_mod_cast hdiv
      simp only [Rat.cast_natCast]
      field_simp [hp0]
      linear_combination hdivC
    rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  rw [hleg_eq, hexp_eq]
  have h1 : (legendreSym p (N : ℤ) : ℂ) * (legendreSym p (N : ℤ) : ℂ) = 1 := by
    exact_mod_cast hleg_sq
  push_cast
  calc (legendreSym p (x.val : ℤ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((((N : ZMod p) * x).val : ℂ) / (p : ℂ)))
      = ((legendreSym p (N : ℤ) : ℂ) * (legendreSym p (N : ℤ) : ℂ)) *
          ((legendreSym p (x.val : ℤ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((((N : ZMod p) * x).val : ℂ) / (p : ℂ)))) := by
        rw [h1, one_mul]
    _ = (legendreSym p (N : ℤ) : ℂ) *
          ((legendreSym p (N : ℤ) : ℂ) * (legendreSym p (x.val : ℤ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((((N : ZMod p) * x).val : ℂ) / (p : ℂ)))) := by
        ring

/-- Phase factor at `q = 1/8` for `N ≡ 1 (mod 4)` equals `exp(2πi/8) * jacobiSym 2 N`. -/
theorem phase_one_eighth {N : ℕ} (hN : N % 4 = 1) :
    Complex.exp (2 * Real.pi * Complex.I * (N : ℂ) * ((1 / 8 : ℚ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((1 / 8 : ℚ) : ℂ)) * (jacobiSym 2 N : ℂ) := by
  have hodd : Odd N := Nat.odd_iff.mpr (by omega)
  have hmod2 : N % 2 = 1 := by omega
  rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight]
  have hmod8 : N % 8 = 1 ∨ N % 8 = 5 := by omega
  rcases hmod8 with h1 | h5
  · have hdiv : N = 8 * (N / 8) + 1 := by omega
    have harg : 2 * ↑Real.pi * Complex.I * (N : ℂ) * ((1 / 8 : ℚ) : ℂ) =
        2 * ↑Real.pi * Complex.I * ((1 / 8 : ℚ) : ℂ) +
          ((N / 8 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hdivC : (N : ℂ) = 8 * ((N / 8 : ℕ) : ℂ) + 1 := by exact_mod_cast hdiv
      rw [hdivC]; push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    simp [h1, hmod2]
  · have hdiv : N = 8 * (N / 8) + 5 := by omega
    have harg : 2 * ↑Real.pi * Complex.I * (N : ℂ) * ((1 / 8 : ℚ) : ℂ) =
        2 * ↑Real.pi * Complex.I * ((1 / 8 : ℚ) : ℂ) +
          Real.pi * Complex.I + ((N / 8 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hdivC : (N : ℂ) = 8 * ((N / 8 : ℕ) : ℂ) + 5 := by exact_mod_cast hdiv
      rw [hdivC]; push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I,
      Complex.exp_pi_mul_I]
    simp [h5, hmod2]

/-- Product of `legendreSym p N` over `p ∈ M.primeFactorsList` equals `jacobiSym N M`
for any positive `M`. -/
theorem prod_legendreSym_eq_jacobiSym (N : ℕ) (M : ℕ) (hM : M ≠ 0) :
    (M.primeFactorsList.map (fun p =>
      if hp : p.Prime then
        haveI : Fact p.Prime := ⟨hp⟩
        legendreSym p (N : ℤ)
      else 1)).prod = jacobiSym (N : ℤ) M := by
  have haux : ∀ L : List ℕ, (∀ p ∈ L, p.Prime) →
      (L.map (fun p =>
        if hp : p.Prime then
          haveI : Fact p.Prime := ⟨hp⟩
          legendreSym p (N : ℤ)
        else 1)).prod = jacobiSym (N : ℤ) L.prod := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons p ps ih =>
      intro hmem
      have hp : p.Prime := hmem p List.mem_cons_self
      have : Fact p.Prime := ⟨hp⟩
      have hps : ∀ q ∈ ps, q.Prime := fun q hq => hmem q (List.mem_cons_of_mem p hq)
      have : NeZero ps.prod := ⟨List.prod_ne_zero (fun h0 => (hps 0 h0).ne_zero rfl)⟩
      simp only [List.map_cons, List.prod_cons, dif_pos hp]
      rw [jacobiSym.mul_right, jacobiSym_prime_eq_legendreSym (N : ℤ) hp, ih hps]
  have hprod : M.primeFactorsList.prod = M := Nat.prod_primeFactorsList hM
  rw [haux M.primeFactorsList (fun p hp => Nat.prime_of_mem_primeFactorsList hp), hprod]

end E27CongruentTwist

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R2.H3 := by
  intro n hn hmod8
  let a := (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).LFunction
  let b := (⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩ : WeierstrassCurve ℚ).LFunction
  let q : ℚ := if n % 2 = 0 then 1 / 8 else 0
  let M : ℕ := if n % 2 = 0 then n / 2 else n
  let m := M.primeFactorsList
  let phase := fun (j : ℕ) (r : ℚ) => Complex.exp (2 * Real.pi * Complex.I * (j + 1) * (r : ℂ))
  let χ := fun (p : ℕ) (x : Fin p) =>
    (if (x.val : ZMod p) = 0 then 0 else if (x.val : ZMod p) ^ (p / 2) = 1 then 1 else -1 : ℤ)
  have ha_eq : a = (E27CongruentTwist.Ed 1).LFunction := by
    simp [a, E27CongruentTwist.Ed]
  have hb_eq : b = (E27CongruentTwist.Ed n).LFunction := rfl
  have hM_odd : Odd M := by
    dsimp only [M]
    split_ifs with h2
    · rw [Nat.odd_iff]; omega
    · rw [Nat.odd_iff]; omega
  have hM0 : M ≠ 0 := by
    intro h0; rw [h0] at hM_odd; exact Nat.not_odd_zero hM_odd
  refine ⟨Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)) *
    (m.map (fun p => ∑ x : Fin p, (χ p x : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℚ) / p : ℂ)))).prod, ?_⟩
  intro j
  let N : ℕ := j + 1
  have hN_cast : ((j : ℂ) + 1) = (N : ℂ) := by simp [N]
  by_cases h2N : 2 ∣ N
  · have ha0 : a N = 0 := by
      rw [ha_eq]; exact E27CongruentTwist.LFunction_Ed_eq_zero_of_even squarefree_one h2N
    have hb0 : b N = 0 := by
      rw [hb_eq]; exact E27CongruentTwist.LFunction_Ed_eq_zero_of_even hn h2N
    change (a N : ℂ) * _ * _ = _ * (b N : ℂ)
    rw [ha0, hb0]; simp
  by_cases hN3 : N % 4 = 3
  · have ha0 : a N = 0 := by
      rw [ha_eq]; exact E27CongruentTwist.LFunction_E1_eq_zero_of_mod4_three hN3
    have hb0 : b N = 0 := by
      by_cases hcop : Nat.Coprime N n
      · rw [hb_eq, E27CongruentTwist.LFunction_Ed_eq_jacobiSym_mul
            (Nat.odd_iff.mpr (by omega)) hcop, ← ha_eq, ha0, mul_zero]
      · have hne1 : Nat.gcd N n ≠ 1 := hcop
        let p := (Nat.gcd N n).minFac
        have hp : p.Prime := Nat.minFac_prime hne1
        have hpgcd : p ∣ Nat.gcd N n := Nat.minFac_dvd _
        have hpN : p ∣ N := dvd_trans hpgcd (Nat.gcd_dvd_left N n)
        have hpn : p ∣ n := dvd_trans hpgcd (Nat.gcd_dvd_right N n)
        have hp2 : p ≠ 2 := fun h2 => h2N (h2 ▸ hpN)
        rw [hb_eq]
        exact E27CongruentTwist.LFunction_Ed_eq_zero_of_prime_dvd hn hp hp2 hpn hpN
    change (a N : ℂ) * _ * _ = _ * (b N : ℂ)
    rw [ha0, hb0]; simp
  have hN1 : N % 4 = 1 := by omega
  by_cases hdiv : ∃ p ∈ m, p ∣ N
  · obtain ⟨p, hpm, hpN⟩ := hdiv
    have hp : p.Prime := Nat.prime_of_mem_primeFactorsList hpm
    have hpM : p ∣ M := Nat.dvd_of_mem_primeFactorsList hpm
    have hpn : p ∣ n := by
      dsimp only [M] at hpM
      split_ifs at hpM with h2
      · exact dvd_trans hpM (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero h2))
      · exact hpM
    have hp2 : p ≠ 2 := fun h2 => h2N (h2 ▸ hpN)
    have hb0 : b N = 0 := by
      rw [hb_eq]
      exact E27CongruentTwist.LFunction_Ed_eq_zero_of_prime_dvd hn hp hp2 hpn hpN
    have hzero_mem : (0 : ℂ) ∈ m.map (fun p => ∑ x : Fin p, (χ p x : ℂ) * phase j ((x.val : ℚ) / p)) := by
      rw [List.mem_map]
      refine ⟨p, hpm, ?_⟩
      have h0 := E27CongruentTwist.gaussSum_eq_zero_of_dvd hp hp2 hpN
      convert h0 using 2 with x
      simp only [phase, hN_cast]; rfl
    have hprod0 : (m.map (fun p => ∑ x : Fin p, (χ p x : ℂ) * phase j ((x.val : ℚ) / p))).prod = 0 :=
      List.prod_eq_zero hzero_mem
    change (a N : ℂ) * _ * _ = _ * (b N : ℂ)
    rw [hprod0, hb0]; simp
  push Not at hdiv
  have hcop : Nat.Coprime N n := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let p := (Nat.gcd N n).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hpgcd : p ∣ Nat.gcd N n := Nat.minFac_dvd _
    have hpN : p ∣ N := dvd_trans hpgcd (Nat.gcd_dvd_left N n)
    have hpn : p ∣ n := dvd_trans hpgcd (Nat.gcd_dvd_right N n)
    have hp2 : p ≠ 2 := fun h2 => h2N (h2 ▸ hpN)
    have hpM : p ∣ M := by
      dsimp only [M]
      split_ifs with h2
      · have hcop2 : Nat.Coprime p 2 := (hp.coprime_iff_not_dvd).mpr (by
          intro h; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
        have hn2 : 2 * (n / 2) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h2)
        rw [← hn2] at hpn
        exact hcop2.dvd_of_dvd_mul_left hpn
      · exact hpn
    have hpm : p ∈ m := (Nat.mem_primeFactorsList hM0).mpr ⟨hp, hpM⟩
    exact hdiv p hpm hpN
  have hgauss_prod :
      (m.map (fun p => ∑ x : Fin p, (χ p x : ℂ) * phase j ((x.val : ℚ) / p))).prod =
        (jacobiSym (N : ℤ) M : ℂ) *
          (m.map (fun p => ∑ x : Fin p, (χ p x : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℚ) / p : ℂ)))).prod := by
    have hstep : ∀ (L : List ℕ), (∀ p ∈ L, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ N) →
        (L.map (fun p => ∑ x : Fin p, (χ p x : ℂ) * phase j ((x.val : ℚ) / p))).prod =
          ((L.map (fun p =>
            if hp : p.Prime then
              haveI : Fact p.Prime := ⟨hp⟩
              legendreSym p (N : ℤ)
            else 1)).prod : ℂ) *
            (L.map (fun p => ∑ x : Fin p, (χ p x : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℚ) / p : ℂ)))).prod := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons p ps ih =>
        intro hL
        obtain ⟨hp, hp2, hpN⟩ := hL p List.mem_cons_self
        have hps : ∀ r ∈ ps, r.Prime ∧ r ≠ 2 ∧ ¬ r ∣ N :=
          fun r hr => hL r (List.mem_cons_of_mem p hr)
        have : Fact p.Prime := ⟨hp⟩
        simp only [List.map_cons, List.prod_cons, dif_pos hp]
        rw [ih hps]
        have hg := E27CongruentTwist.gaussSum_eq_legendre_mul hp hp2 hpN
        have hg' : ∑ x : Fin p, (χ p x : ℂ) * phase j ((x.val : ℚ) / p) =
            (legendreSym p (N : ℤ) : ℂ) *
              ∑ y : Fin p, (χ p y : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * ((y.val : ℚ) / p : ℂ)) := by
          have hlhs : (∑ x : Fin p, (χ p x : ℂ) * phase j ((x.val : ℚ) / p)) =
              ∑ x : Fin p, (χ p x : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (N : ℂ) * ((x.val : ℚ) / p : ℂ)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            dsimp only [phase]
            rw [hN_cast]
            simp only [Rat.cast_div, Rat.cast_natCast]
          rw [hlhs]
          exact hg
        rw [hg']
        push_cast
        ring
    have hm_cond : ∀ p ∈ m, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ N := by
      intro p hpm
      have hp : p.Prime := Nat.prime_of_mem_primeFactorsList hpm
      have hpN : ¬ p ∣ N := hdiv p hpm
      have hp2 : p ≠ 2 := by
        intro h2; subst h2
        have h2M : 2 ∣ M := Nat.dvd_of_mem_primeFactorsList hpm
        exact (Nat.not_even_iff_odd.mpr hM_odd) (even_iff_two_dvd.mpr h2M)
      exact ⟨hp, hp2, hpN⟩
    have hmap_cast :
        (m.map (fun p =>
          if hp : p.Prime then
            haveI : Fact p.Prime := ⟨hp⟩
            (legendreSym p (N : ℤ) : ℂ)
          else (1 : ℂ))).prod = (jacobiSym (N : ℤ) M : ℂ) := by
      have h1 := E27CongruentTwist.prod_legendreSym_eq_jacobiSym N M hM0
      have h2 := congrArg (Int.cast (R := ℂ)) h1
      rw [Int.cast_list_prod, List.map_map] at h2
      rw [← h2]
      congr 1
      refine List.map_congr_left fun p _ => ?_
      dsimp only [Function.comp]
      split_ifs <;> simp
    rw [hstep m hm_cond, hmap_cast]
  have hqr : jacobiSym (N : ℤ) M = jacobiSym (M : ℤ) N :=
    jacobiSym.quadratic_reciprocity_one_mod_four hN1 hM_odd
  have hphase_jac :
      phase j q * (jacobiSym (M : ℤ) N : ℂ) =
        Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)) * (jacobiSym (n : ℤ) N : ℂ) := by
    dsimp only [phase, q, M]
    split_ifs with h2
    · have hph : Complex.exp (2 * Real.pi * Complex.I * (j + 1) * ((1 / 8 : ℚ) : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * ((1 / 8 : ℚ) : ℂ)) * (jacobiSym 2 N : ℂ) := by
        simpa [hN_cast] using E27CongruentTwist.phase_one_eighth hN1
      rw [hph]
      have hn_eq : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) := by omega
      rw [hn_eq, jacobiSym.mul_left]
      push_cast
      ring
    · simp
  have htwist : b N = jacobiSym (n : ℤ) N * a N := by
    rw [hb_eq, ha_eq]
    exact E27CongruentTwist.LFunction_Ed_eq_jacobiSym_mul (Nat.odd_iff.mpr (by omega)) hcop
  change (a N : ℂ) * phase j q *
      (m.map (fun p => ∑ x : Fin p, (χ p x : ℂ) * phase j ((x.val : ℚ) / p))).prod =
    Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)) *
      (m.map (fun p => ∑ x : Fin p, (χ p x : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℚ) / p : ℂ)))).prod * (b N : ℂ)
  rw [hgauss_prod, hqr, htwist]
  push_cast
  calc (a N : ℂ) * phase j q *
        ((jacobiSym (M : ℤ) N : ℂ) *
          (m.map (fun p => ∑ x : Fin p, (χ p x : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℚ) / p : ℂ)))).prod)
      = (a N : ℂ) * (phase j q * (jacobiSym (M : ℤ) N : ℂ)) *
          (m.map (fun p => ∑ x : Fin p, (χ p x : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℚ) / p : ℂ)))).prod := by ring
    _ = (a N : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)) * (jacobiSym (n : ℤ) N : ℂ)) *
          (m.map (fun p => ∑ x : Fin p, (χ p x : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℚ) / p : ℂ)))).prod := by
        rw [hphase_jac]
    _ = Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)) *
          (m.map (fun p => ∑ x : Fin p, (χ p x : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℚ) / p : ℂ)))).prod *
          ((jacobiSym (n : ℤ) N : ℂ) * (a N : ℂ)) := by ring
