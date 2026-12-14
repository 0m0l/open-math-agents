import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R2
import Mathlib

/-!
# Right Half-Plane Absolute Convergence of Elliptic Curve L-Series over Number Fields

Proves `OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R2.H1`:
for every number field `K` and every elliptic curve `E` over `K`, there exists `k : ℕ`
(specifically `k = Module.finrank ℤ (𝓞 K) + 4`) such that `E.LFunction` is `LSeriesSummable`
at `(k : ℂ)`.

Architecture:
1. `LocalEulerBound`: elementary quadratic-root point-count bound `1 ≤ |W(F)| ≤ 2|F| + 1`
   over finite fields, yielding `|localEulerFactor R W m| ≤ m^2`, prime-power support,
   and `localEulerFactor R W 1 = 1` for every DVR with finite residue field.
2. `GlobalLSeriesConv`: residue-field isomorphism `𝓞 K ⧸ v.asIdeal ≃+* ResidueField (adicCompletionIntegers K v)`,
   finiteness and degree bound `≤ Module.finrank ℤ (𝓞 K)` on primes above `p`, prime-power
   Dirichlet convolution bound `|E.LFunction (p^e)| ≤ (p^e)^(d+2)`, multiplicative extension
   to `|E.LFunction n| ≤ n^(d+2)`, and `LSeriesSummable` at `k = d + 4`.
-/

/-
# Local Euler Factor Bounds for Elliptic Curves over DVRs

Proves elementary point-counting and power-series inverse bounds for local Euler factors of
Weierstrass curves over discrete valuation rings with finite residue fields.
-/

namespace LocalEulerBound

/- ## Section 1: Point-Counting Bounds for Affine Weierstrass Curves over Finite Fields -/

/-- Over a finite field `F`, any affine Weierstrass curve has between `1` and `2 * |F| + 1` points. -/
theorem weierstrass_point_card_bounds {F : Type*} [Field F] [Fintype F]
    (W : WeierstrassCurve.Affine F) :
    1 ≤ Nat.card W.Point ∧ Nat.card W.Point ≤ 2 * Nat.card F + 1 := by
  classical
  -- For each `x : F`, define the monic quadratic `P x : Polynomial F` whose roots are the `y` satisfying `W.Equation x y`.
  let P (x : F) : Polynomial F :=
    Polynomial.X ^ 2 + Polynomial.C (W.a₁ * x + W.a₃) * Polynomial.X -
      Polynomial.C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hdeg1 : ∀ x : F,
      (Polynomial.C (W.a₁ * x + W.a₃) * Polynomial.X -
        Polynomial.C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)).natDegree <
      (Polynomial.X ^ 2 : Polynomial F).natDegree := by
    intro x
    rw [Polynomial.natDegree_X_pow]
    calc (Polynomial.C (W.a₁ * x + W.a₃) * Polynomial.X -
            Polynomial.C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)).natDegree
        ≤ max (Polynomial.C (W.a₁ * x + W.a₃) * Polynomial.X).natDegree
            (Polynomial.C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)).natDegree :=
          Polynomial.natDegree_sub_le _ _
      _ ≤ max 1 0 := max_le_max (by
          calc (Polynomial.C (W.a₁ * x + W.a₃) * Polynomial.X).natDegree
              ≤ (Polynomial.C (W.a₁ * x + W.a₃)).natDegree + (Polynomial.X : Polynomial F).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ 0 + 1 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]) (by rw [Polynomial.natDegree_C])
      _ < 2 := by norm_num
  have hP_eq : ∀ x : F, P x = Polynomial.X ^ 2 +
      (Polynomial.C (W.a₁ * x + W.a₃) * Polynomial.X -
        Polynomial.C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) := by
    intro x
    simp [P, add_sub_assoc]
  have hP_monic : ∀ x : F, (P x).Monic := by
    intro x
    rw [hP_eq x]
    exact (Polynomial.monic_X_pow 2).add_of_left (Polynomial.degree_lt_degree (hdeg1 x))
  have hP_ne : ∀ x : F, P x ≠ 0 := fun x => (hP_monic x).ne_zero
  have hP_deg : ∀ x : F, (P x).natDegree = 2 := by
    intro x
    rw [hP_eq x, Polynomial.natDegree_add_eq_left_of_natDegree_lt (hdeg1 x), Polynomial.natDegree_X_pow]
  have hP_eval : ∀ x y : F, W.Equation x y → (P x).eval y = 0 := by
    intro x y heq
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    simp only [P, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    linear_combination heq
  -- Inject `W.Point` into `Option (Σ x : F, {y : F // (P x).eval y = 0})`!
  let T := Option (Σ x : F, {y : F // (P x).eval y = 0})
  let f : W.Point → T := fun pt =>
    match pt with
    | .zero => none
    | .some (x := x) (y := y) h => some ⟨x, ⟨y, hP_eval x y h.left⟩⟩
  have hf_inj : Function.Injective f := by
    intro p₁ p₂ hp
    cases p₁ with
    | zero =>
      cases p₂ with
      | zero => rfl
      | some _ => simp [f] at hp
    | some h₁ =>
      cases p₂ with
      | zero => simp [f] at hp
      | some h₂ =>
        dsimp only [f] at hp
        injection hp with hp'
        injection hp' with hx hy
        subst hx
        have hy' := eq_of_heq hy
        injection hy' with hy''
        subst hy''
        rfl
  have hT_card : Fintype.card T ≤ 2 * Fintype.card F + 1 := by
    simp only [T, Fintype.card_option, Fintype.card_sigma]
    have hfiber : ∀ x : F, Fintype.card {y : F // (P x).eval y = 0} ≤ 2 := by
      intro x
      have hsub : (Finset.univ.filter (fun y : F => (P x).eval y = 0)) ⊆ (P x).roots.toFinset := by
        intro y hy
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (hP_ne x)]
        exact (Finset.mem_filter.mp hy).2
      calc Fintype.card {y : F // (P x).eval y = 0}
          = (Finset.univ.filter (fun y : F => (P x).eval y = 0)).card := Fintype.card_subtype _
        _ ≤ (P x).roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ (P x).roots.card := Multiset.toFinset_card_le _
        _ ≤ (P x).natDegree := Polynomial.card_roots' (P x)
        _ = 2 := hP_deg x
    calc (∑ x : F, Fintype.card {y : F // (P x).eval y = 0}) + 1
        ≤ (∑ _x : F, 2) + 1 := Nat.add_le_add_right (Finset.sum_le_sum fun x _ => hfiber x) 1
      _ = 2 * Fintype.card F + 1 := by simp [mul_comm]
  have hfin : Finite W.Point := Finite.of_injective f hf_inj
  have hne : Nonempty W.Point := ⟨.zero⟩
  constructor
  · exact Nat.card_pos
  · calc Nat.card W.Point
        ≤ Nat.card T := Nat.card_le_card_of_injective f hf_inj
      _ = Fintype.card T := Nat.card_eq_fintype_card
      _ ≤ 2 * Fintype.card F + 1 := hT_card
      _ = 2 * Nat.card F + 1 := by rw [Nat.card_eq_fintype_card]

/- ## Section 2: Power-Series Inverse Recurrence Bound -/

/-- If `P = 1 - a X + b X^2` over `ℤ` with `|a| ≤ q`, `|b| ≤ q` (`1 ≤ q`), then the inverse power
series `S = (P : PowerSeries ℤ).invOfUnit 1` satisfies `|coeff r S| ≤ (2 * q) ^ r` for all `r`,
and `coeff 0 S = 1`. -/
lemma invOfUnit_quadratic_coeff_bound (a b : ℤ) (q : ℕ) (hq : 1 ≤ q)
    (ha : |a| ≤ (q : ℤ)) (hb : |b| ≤ (q : ℤ)) :
    let P : Polynomial ℤ := 1 - Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2
    let S : PowerSeries ℤ := (P : PowerSeries ℤ).invOfUnit 1
    PowerSeries.coeff 0 S = 1 ∧
    ∀ r : ℕ, |PowerSeries.coeff r S| ≤ (2 * (q : ℤ)) ^ r := by
  intro P S
  have hP0 : PowerSeries.constantCoeff (P : PowerSeries ℤ) = 1 := by
    simp [P]
  have hmul : (P : PowerSeries ℤ) * S = 1 := by
    simp [S, PowerSeries.mul_invOfUnit (P : PowerSeries ℤ) 1 hP0]
  have hP_coeff : ∀ j : ℕ, PowerSeries.coeff j (P : PowerSeries ℤ) =
      if j = 0 then 1 else if j = 1 then -a else if j = 2 then b else 0 := by
    intro j
    rw [Polynomial.coeff_coe]
    rcases j with _ | _ | _ | j
    · simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]; norm_num
    · simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]; norm_num
    · simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]; norm_num
    · simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow,
        if_neg (show j + 3 ≠ 0 by omega), if_neg (show j + 3 ≠ 1 by omega),
        if_neg (show j + 3 ≠ 2 by omega)]
      simp
  have h0 : PowerSeries.coeff 0 S = 1 := by
    have h := congrArg (PowerSeries.coeff 0) hmul
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hP_coeff 0] at h
    simpa using h
  have h1 : PowerSeries.coeff 1 S = a := by
    have h := congrArg (PowerSeries.coeff 1) hmul
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (P : PowerSeries ℤ) * PowerSeries.coeff j S),
      Finset.sum_range_succ, Finset.sum_range_one] at h
    simp [hP_coeff, h0] at h
    linarith
  have hrec : ∀ r : ℕ, PowerSeries.coeff (r + 2) S =
      a * PowerSeries.coeff (r + 1) S - b * PowerSeries.coeff r S := by
    intro r
    have h := congrArg (PowerSeries.coeff (r + 2)) hmul
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (by omega)] at h
    -- Split `Finset.antidiagonal (r + 2)` at `(0, r+2)`, `(1, r+1)`, `(2, r)`, and all other terms are 0!
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (P : PowerSeries ℤ) * PowerSeries.coeff j S)] at h
    have hsum_eq : ∑ i ∈ Finset.range (r + 3),
        PowerSeries.coeff i (P : PowerSeries ℤ) * PowerSeries.coeff (r + 2 - i) S =
        PowerSeries.coeff (r + 2) S - a * PowerSeries.coeff (r + 1) S + b * PowerSeries.coeff r S := by
      have h3 : r + 3 = 3 + r := by omega
      rw [h3, Finset.sum_range_add]
      have htail : ∑ x ∈ Finset.range r,
          PowerSeries.coeff (3 + x) (P : PowerSeries ℤ) * PowerSeries.coeff (r + 2 - (3 + x)) S = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        rw [hP_coeff (3 + x)]
        simp [show 3 + x ≠ 1 by omega, show 3 + x ≠ 2 by omega]
      rw [htail, add_zero, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp [hP_coeff]
      ring
    rw [hsum_eq] at h
    linarith
  refine ⟨h0, ?_⟩
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rcases r with _ | _ | r
    · rw [h0]; simp
    · rw [h1, pow_one]; linarith
    · rw [hrec r]
      have ih1 := ih (r + 1) (by omega)
      have ih0 := ih r (by omega)
      have hq0 : (0 : ℤ) ≤ (q : ℤ) := by omega
      have h2q0 : (0 : ℤ) ≤ (2 * (q : ℤ)) ^ r := pow_nonneg (by omega) r
      calc |a * PowerSeries.coeff (r + 1) S - b * PowerSeries.coeff r S|
          ≤ |a * PowerSeries.coeff (r + 1) S| + |b * PowerSeries.coeff r S| := abs_sub _ _
        _ = |a| * |PowerSeries.coeff (r + 1) S| + |b| * |PowerSeries.coeff r S| := by rw [abs_mul, abs_mul]
        _ ≤ (q : ℤ) * (2 * (q : ℤ)) ^ (r + 1) + (q : ℤ) * (2 * (q : ℤ)) ^ r := by
            apply add_le_add
            · exact mul_le_mul ha ih1 (abs_nonneg _) hq0
            · exact mul_le_mul hb ih0 (abs_nonneg _) hq0
        _ = (2 * (q : ℤ) ^ 2 + (q : ℤ)) * (2 * (q : ℤ)) ^ r := by rw [pow_succ]; ring
        _ ≤ (4 * (q : ℤ) ^ 2) * (2 * (q : ℤ)) ^ r := by
            apply mul_le_mul_of_nonneg_right _ h2q0
            nlinarith
        _ = (2 * (q : ℤ)) ^ (r + 2) := by rw [pow_succ, pow_succ]; ring

/- ## Section 3: Main Local Euler Factor Bound -/

/-- For any DVR `R` with finite residue field of cardinality `q` and any Weierstrass curve `W` over
its fraction field `K`, the local Euler factor satisfies:
1. `localEulerFactor R W 0 = 0` and `localEulerFactor R W 1 = 1`;
2. `localEulerFactor R W m ≠ 0 → ∃ r, m = q ^ r`;
3. `|localEulerFactor R W m| ≤ (m : ℤ) ^ 2` for all `m : ℕ`. -/
theorem localEulerFactor_bounds (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (IsLocalRing.ResidueField R)]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    let q := Nat.card (IsLocalRing.ResidueField R)
    2 ≤ q ∧
    WeierstrassCurve.localEulerFactor R W 0 = 0 ∧
    WeierstrassCurve.localEulerFactor R W 1 = 1 ∧
    (∀ m : ℕ, WeierstrassCurve.localEulerFactor R W m ≠ 0 → ∃ r : ℕ, m = q ^ r) ∧
    (∀ m : ℕ, |WeierstrassCurve.localEulerFactor R W m| ≤ (m : ℤ) ^ 2) := by
  classical
  intro q
  have : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  have hq2 : 2 ≤ q := by
    change 2 ≤ Nat.card (IsLocalRing.ResidueField R)
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  -- Express `localPolynomial R W` in the unified quadratic form `1 - C a * X + C b * X ^ 2` with `|a|, |b| ≤ q`!
  have hquad : ∃ a b : ℤ, |a| ≤ (q : ℤ) ∧ |b| ≤ (q : ℤ) ∧
      WeierstrassCurve.localPolynomial R W =
        1 - Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2 := by
    unfold WeierstrassCurve.localPolynomial
    split_ifs with hgood hsplit hmult
    · refine ⟨(q : ℤ) + 1 - (Nat.card (WeierstrassCurve.reduction R (WeierstrassCurve.minimal R W)).toAffine.Point : ℤ),
        (q : ℤ), ?_, ?_, rfl⟩
      · obtain ⟨hlo, hhi⟩ := weierstrass_point_card_bounds
          (WeierstrassCurve.reduction R (WeierstrassCurve.minimal R W)).toAffine
        rw [abs_le]
        constructor <;> omega
      · simp
    · refine ⟨1, 0, by norm_num; omega, by norm_num, ?_⟩
      simp
    · refine ⟨-1, 0, by norm_num; omega, by norm_num, ?_⟩
      simp [sub_neg_eq_add]
    · refine ⟨0, 0, by norm_num, by norm_num, ?_⟩
      simp
  obtain ⟨a, b, ha, hb, hpoly_eq⟩ := hquad
  have hps := invOfUnit_quadratic_coeff_bound a b q (by omega) ha hb
  dsimp only at hps
  have hS_eq : WeierstrassCurve.localPowerSeries R W =
      ((1 - Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2 : Polynomial ℤ) : PowerSeries ℤ).invOfUnit 1 := by
    simp [WeierstrassCurve.localPowerSeries, hpoly_eq]
  rw [← hS_eq] at hps
  have hq_gt1 : 1 < q := by omega
  have heval_pow : ∀ r : ℕ, WeierstrassCurve.localEulerFactor R W (q ^ r) =
      PowerSeries.coeff r (WeierstrassCurve.localPowerSeries R W) := by
    intro r
    exact ArithmeticFunction.ofPowerSeries_apply_pow hq_gt1 _ r
  have heval_nonpow : ∀ m : ℕ, (∀ r : ℕ, m ≠ q ^ r) → WeierstrassCurve.localEulerFactor R W m = 0 := by
    intro m hm
    rw [WeierstrassCurve.localEulerFactor, ArithmeticFunction.ofPowerSeries_apply hq_gt1]
    exact Function.extend_apply' _ _ _ (fun ⟨r, hr⟩ => hm r hr.symm)
  refine ⟨hq2, ?_, ?_, ?_, ?_⟩
  · exact ArithmeticFunction.map_zero
  · simpa [pow_zero] using (heval_pow 0).trans hps.1
  · intro m hm
    by_contra hno
    push Not at hno
    exact hm (heval_nonpow m hno)
  · intro m
    by_cases hex : ∃ r : ℕ, m = q ^ r
    · obtain ⟨r, rfl⟩ := hex
      rw [heval_pow r]
      calc |PowerSeries.coeff r (WeierstrassCurve.localPowerSeries R W)|
          ≤ (2 * (q : ℤ)) ^ r := hps.2 r
        _ ≤ ((q : ℤ) ^ 2) ^ r := by
            apply pow_le_pow_left₀ (by omega)
            nlinarith
        _ = ((q ^ r : ℕ) : ℤ) ^ 2 := by
            push_cast
            rw [← pow_mul, ← pow_mul, mul_comm]
    · push Not at hex
      rw [heval_nonpow m hex, abs_zero]
      exact sq_nonneg (m : ℤ)

end LocalEulerBound

namespace GlobalLSeriesConv

open NumberField IsDedekindDomain Ideal ArithmeticFunction Filter

section ResidueField

variable {K : Type*} [Field K] [NumberField K]

/-- The natural ring homomorphism `𝓞 K →+* IsLocalRing.ResidueField (v.adicCompletionIntegers K)`
    is surjective with kernel `v.asIdeal`, yielding a ring isomorphism
    `(𝓞 K ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K)`. -/
noncomputable def residueFieldEquiv (v : HeightOneSpectrum (𝓞 K)) :
    (𝓞 K ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) := by
  let φ : 𝓞 K →+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
    (IsLocalRing.residue (v.adicCompletionIntegers K)).comp
      (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
  have hmem_max : ∀ y : v.adicCompletionIntegers K,
      y ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ↔ Valued.v y.1 < 1 := by
    intro y
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
    have hle : Valued.v y.1 ≤ 1 := y.2
    exact ⟨fun hne => lt_of_le_of_ne hle hne, fun hlt => hlt.ne⟩
  have hker : RingHom.ker φ = v.asIdeal := by
    ext a
    simp only [φ, RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff, hmem_max]
    have hval : Valued.v (algebraMap (𝓞 K) (v.adicCompletionIntegers K) a : v.adicCompletion K) =
        v.intValuation a := by
      rw [HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply]
      calc Valued.v ((algebraMap (𝓞 K) K a : v.adicCompletion K))
          = v.valuation K (algebraMap (𝓞 K) K a) :=
            HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (algebraMap (𝓞 K) K a)
        _ = v.intValuation a := HeightOneSpectrum.valuation_of_algebraMap v a
    rw [hval, HeightOneSpectrum.intValuation_lt_one_iff_mem]
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
    have hopen : IsOpen {w : v.adicCompletion K | Valued.v (w - z.1) < 1} := by
      have h1 : IsOpen {w : v.adicCompletion K | Valued.v w < 1} := by
        simpa using (Valued.isOpen_ball (v.adicCompletion K) 1)
      exact h1.preimage (continuous_id.sub continuous_const)
    have hz_mem : z.1 ∈ {w : v.adicCompletion K | Valued.v (w - z.1) < 1} := by
      simp
    obtain ⟨x, hx⟩ := (HeightOneSpectrum.denseRange_algebraMap (K := K) v).exists_mem_open
      hopen ⟨z.1, hz_mem⟩
    have hx_le : v.valuation K x ≤ 1 := by
      have h1 : Valued.v (algebraMap K (v.adicCompletion K) x - z.1) < 1 := hx
      have h2 : Valued.v z.1 ≤ 1 := z.2
      have h3 : Valued.v (x : v.adicCompletion K) ≤ 1 := by
        change Valued.v (algebraMap K (v.adicCompletion K) x) ≤ 1
        calc Valued.v (algebraMap K (v.adicCompletion K) x)
            = Valued.v ((algebraMap K (v.adicCompletion K) x - z.1) + z.1) := by ring_nf
          _ ≤ max (Valued.v (algebraMap K (v.adicCompletion K) x - z.1)) (Valued.v z.1) :=
              Valued.v.map_add _ _
          _ ≤ 1 := max_le h1.le h2
      rwa [HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at h3
    have hx_mem : x ∈ HeightOneSpectrum.valuationSubringAtPrime K v := by
      rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
      exact hx_le
    obtain ⟨⟨a, s⟩, has⟩ :=
      IsLocalization.surj v.asIdeal.primeCompl (⟨x, hx_mem⟩ : HeightOneSpectrum.valuationSubringAtPrime K v)
    have hs_not_mem : (s : 𝓞 K) ∉ v.asIdeal := s.2
    have hmax : v.asIdeal.IsMaximal := v.isMaximal
    have hcop : Ideal.span {(s : 𝓞 K)} ⊔ v.asIdeal = ⊤ := by
      by_contra hne
      have heq : v.asIdeal = Ideal.span {(s : 𝓞 K)} ⊔ v.asIdeal := hmax.eq_of_le hne le_sup_right
      have hmem : (s : 𝓞 K) ∈ Ideal.span {(s : 𝓞 K)} ⊔ v.asIdeal :=
        (le_sup_left : Ideal.span {(s : 𝓞 K)} ≤ Ideal.span {(s : 𝓞 K)} ⊔ v.asIdeal)
          (Ideal.subset_span (Set.mem_singleton _))
      rw [← heq] at hmem
      exact hs_not_mem hmem
    have h1_mem : (1 : 𝓞 K) ∈ Ideal.span {(s : 𝓞 K)} ⊔ v.asIdeal := by
      rw [hcop]; trivial
    rw [Submodule.mem_sup] at h1_mem
    obtain ⟨u, hu, w, hw, huw⟩ := h1_mem
    rw [Ideal.mem_span_singleton] at hu
    obtain ⟨t, rfl⟩ := hu
    refine ⟨a * t, ?_⟩
    apply sub_eq_zero.mp
    dsimp only [φ]
    rw [RingHom.comp_apply, ← map_sub, IsLocalRing.residue_eq_zero_iff, hmem_max]
    have hsub_eq : (algebraMap (𝓞 K) (v.adicCompletionIntegers K) (a * t) - z : v.adicCompletion K) =
        ((algebraMap (𝓞 K) K (a * t) - x : K) : v.adicCompletion K) +
        (algebraMap K (v.adicCompletion K) x - z.1) := by
      change (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (a * t))) - z.1 =
        (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (a * t) - x)) +
        (algebraMap K (v.adicCompletion K) x - z.1)
      rw [map_sub]
      ring
    change Valued.v ((algebraMap (𝓞 K) (v.adicCompletionIntegers K) (a * t) : v.adicCompletion K) - z.1) < 1
    rw [hsub_eq]
    refine lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt ?_ hx)
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    have hxs : x * algebraMap (𝓞 K) K (s : 𝓞 K) = algebraMap (𝓞 K) K a := by
      have h := congr_arg Subtype.val has
      simpa [IsScalarTower.algebraMap_apply (𝓞 K) (HeightOneSpectrum.valuationSubringAtPrime K v) K] using h
    have hdiff : algebraMap (𝓞 K) K (a * t) - x = -(x * algebraMap (𝓞 K) K w) := by
      have hw' : (s : 𝓞 K) * t - 1 = -w := by
        have : (s : 𝓞 K) * t + w = 1 := huw
        linear_combination this
      have : algebraMap (𝓞 K) K (a * t) = x * algebraMap (𝓞 K) K ((s : 𝓞 K) * t) := by
        rw [map_mul, ← hxs, map_mul]; ring
      rw [this]
      calc x * algebraMap (𝓞 K) K ((s : 𝓞 K) * t) - x
          = x * (algebraMap (𝓞 K) K ((s : 𝓞 K) * t) - 1) := by ring
        _ = x * algebraMap (𝓞 K) K ((s : 𝓞 K) * t - 1) := by rw [map_sub, map_one]
        _ = x * algebraMap (𝓞 K) K (-w) := by rw [hw']
        _ = -(x * algebraMap (𝓞 K) K w) := by rw [map_neg]; ring
    rw [hdiff, Valuation.map_neg, map_mul]
    have hw_lt : v.valuation K (algebraMap (𝓞 K) K w) < 1 := by
      rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
      exact hw
    calc v.valuation K x * v.valuation K (algebraMap (𝓞 K) K w)
        ≤ 1 * v.valuation K (algebraMap (𝓞 K) K w) := mul_le_mul_of_nonneg_right hx_le zero_le
      _ = v.valuation K (algebraMap (𝓞 K) K w) := one_mul _
      _ < 1 := hw_lt
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

theorem finite_residueField_adicCompletionIntegers (v : HeightOneSpectrum (𝓞 K)) :
    Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
  have : Finite (𝓞 K ⧸ v.asIdeal) :=
    Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  exact Finite.of_equiv (𝓞 K ⧸ v.asIdeal) (residueFieldEquiv v).toEquiv

theorem card_residueField_adicCompletionIntegers (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = Ideal.absNorm v.asIdeal := by
  rw [← Nat.card_congr (residueFieldEquiv v).toEquiv, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]

theorem isPrimePow_absNorm_heightOne (v : HeightOneSpectrum (𝓞 K)) :
    IsPrimePow (Ideal.absNorm v.asIdeal) := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨p, n, hn, _, hp, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  rw [hnorm]
  exact hp.isPrimePow.pow hn.ne'

theorem finite_heightOne_absNorm_le (N : ℕ) :
    {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal ≤ N}.Finite := by
  have hsub : {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal ≤ N} ⊆
      (fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal) ⁻¹'
        (⋃ k ∈ Finset.range (N + 1), {I : Ideal (𝓞 K) | Ideal.absNorm I = k}) := by
    intro v hv
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨Ideal.absNorm v.asIdeal, Nat.lt_succ_of_le hv, rfl⟩
  refine Set.Finite.subset ?_ hsub
  refine Set.Finite.preimage ?_ ((Finset.finite_toSet _).biUnion fun k _ =>
    Ideal.finite_setOfPred_absNorm_eq k)
  intro v₁ _ v₂ _ h
  exact HeightOneSpectrum.ext h

/-- For a rational prime `p`, the set of height-one primes `v` of `𝓞 K` with `p ∣ absNorm v.asIdeal`
    is finite and has cardinality at most `Module.finrank ℤ (𝓞 K)`. -/
theorem finite_heightOne_dvd_absNorm {p : ℕ} (hp : p.Prime) :
    {v : HeightOneSpectrum (𝓞 K) | p ∣ Ideal.absNorm v.asIdeal}.Finite := by
  have hsub : {v : HeightOneSpectrum (𝓞 K) | p ∣ Ideal.absNorm v.asIdeal} ⊆
      {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal ≤ p ^ Module.finrank ℤ (𝓞 K)} := by
    intro v hv
    have : v.asIdeal.IsMaximal := v.isMaximal
    obtain ⟨q, f, hf, hqmem, hq, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
    have hpq : p = q := by
      have : p ∣ q ^ f := hnorm ▸ hv
      exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow this)
    subst hpq
    have hle : Ideal.span {(p : 𝓞 K)} ≤ v.asIdeal :=
      (Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hqmem
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
    rw [Ideal.absNorm_span_natCast] at hdvd
    exact Nat.le_of_dvd (pow_pos hp.pos _) hdvd
  exact (finite_heightOne_absNorm_le (K := K) (p ^ Module.finrank ℤ (𝓞 K))).subset hsub

theorem card_heightOne_dvd_absNorm_le {p : ℕ} (hp : p.Prime) :
    (finite_heightOne_dvd_absNorm (K := K) hp).toFinset.card ≤ Module.finrank ℤ (𝓞 K) := by
  classical
  set S := (finite_heightOne_dvd_absNorm (K := K) hp).toFinset
  have hmem_p : ∀ v ∈ S, Ideal.span {(p : 𝓞 K)} ≤ v.asIdeal := by
    intro v hv
    have hdv : p ∣ Ideal.absNorm v.asIdeal := by
      dsimp [S] at hv
      rwa [Set.Finite.mem_toFinset] at hv
    have : v.asIdeal.IsMaximal := v.isMaximal
    obtain ⟨q, f, _, hqmem, hq, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
    have hpq : p = q :=
      (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow (hnorm ▸ hdv))
    subst hpq
    exact (Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hqmem
  have hprod_le : Ideal.span {(p : 𝓞 K)} ≤ ∏ v ∈ S, v.asIdeal := by
    have hcop : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → IsCoprime v.asIdeal w.asIdeal := by
      intro v _ w _ hne
      rw [Ideal.isCoprime_iff_sup_eq]
      have : v.asIdeal.IsMaximal := v.isMaximal
      have : w.asIdeal.IsMaximal := w.isMaximal
      exact Ideal.IsMaximal.coprime_of_ne ‹_› ‹_› (fun h => hne (HeightOneSpectrum.ext h))
    have hprod_eq_inf : ∀ (T : Finset (HeightOneSpectrum (𝓞 K))),
        (∀ v ∈ T, ∀ w ∈ T, v ≠ w → IsCoprime v.asIdeal w.asIdeal) →
        (∀ v ∈ T, Ideal.span {(p : 𝓞 K)} ≤ v.asIdeal) →
        Ideal.span {(p : 𝓞 K)} ≤ ∏ v ∈ T, v.asIdeal := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _ _; simp
      | insert a T ha ih =>
        intro hcopT hleT
        rw [Finset.prod_insert ha]
        have hcop_a : IsCoprime a.asIdeal (∏ v ∈ T, v.asIdeal) :=
          IsCoprime.prod_right fun v hv =>
            hcopT a (Finset.mem_insert_self _ _) v (Finset.mem_insert_of_mem hv)
              (fun h => ha (h ▸ hv))
        rw [Ideal.mul_eq_inf_of_isCoprime hcop_a]
        exact le_inf (hleT a (Finset.mem_insert_self _ _))
          (ih (fun v hv w hw => hcopT v (Finset.mem_insert_of_mem hv) w (Finset.mem_insert_of_mem hw))
              (fun v hv => hleT v (Finset.mem_insert_of_mem hv)))
    exact hprod_eq_inf S hcop hmem_p
  have hdvd : Ideal.absNorm (∏ v ∈ S, v.asIdeal) ∣ Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) :=
    Ideal.absNorm_dvd_absNorm_of_le hprod_le
  rw [map_prod, Ideal.absNorm_span_natCast] at hdvd
  have hle_prod : p ^ S.card ≤ ∏ v ∈ S, Ideal.absNorm v.asIdeal := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod' fun v hv => ?_
    have hdv : p ∣ Ideal.absNorm v.asIdeal := by
      dsimp [S] at hv
      rwa [Set.Finite.mem_toFinset] at hv
    have hpos : 0 < Ideal.absNorm v.asIdeal :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
    exact Nat.le_of_dvd hpos hdv
  have hle_pow : p ^ S.card ≤ p ^ Module.finrank ℤ (𝓞 K) :=
    hle_prod.trans (Nat.le_of_dvd (pow_pos hp.pos _) hdvd)
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle_pow

end ResidueField

section ArithmeticBounds

/-- Elementary bound `e + 1 ≤ p ^ e` for every prime `p` and `e ≥ 1`. -/
lemma add_one_le_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) : e + 1 ≤ p ^ e := by
  have hp2 : 2 ≤ p := hp.two_le
  have h2 : e + 1 ≤ 2 ^ e := by
    induction e with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · norm_num
      · have := ih hk
        rw [pow_succ]
        omega
  exact h2.trans (Nat.pow_le_pow_left hp2 e)

/-- Convolution bound at prime powers: if `|g i m| ≤ m^2` for all `i ∈ T` and `m`, then for every
    prime `p`, `e : ℕ`, and `j ≤ e`,
    `|(∏ i ∈ T, g i) (p ^ j)| ≤ (p ^ j)^2 * (e + 1)^T.card`. -/
lemma abs_finset_prod_primePow_le {ι : Type*} (T : Finset ι) (g : ι → ArithmeticFunction ℤ)
    (hg : ∀ i ∈ T, ∀ m : ℕ, |g i m| ≤ (m : ℤ) ^ 2) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∀ j ≤ e, |(∏ i ∈ T, g i) (p ^ j)| ≤ ((p ^ j : ℕ) : ℤ) ^ 2 * ((e + 1 : ℕ) : ℤ) ^ T.card := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro j _
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, mul_one]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · have hne : p ^ j ≠ 1 := (one_lt_pow₀ hp.one_lt hj.ne').ne'
      simp [ArithmeticFunction.one_apply_ne hne]
  | insert a T ha ih =>
    intro j hj
    rw [Finset.prod_insert ha, ArithmeticFunction.mul_apply, Finset.card_insert_of_notMem ha]
    have ih' := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have ha_bd := hg a (Finset.mem_insert_self _ _)
    calc |∑ x ∈ (p ^ j).divisorsAntidiagonal, g a x.1 * (∏ i ∈ T, g i) x.2|
        ≤ ∑ x ∈ (p ^ j).divisorsAntidiagonal, |g a x.1 * (∏ i ∈ T, g i) x.2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ (p ^ j).divisorsAntidiagonal,
            (((p ^ j : ℕ) : ℤ) ^ 2 * ((e + 1 : ℕ) : ℤ) ^ T.card) := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [Nat.mem_divisorsAntidiagonal] at hx
          have hx2_dvd : x.2 ∣ p ^ j := ⟨x.1, by linarith [hx.1]⟩
          obtain ⟨k, hkj, hxk⟩ := (Nat.dvd_prime_pow hp).mp hx2_dvd
          rw [abs_mul]
          have h1 : |g a x.1| ≤ (x.1 : ℤ) ^ 2 := ha_bd x.1
          have h2 : |(∏ i ∈ T, g i) x.2| ≤ (x.2 : ℤ) ^ 2 * ((e + 1 : ℕ) : ℤ) ^ T.card := by
            rw [hxk]
            exact ih' k (hkj.trans hj)
          calc |g a x.1| * |(∏ i ∈ T, g i) x.2|
              ≤ (x.1 : ℤ) ^ 2 * ((x.2 : ℤ) ^ 2 * ((e + 1 : ℕ) : ℤ) ^ T.card) :=
                mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
            _ = ((x.1 * x.2 : ℕ) : ℤ) ^ 2 * ((e + 1 : ℕ) : ℤ) ^ T.card := by push_cast; ring
            _ = ((p ^ j : ℕ) : ℤ) ^ 2 * ((e + 1 : ℕ) : ℤ) ^ T.card := by rw [hx.1]
      _ = ((p ^ j).divisorsAntidiagonal.card : ℤ) *
            (((p ^ j : ℕ) : ℤ) ^ 2 * ((e + 1 : ℕ) : ℤ) ^ T.card) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((e + 1 : ℕ) : ℤ) * (((p ^ j : ℕ) : ℤ) ^ 2 * ((e + 1 : ℕ) : ℤ) ^ T.card) := by
          have hcard : (p ^ j).divisorsAntidiagonal.card ≤ e + 1 := by
            have hle_div : (p ^ j).divisorsAntidiagonal.card ≤ (p ^ j).divisors.card := by
              refine Finset.card_le_card_of_injOn Prod.fst
                (fun x hx => Nat.fst_mem_divisors_of_mem_antidiagonal hx) ?_
              intro x hx y hy hxy
              rw [Finset.mem_coe, Nat.mem_divisorsAntidiagonal] at hx hy
              have hx1_pos : 0 < x.1 := Nat.pos_of_mul_pos_right (hx.1.symm ▸ pow_pos hp.pos j)
              have hx2 : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left hx1_pos (hx.1.trans (hxy ▸ hy.1.symm))
              exact Prod.ext hxy hx2
            rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range] at hle_div
            omega
          gcongr
      _ = ((p ^ j : ℕ) : ℤ) ^ 2 * ((e + 1 : ℕ) : ℤ) ^ (T.card + 1) := by
          rw [pow_succ]; ring

/-- If every `g i` agrees with `1` on all divisors of `m`, then `(∏ i ∈ T, g i) m = 1 m`. -/
lemma finset_prod_eq_one_on_divisors {ι : Type*} (T : Finset ι) (g : ι → ArithmeticFunction ℤ)
    {N : ℕ} (hg : ∀ i ∈ T, ∀ m, m ∣ N → g i m = (1 : ArithmeticFunction ℤ) m) :
    ∀ m, m ∣ N → (∏ i ∈ T, g i) m = (1 : ArithmeticFunction ℤ) m := by
  classical
  induction T using Finset.induction_on with
  | empty => intro m _; simp
  | insert a T ha ih =>
    intro m hm
    rw [Finset.prod_insert ha, ArithmeticFunction.mul_apply, ← one_mul (1 : ArithmeticFunction ℤ),
      ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Nat.mem_divisorsAntidiagonal] at hx
    have h1 : x.1 ∣ N := dvd_trans ⟨x.2, hx.1.symm⟩ hm
    have h2 : x.2 ∣ N := dvd_trans ⟨x.1, by linarith [hx.1]⟩ hm
    rw [hg a (Finset.mem_insert_self _ _) x.1 h1,
      ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)) x.2 h2]

/-- If `F : ArithmeticFunction ℤ` is multiplicative and `|F (p ^ e)| ≤ (p ^ e) ^ M` for all primes
    `p` and `e ≥ 1`, then `|F n| ≤ n ^ M` for all `n ≥ 1`. -/
lemma abs_of_isMultiplicative_of_primePow_le (F : ArithmeticFunction ℤ)
    (hmult : F.IsMultiplicative) (M : ℕ)
    (hpow : ∀ p e : ℕ, p.Prime → 1 ≤ e → |F (p ^ e)| ≤ ((p ^ e : ℕ) : ℤ) ^ M) :
    ∀ n : ℕ, 1 ≤ n → |F n| ≤ (n : ℤ) ^ M := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases eq_or_lt_of_le hn with rfl | hn1
    · rw [hmult.map_one]; norm_num
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1.ne'
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      set e := n.factorization p
      have he : 1 ≤ e :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
          (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by omega⟩))
      set a := p ^ e
      set b := n / a
      have ha_dvd : a ∣ n := Nat.ordProj_dvd n p
      have hab : a * b = n := Nat.mul_div_cancel' ha_dvd
      have ha_gt1 : 1 < a := one_lt_pow₀ hp.one_lt (by omega)
      have hb_pos : 1 ≤ b := by
        by_contra h
        have hb0 : b = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h)
        have hn0 : n = 0 := by rw [← hab, hb0, mul_zero]
        omega
      have hb_lt : b < n := by
        calc b = 1 * b := (one_mul b).symm
          _ < a * b := Nat.mul_lt_mul_of_pos_right ha_gt1 hb_pos
          _ = n := hab
      have hcop : Nat.Coprime a b := by
        refine Nat.Coprime.pow_left e ?_
        rw [hp.coprime_iff_not_dvd]
        intro hpb
        have hpe1 : p ^ (e + 1) ∣ n := by
          rw [pow_succ, ← hab]
          exact mul_dvd_mul_left (p ^ e) hpb
        have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpe1
        omega
      rw [← hab, hmult.map_mul_of_coprime hcop, abs_mul, Nat.cast_mul, mul_pow]
      exact mul_le_mul (hpow p e hp he) (ih b hb_lt hb_pos) (abs_nonneg _) (by positivity)

end ArithmeticBounds

section GlobalConvergence

/-- **Global `LSeriesSummable` theorem from elementary local Euler factor bounds:**
    For any elliptic curve `E` over a number field `K`, given the elementary local bounds
    `|localEulerFactor R W m| ≤ m^2`, prime-power support, and `localEulerFactor R W 1 = 1`
    at every finite place, `E.LFunction` is `LSeriesSummable` at `k = Module.finrank ℤ (𝓞 K) + 4`. -/
theorem lseries_summable_of_local_bounds
    {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K)
    (hbound : ∀ (v : HeightOneSpectrum (𝓞 K)) (m : ℕ),
      |((E.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)) m| ≤
        (m : ℤ) ^ 2)
    (hsupp : ∀ (v : HeightOneSpectrum (𝓞 K)) (m : ℕ),
      ((E.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)) m ≠ 0 →
        ∃ r : ℕ, m = (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))) ^ r)
    (hone : ∀ (v : HeightOneSpectrum (𝓞 K)),
      ((E.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)) 1 = 1) :
    ∃ k : ℕ, LSeriesSummable (fun n ↦ (E.LFunction n : ℂ)) (k : ℂ) := by
  classical
  let f : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℤ := fun v =>
    (E.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)
  set d := Module.finrank ℤ (𝓞 K)
  have hf_supp : ∀ (v : HeightOneSpectrum (𝓞 K)) (m : ℕ),
      f v m ≠ 0 → ∃ r : ℕ, m = (Ideal.absNorm v.asIdeal) ^ r := by
    intro v m hm
    simpa [card_residueField_adicCompletionIntegers v] using hsupp v m hm
  have hf_mult : ∀ v : HeightOneSpectrum (𝓞 K), (f v).IsMultiplicative := by
    intro v
    have hq : IsPrimePow (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))) := by
      rw [card_residueField_adicCompletionIntegers v]
      exact isPrimePow_absNorm_heightOne v
    have hc : ((E.baseChange (v.adicCompletion K)).localPowerSeries
        (v.adicCompletionIntegers K)).constantCoeff = 1 := by
      have h1 := hone v
      dsimp [WeierstrassCurve.localEulerFactor] at h1
      rwa [ArithmeticFunction.ofPowerSeries_apply_one] at h1
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hq _ hc
  have hL_mult : E.LFunction.IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_eulerProduct f hf_mult
  have hf_tends : ∀ n : ℕ, ∀ᶠ v in cofinite, f v n = (1 : ArithmeticFunction ℤ) n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Eventually.of_forall fun v => by simp
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn1
      · exact Eventually.of_forall fun v => by simpa [f] using hone v
      · refine Filter.mem_cofinite.mpr ((finite_heightOne_absNorm_le (K := K) n).subset ?_)
        intro v hv
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hv
        rw [ArithmeticFunction.one_apply_ne hn1.ne'] at hv
        obtain ⟨r, hr⟩ := hf_supp v n hv
        have hr0 : r ≠ 0 := by
          rintro rfl
          simp at hr
          omega
        have hq_le : Ideal.absNorm v.asIdeal ≤ (Ideal.absNorm v.asIdeal) ^ r :=
          Nat.le_self_pow hr0 _
        exact hr ▸ hq_le
  have hpow : ∀ p e : ℕ, p.Prime → 1 ≤ e →
      |E.LFunction (p ^ e)| ≤ ((p ^ e : ℕ) : ℤ) ^ (d + 2) := by
    intro p e hp he
    set S_p := (finite_heightOne_dvd_absNorm (K := K) hp).toFinset
    have hS_card : S_p.card ≤ d := card_heightOne_dvd_absNorm_le (K := K) hp
    have hev := ArithmeticFunction.tendsTo_eulerProduct_of_tendsTo f hf_tends (p ^ e)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨s₀, hs₀⟩ := hev
    set s := s₀ ∪ S_p
    have hs_eq : (∏ v ∈ s, f v) (p ^ e) = E.LFunction (p ^ e) :=
      hs₀ s Finset.subset_union_left
    rw [← hs_eq]
    have hsplit : ∏ v ∈ s, f v = (∏ v ∈ S_p, f v) * (∏ v ∈ s \ S_p, f v) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset Finset.subset_union_right]
    have hrest_one : ∀ v ∈ s \ S_p, ∀ m, m ∣ p ^ e → f v m = (1 : ArithmeticFunction ℤ) m := by
      intro v hv m hm
      have hv_not : ¬ (p ∣ Ideal.absNorm v.asIdeal) := by
        have h1 := (Finset.mem_sdiff.mp hv).2
        simpa [S_p] using h1
      rcases eq_or_ne m 1 with rfl | hm1
      · simpa [f] using hone v
      · rw [ArithmeticFunction.one_apply_ne hm1]
        by_contra hne
        obtain ⟨r, hr⟩ := hf_supp v m hne
        have hr0 : r ≠ 0 := by
          rintro rfl
          simp at hr
          exact hm1 hr
        have : v.asIdeal.IsMaximal := v.isMaximal
        obtain ⟨q, k, hk, _, hq, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
        have hqdvd : q ∣ p ^ e := by
          have h1 : q ∣ Ideal.absNorm v.asIdeal := by rw [hnorm]; exact dvd_pow_self q hk.ne'
          have h2 : Ideal.absNorm v.asIdeal ∣ m := by rw [hr]; exact dvd_pow_self _ hr0
          exact dvd_trans (dvd_trans h1 h2) hm
        have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqdvd)
        subst hqp
        exact hv_not (by rw [hnorm]; exact dvd_pow_self q hk.ne')
    have hprod_eq : (∏ v ∈ s, f v) (p ^ e) = (∏ v ∈ S_p, f v) (p ^ e) := by
      rw [hsplit, ArithmeticFunction.mul_apply]
      have hterm : ∀ x ∈ (p ^ e).divisorsAntidiagonal,
          (∏ v ∈ S_p, f v) x.1 * (∏ v ∈ s \ S_p, f v) x.2 =
          (∏ v ∈ S_p, f v) x.1 * (1 : ArithmeticFunction ℤ) x.2 := by
        intro x hx
        rw [Nat.mem_divisorsAntidiagonal] at hx
        have hx2 : x.2 ∣ p ^ e := ⟨x.1, by linarith [hx.1]⟩
        rw [finset_prod_eq_one_on_divisors (s \ S_p) f hrest_one x.2 hx2]
      rw [Finset.sum_congr rfl hterm, ← ArithmeticFunction.mul_apply, mul_one]
    rw [hprod_eq]
    have hbd := abs_finset_prod_primePow_le S_p f (fun v _ => hbound v) hp e e le_rfl
    have he_le : ((e + 1 : ℕ) : ℤ) ≤ ((p ^ e : ℕ) : ℤ) := by
      exact_mod_cast add_one_le_prime_pow hp he
    have hpow_le : ((e + 1 : ℕ) : ℤ) ^ S_p.card ≤ ((p ^ e : ℕ) : ℤ) ^ d := by
      calc ((e + 1 : ℕ) : ℤ) ^ S_p.card
          ≤ ((p ^ e : ℕ) : ℤ) ^ S_p.card := pow_le_pow_left₀ (by positivity) he_le _
        _ ≤ ((p ^ e : ℕ) : ℤ) ^ d :=
            pow_le_pow_right₀ (by exact_mod_cast Nat.one_le_pow e p hp.pos) hS_card
    calc |(∏ v ∈ S_p, f v) (p ^ e)|
        ≤ ((p ^ e : ℕ) : ℤ) ^ 2 * ((e + 1 : ℕ) : ℤ) ^ S_p.card := hbd
      _ ≤ ((p ^ e : ℕ) : ℤ) ^ 2 * ((p ^ e : ℕ) : ℤ) ^ d := by gcongr
      _ = ((p ^ e : ℕ) : ℤ) ^ (d + 2) := by rw [← pow_add, add_comm]
  have hall : ∀ n : ℕ, 1 ≤ n → |E.LFunction n| ≤ (n : ℤ) ^ (d + 2) :=
    abs_of_isMultiplicative_of_primePow_le E.LFunction hL_mult (d + 2) hpow
  refine ⟨d + 4, ?_⟩
  refine LSeriesSummable_of_le_const_mul_rpow (x := (d + 3 : ℝ)) (by simp; linarith) ⟨1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
  have h1 : ‖(E.LFunction n : ℂ)‖ = (|E.LFunction n| : ℝ) := by
    rw [Complex.norm_intCast]
  rw [h1, one_mul]
  have hexp : ((d + 3 : ℝ) - 1) = ((d + 2 : ℕ) : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_natCast]
  exact_mod_cast hall n hn1

end GlobalConvergence

end GlobalLSeriesConv

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R2.H1 := by
  intro K _ _ _ E _
  refine GlobalLSeriesConv.lseries_summable_of_local_bounds E ?_ ?_ ?_
  · intro v m
    have : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
      GlobalLSeriesConv.finite_residueField_adicCompletionIntegers v
    exact (LocalEulerBound.localEulerFactor_bounds (v.adicCompletionIntegers K)
      (E.baseChange (v.adicCompletion K))).2.2.2.2 m
  · intro v m hm
    have : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
      GlobalLSeriesConv.finite_residueField_adicCompletionIntegers v
    exact (LocalEulerBound.localEulerFactor_bounds (v.adicCompletionIntegers K)
      (E.baseChange (v.adicCompletion K))).2.2.2.1 m hm
  · intro v
    have : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
      GlobalLSeriesConv.finite_residueField_adicCompletionIntegers v
    exact (LocalEulerBound.localEulerFactor_bounds (v.adicCompletionIntegers K)
      (E.baseChange (v.adicCompletion K))).2.2.1
