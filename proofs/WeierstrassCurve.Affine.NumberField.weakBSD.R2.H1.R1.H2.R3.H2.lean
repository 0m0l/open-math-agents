import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R3
import Mathlib

/-!
# Overlap-Integral Double-Summability for Number-Field Elliptic Theta Profiles

Proves `OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R3.H2`:
for every elliptic curve `E` over a number field `K`, letting
`W t = ∫ u : Fin ([K : ℚ] - 1) → ℝ, exp (-(t * exp (-(∑ i, u i)) + ∑ i, exp (u i)))`
and `T n u = (E.LFunction n : ℝ) * W (n * exp u)`,
the series `∑ n, T n u` is summable for all `u : ℝ`, and for every `b : ℝ`,
each pairwise overlap `u ↦ T r.1 u * T r.2 (2 * b - u)` is integrable with
`Summable (fun r : ℕ × ℕ => ∫ u, ‖T r.1 u * T r.2 (2 * b - u)‖)`.

The proof combines two self-contained layers:
1. `LocalEulerS3` + `GlobalS3Conv` + `LFuncS3`: Proves `Summable (fun n ↦ |(E.LFunction n : ℝ)| / n^3)`
   via elementary point-counting, local power-series inverse bounds, and Euler-product convolution.
2. `OverlapKernel`: Proves `OverlapKernel.overlap_summable` for every `m : ℕ` (including `m = 0`)
   from `A 0 = 0` and `Summable (fun n ↦ |A n| / n^3)` via stretched-exponential kernel decay
   and `L¹` overlap integral bounds.
-/

/-
# Cubic-Weight Absolute Summability of Elliptic L-Function Coefficients
-/

/-
# Abscissa of Absolute Convergence `≤ 3` for Elliptic Curve L-Series over Number Fields

Proves `OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R3.H1`:
for every number field `K` (with `1 < [K : ℚ]`) and every elliptic curve `E` over `K`,
`LSeries.abscissaOfAbsConv (fun n ↦ (E.LFunction n : ℂ)) ≤ 3`.

Architecture:
1. `LocalEulerS3`: sharpened elementary quadratic recurrence bound `|c_r| ≤ 2^(r-1) q^r`
   from the trivial point-count bound `1 ≤ |W(F)| ≤ 2|F| + 1`, giving the local partial-sum
   bound `∑_{m=1}^N |a_v(m)| / m^3 ≤ exp(2 / q_v^2)` and the Dirichlet convolution product
   inequality `sum_Icc_finset_prod_div_cube_le`.
2. `GlobalS3Conv`: residue-field isomorphism `𝓞 K ⧸ v.asIdeal ≃+* ResidueField (adicCompletionIntegers K v)`,
   uniform prime-norm sum bound `∑_{N(v) ≤ N} 1 / N(v)^2 ≤ [𝓞 K : ℤ] * ∑' n, 1 / n^2`,
   uniform partial-sum bound at `s = 3`, and `LSeriesSummable.abscissaOfAbsConv_le`.
-/

/-
# Local Euler Factor `s = 3` Partial-Sum Bounds and Dirichlet Convolution Inequality

Proves elementary point-counting and power-series inverse bounds yielding:
1. `localEulerFactor_s3_sum_le`: for any DVR `R` with finite residue field of cardinality `q ≥ 2`
   and any Weierstrass curve `W` over `Frac(R)`,
   `∑ m ∈ Finset.Icc 1 N, (|localEulerFactor R W m| : ℝ) / (m : ℝ) ^ 3 ≤ Real.exp (2 / (q : ℝ) ^ 2)`.
2. `sum_Icc_finset_prod_div_cube_le`: for any finite family `g : ι → ArithmeticFunction ℤ` and
   `N : ℕ`,
   `∑ n ∈ Finset.Icc 1 N, (|(∏ v ∈ T, g v) n| : ℝ) / (n : ℝ) ^ 3 ≤ ∏ v ∈ T, ∑ m ∈ Finset.Icc 1 N, (|g v m| : ℝ) / (m : ℝ) ^ 3`.
-/

namespace LocalEulerS3

/- ## Section 1: Point-Counting Bounds for Affine Weierstrass Curves over Finite Fields -/

/-- Over a finite field `F`, any affine Weierstrass curve has between `1` and `2 * |F| + 1` points. -/
theorem weierstrass_point_card_bounds {F : Type*} [Field F] [Fintype F]
    (W : WeierstrassCurve.Affine F) :
    1 ≤ Nat.card W.Point ∧ Nat.card W.Point ≤ 2 * Nat.card F + 1 := by
  classical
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

/- ## Section 2: Sharpened Power-Series Inverse Recurrence Bound -/

/-- If `P = 1 - a X + b X^2` over `ℤ` with `|a| ≤ q`, `|b| ≤ q` (`2 ≤ q`), then the inverse power
series `S = (P : PowerSeries ℤ).invOfUnit 1` satisfies `coeff 0 S = 1` and
`|coeff (r + 1) S| ≤ 2 ^ r * q ^ (r + 1)` for all `r : ℕ`. -/
lemma invOfUnit_quadratic_coeff_bound_sharp (a b : ℤ) (q : ℕ) (hq : 2 ≤ q)
    (ha : |a| ≤ (q : ℤ)) (hb : |b| ≤ (q : ℤ)) :
    let P : Polynomial ℤ := 1 - Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2
    let S : PowerSeries ℤ := (P : PowerSeries ℤ).invOfUnit 1
    PowerSeries.coeff 0 S = 1 ∧
    ∀ r : ℕ, |PowerSeries.coeff (r + 1) S| ≤ 2 ^ r * (q : ℤ) ^ (r + 1) := by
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
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (P : PowerSeries ℤ) * PowerSeries.coeff j S)] at h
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
    · rw [h1]; simpa using ha
    · rw [hrec 0, h1, h0, mul_one]
      have hq0 : (0 : ℤ) ≤ (q : ℤ) := by omega
      calc |a * a - b|
          ≤ |a * a| + |b| := abs_sub _ _
        _ = |a| * |a| + |b| := by rw [abs_mul]
        _ ≤ (q : ℤ) * (q : ℤ) + (q : ℤ) :=
            add_le_add (mul_le_mul ha ha (abs_nonneg _) hq0) hb
        _ ≤ 2 ^ 1 * (q : ℤ) ^ 2 := by nlinarith
    · rw [hrec (r + 1)]
      have ih1 := ih (r + 1) (by omega)
      have ih0 := ih r (by omega)
      have hq0 : (0 : ℤ) ≤ (q : ℤ) := by omega
      have hbase : (0 : ℤ) ≤ 2 ^ r * (q : ℤ) ^ (r + 1) := by positivity
      calc |a * PowerSeries.coeff (r + 2) S - b * PowerSeries.coeff (r + 1) S|
          ≤ |a * PowerSeries.coeff (r + 2) S| + |b * PowerSeries.coeff (r + 1) S| := abs_sub _ _
        _ = |a| * |PowerSeries.coeff (r + 2) S| + |b| * |PowerSeries.coeff (r + 1) S| := by
            rw [abs_mul, abs_mul]
        _ ≤ (q : ℤ) * (2 ^ (r + 1) * (q : ℤ) ^ (r + 2)) +
            (q : ℤ) * (2 ^ r * (q : ℤ) ^ (r + 1)) := by
            apply add_le_add
            · exact mul_le_mul ha ih1 (abs_nonneg _) hq0
            · exact mul_le_mul hb ih0 (abs_nonneg _) hq0
        _ = (2 * (q : ℤ) ^ 2 + (q : ℤ)) * (2 ^ r * (q : ℤ) ^ (r + 1)) := by
            rw [pow_succ, pow_succ]; ring
        _ ≤ (4 * (q : ℤ) ^ 2) * (2 ^ r * (q : ℤ) ^ (r + 1)) := by
            apply mul_le_mul_of_nonneg_right _ hbase
            nlinarith
        _ = 2 ^ (r + 2) * (q : ℤ) ^ (r + 3) := by
            rw [pow_succ, pow_succ, pow_succ, pow_succ]; ring

/- ## Section 3: Local Euler Factor `s = 3` Partial-Sum Exponential Bound -/

/-- For any DVR `R` with finite residue field of cardinality `q ≥ 2`, any Weierstrass curve `W`
over `Frac(R)`, and any `N : ℕ`, the `s = 3` partial sum of `|localEulerFactor R W m| / m^3`
over `1 ≤ m ≤ N` is bounded by `Real.exp (2 / q^2)`. -/
theorem localEulerFactor_s3_sum_le (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (IsLocalRing.ResidueField R)]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (N : ℕ) :
    let q := Nat.card (IsLocalRing.ResidueField R)
    ∑ m ∈ Finset.Icc 1 N, (|(WeierstrassCurve.localEulerFactor R W m : ℝ)|) / (m : ℝ) ^ 3 ≤
      Real.exp (2 / (q : ℝ) ^ 2) := by
  classical
  intro q
  have : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  have hq2 : 2 ≤ q := by
    change 2 ≤ Nat.card (IsLocalRing.ResidueField R)
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hq_gt1 : 1 < q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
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
    · refine ⟨1, 0, by norm_num; omega, by norm_num, ?_⟩; simp
    · refine ⟨-1, 0, by norm_num; omega, by norm_num, ?_⟩; simp [sub_neg_eq_add]
    · refine ⟨0, 0, by norm_num, by norm_num, ?_⟩; simp
  obtain ⟨a, b, ha, hb, hpoly_eq⟩ := hquad
  have hps := invOfUnit_quadratic_coeff_bound_sharp a b q hq2 ha hb
  dsimp only at hps
  have hS_eq : WeierstrassCurve.localPowerSeries R W =
      ((1 - Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2 : Polynomial ℤ) : PowerSeries ℤ).invOfUnit 1 := by
    simp [WeierstrassCurve.localPowerSeries, hpoly_eq]
  rw [← hS_eq] at hps
  have heval_pow : ∀ r : ℕ, WeierstrassCurve.localEulerFactor R W (q ^ r) =
      PowerSeries.coeff r (WeierstrassCurve.localPowerSeries R W) :=
    fun r => ArithmeticFunction.ofPowerSeries_apply_pow hq_gt1 _ r
  have heval_nonpow : ∀ m : ℕ, (∀ r : ℕ, m ≠ q ^ r) → WeierstrassCurve.localEulerFactor R W m = 0 := by
    intro m hm
    rw [WeierstrassCurve.localEulerFactor, ArithmeticFunction.ofPowerSeries_apply hq_gt1]
    exact Function.extend_apply' _ _ _ (fun ⟨r, hr⟩ => hm r hr.symm)
  -- Bound the sum over `Icc 1 N` by the sum over `r ∈ range (N + 1)` of terms at `q ^ r`.
  have hsub : Finset.Icc 1 N ∩ (Finset.range (N + 1)).image (fun r => q ^ r) ⊆
      (Finset.range (N + 1)).image (fun r => q ^ r) := Finset.inter_subset_right
  have hsum_le_pow :
      ∑ m ∈ Finset.Icc 1 N, |(WeierstrassCurve.localEulerFactor R W m : ℝ)| / (m : ℝ) ^ 3 ≤
        ∑ r ∈ Finset.range (N + 1),
          |(WeierstrassCurve.localEulerFactor R W (q ^ r) : ℝ)| / ((q ^ r : ℕ) : ℝ) ^ 3 := by
    have h1 :
        ∑ m ∈ Finset.Icc 1 N, |(WeierstrassCurve.localEulerFactor R W m : ℝ)| / (m : ℝ) ^ 3 =
          ∑ m ∈ Finset.Icc 1 N ∩ (Finset.range (N + 1)).image (fun r => q ^ r),
            |(WeierstrassCurve.localEulerFactor R W m : ℝ)| / (m : ℝ) ^ 3 := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro m hm hnot
      have hno : ∀ r : ℕ, m ≠ q ^ r := by
        intro r hr
        apply hnot
        rw [Finset.mem_inter]
        refine ⟨hm, Finset.mem_image.mpr ⟨r, ?_, hr.symm⟩⟩
        rw [Finset.mem_range]
        have hmle : m ≤ N := (Finset.mem_Icc.mp hm).2
        have hrle : r < q ^ r := Nat.lt_pow_self hq_gt1
        omega
      rw [heval_nonpow m hno]; simp
    rw [h1]
    calc ∑ m ∈ Finset.Icc 1 N ∩ (Finset.range (N + 1)).image (fun r => q ^ r),
            |(WeierstrassCurve.localEulerFactor R W m : ℝ)| / (m : ℝ) ^ 3
        ≤ ∑ m ∈ (Finset.range (N + 1)).image (fun r => q ^ r),
            |(WeierstrassCurve.localEulerFactor R W m : ℝ)| / (m : ℝ) ^ 3 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ r ∈ Finset.range (N + 1),
            |(WeierstrassCurve.localEulerFactor R W (q ^ r) : ℝ)| / ((q ^ r : ℕ) : ℝ) ^ 3 :=
          Finset.sum_image (fun a _ b _ hab => Nat.pow_right_injective hq_gt1 hab)
  -- Now bound `∑ r ∈ range (N + 1)` by `1 + 2 / q^2 ≤ exp (2 / q^2)`.
  have hgeom : ∑ r ∈ Finset.range (N + 1),
      |(WeierstrassCurve.localEulerFactor R W (q ^ r) : ℝ)| / ((q ^ r : ℕ) : ℝ) ^ 3 ≤
      1 + 2 / (q : ℝ) ^ 2 := by
    rw [Finset.sum_range_succ']
    have h0 : |(WeierstrassCurve.localEulerFactor R W (q ^ 0) : ℝ)| / ((q ^ 0 : ℕ) : ℝ) ^ 3 = 1 := by
      rw [heval_pow 0, hps.1]; simp
    rw [h0, add_comm]
    apply add_le_add_right
    have hterm : ∀ r : ℕ,
        |(WeierstrassCurve.localEulerFactor R W (q ^ (r + 1)) : ℝ)| / ((q ^ (r + 1) : ℕ) : ℝ) ^ 3 ≤
          (1 / (q : ℝ) ^ 2) * (1 / 2 : ℝ) ^ r := by
      intro r
      rw [heval_pow (r + 1)]
      have hbd : |((PowerSeries.coeff (r + 1) (WeierstrassCurve.localPowerSeries R W) : ℤ) : ℝ)| ≤
          2 ^ r * (q : ℝ) ^ (r + 1) := by
        exact_mod_cast hps.2 r
      have hq2r : (2 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / 2 := by
        have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      calc |((PowerSeries.coeff (r + 1) (WeierstrassCurve.localPowerSeries R W) : ℤ) : ℝ)| /
              ((q ^ (r + 1) : ℕ) : ℝ) ^ 3
          ≤ (2 ^ r * (q : ℝ) ^ (r + 1)) / ((q : ℝ) ^ (r + 1)) ^ 3 := by
            push_cast
            exact div_le_div_of_nonneg_right hbd (by positivity)
        _ = (1 / (q : ℝ) ^ 2) * ((2 : ℝ) / (q : ℝ) ^ 2) ^ r := by
            have hqne : (q : ℝ) ≠ 0 := hq_pos.ne'
            rw [div_pow, ← pow_mul, ← pow_mul]
            field_simp [hqne]
            rw [← pow_add, ← pow_add]
            congr 1
            ring
        _ ≤ (1 / (q : ℝ) ^ 2) * (1 / 2 : ℝ) ^ r := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_left₀ (by positivity) hq2r r
    have hsum_half : ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ r ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
      have hden : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
      rw [hden, div_neg]
      linarith
    calc ∑ r ∈ Finset.range N,
            |(WeierstrassCurve.localEulerFactor R W (q ^ (r + 1)) : ℝ)| /
              ((q ^ (r + 1) : ℕ) : ℝ) ^ 3
        ≤ ∑ r ∈ Finset.range N, (1 / (q : ℝ) ^ 2) * (1 / 2 : ℝ) ^ r :=
          Finset.sum_le_sum fun r _ => hterm r
      _ = (1 / (q : ℝ) ^ 2) * ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ r := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / (q : ℝ) ^ 2) * 2 :=
          mul_le_mul_of_nonneg_left hsum_half (by positivity)
      _ = 2 / (q : ℝ) ^ 2 := by ring
  exact hsum_le_pow.trans (hgeom.trans (Real.add_one_le_exp (2 / (q : ℝ) ^ 2) |> fun h => by linarith))

/- ## Section 4: Dirichlet Convolution Partial-Sum Product Inequality -/

/-- For any two arithmetic functions `f, g : ArithmeticFunction ℤ` and any `N : ℕ`,
the `s = 3` partial sum of `|(f * g) n| / n^3` over `1 ≤ n ≤ N` is at most the product of the
corresponding partial sums for `f` and `g`. -/
lemma sum_Icc_mul_div_cube_le (f g : ArithmeticFunction ℤ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (|((f * g) n : ℝ)|) / (n : ℝ) ^ 3 ≤
      (∑ d ∈ Finset.Icc 1 N, (|(f d : ℝ)|) / (d : ℝ) ^ 3) *
      (∑ m ∈ Finset.Icc 1 N, (|(g m : ℝ)|) / (m : ℝ) ^ 3) := by
  classical
  have h1 : ∀ n ∈ Finset.Icc 1 N,
      |((f * g) n : ℝ)| / (n : ℝ) ^ 3 ≤
        ∑ p ∈ n.divisorsAntidiagonal, (|(f p.1 : ℝ)| / (p.1 : ℝ) ^ 3) * (|(g p.2 : ℝ)| / (p.2 : ℝ) ^ 3) := by
    intro n hn
    have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
    rw [ArithmeticFunction.mul_apply, Int.cast_sum]
    calc |∑ p ∈ n.divisorsAntidiagonal, ((f p.1 * g p.2 : ℤ) : ℝ)| / (n : ℝ) ^ 3
        ≤ (∑ p ∈ n.divisorsAntidiagonal, |((f p.1 * g p.2 : ℤ) : ℝ)|) / (n : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = ∑ p ∈ n.divisorsAntidiagonal, |((f p.1 * g p.2 : ℤ) : ℝ)| / (n : ℝ) ^ 3 :=
          Finset.sum_div _ _ _
      _ = ∑ p ∈ n.divisorsAntidiagonal,
            (|(f p.1 : ℝ)| / (p.1 : ℝ) ^ 3) * (|(g p.2 : ℝ)| / (p.2 : ℝ) ^ 3) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hmul : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
          rw [Int.cast_mul, abs_mul, ← hmul, Nat.cast_mul, mul_pow, mul_div_mul_comm]
  calc ∑ n ∈ Finset.Icc 1 N, |((f * g) n : ℝ)| / (n : ℝ) ^ 3
      ≤ ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal,
          (|(f p.1 : ℝ)| / (p.1 : ℝ) ^ 3) * (|(g p.2 : ℝ)| / (p.2 : ℝ) ^ 3) :=
        Finset.sum_le_sum h1
    _ = ∑ x ∈ (Finset.Icc 1 N).biUnion Nat.divisorsAntidiagonal,
          (|(f x.1 : ℝ)| / (x.1 : ℝ) ^ 3) * (|(g x.2 : ℝ)| / (x.2 : ℝ) ^ 3) := by
        symm
        apply Finset.sum_biUnion
        intro n₁ _ n₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Nat.mem_divisorsAntidiagonal.mp hp1).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hp2).1)
    _ ≤ ∑ x ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
          (|(f x.1 : ℝ)| / (x.1 : ℝ) ^ 3) * (|(g x.2 : ℝ)| / (x.2 : ℝ) ^ 3) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          rw [Finset.mem_biUnion] at hp
          obtain ⟨n, hn, hpn⟩ := hp
          obtain ⟨hmul, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hpn
          have hnle : n ≤ N := (Finset.mem_Icc.mp hn).2
          have hp1_pos : 1 ≤ p.1 := Nat.pos_of_ne_zero (fun h => hn0 (by rw [← hmul, h, zero_mul]))
          have hp2_pos : 1 ≤ p.2 := Nat.pos_of_ne_zero (fun h => hn0 (by rw [← hmul, h, mul_zero]))
          have hp1_le : p.1 ≤ N := (Nat.le_mul_of_pos_right p.1 hp2_pos).trans (hmul.le.trans hnle)
          have hp2_le : p.2 ≤ N := (Nat.le_mul_of_pos_left p.2 hp1_pos).trans (hmul.le.trans hnle)
          exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp1_pos, hp1_le⟩, Finset.mem_Icc.mpr ⟨hp2_pos, hp2_le⟩⟩
        · intro _ _ _; positivity
    _ = (∑ d ∈ Finset.Icc 1 N, |(f d : ℝ)| / (d : ℝ) ^ 3) *
        (∑ m ∈ Finset.Icc 1 N, |(g m : ℝ)| / (m : ℝ) ^ 3) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]

/-- Iterated Dirichlet convolution partial-sum bound over any finite index set `T`. -/
theorem sum_Icc_finset_prod_div_cube_le {ι : Type*} (T : Finset ι)
    (g : ι → ArithmeticFunction ℤ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (|((∏ v ∈ T, g v) n : ℝ)|) / (n : ℝ) ^ 3 ≤
      ∏ v ∈ T, ∑ m ∈ Finset.Icc 1 N, (|(g v m : ℝ)|) / (m : ℝ) ^ 3 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    by_cases hN : 1 ≤ N
    · rw [Finset.sum_eq_single 1]
      · simp
      · intro n _ hn1
        simp [hn1]
      · intro h; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩) h
    · have hN0 : N = 0 := by omega
      subst hN0; simp
  | insert v T hv ih =>
    rw [Finset.prod_insert hv, Finset.prod_insert hv]
    calc ∑ n ∈ Finset.Icc 1 N, |((g v * ∏ w ∈ T, g w) n : ℝ)| / (n : ℝ) ^ 3
        ≤ (∑ d ∈ Finset.Icc 1 N, |(g v d : ℝ)| / (d : ℝ) ^ 3) *
          (∑ m ∈ Finset.Icc 1 N, |((∏ w ∈ T, g w) m : ℝ)| / (m : ℝ) ^ 3) :=
          sum_Icc_mul_div_cube_le (g v) (∏ w ∈ T, g w) N
      _ ≤ (∑ d ∈ Finset.Icc 1 N, |(g v d : ℝ)| / (d : ℝ) ^ 3) *
          (∏ w ∈ T, ∑ m ∈ Finset.Icc 1 N, |(g w m : ℝ)| / (m : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg fun _ _ => by positivity)

end LocalEulerS3

namespace GlobalS3Conv

open NumberField IsDedekindDomain Ideal ArithmeticFunction Filter

section ResidueFieldAndPlaces

variable {K : Type*} [Field K] [NumberField K]

/-- Ring isomorphism `(𝓞 K ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K)`. -/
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
      IsLocalization.surj v.asIdeal.primeCompl
        (⟨x, hx_mem⟩ : HeightOneSpectrum.valuationSubringAtPrime K v)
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

theorem one_lt_absNorm_heightOne (v : HeightOneSpectrum (𝓞 K)) :
    1 < Ideal.absNorm v.asIdeal := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨p, n, hn, _, hp, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  rw [hnorm]
  exact one_lt_pow₀ hp.one_lt hn.ne'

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

/-- Summability of `1 / n^2` over `ℕ`. -/
lemma summable_inv_sq : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
  Real.summable_one_div_nat_pow.mpr one_lt_two

/-- Uniform bound on `∑ v ∈ S_N, 1 / (absNorm v)^2` independent of `N`. -/
theorem sum_inv_absNorm_sq_le (N : ℕ) :
    ∑ v ∈ (finite_heightOne_absNorm_le (K := K) N).toFinset,
      (1 : ℝ) / (Ideal.absNorm v.asIdeal : ℝ) ^ 2 ≤
    (Module.finrank ℤ (𝓞 K) : ℝ) * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := by
  classical
  set S_N := (finite_heightOne_absNorm_le (K := K) N).toFinset
  have hmaps : ∀ v ∈ S_N, (Ideal.absNorm v.asIdeal).minFac ∈ Finset.Icc 1 N := by
    intro v hv
    have hv_le : Ideal.absNorm v.asIdeal ≤ N := by
      dsimp [S_N] at hv
      rwa [Set.Finite.mem_toFinset] at hv
    have hgt1 : 1 < Ideal.absNorm v.asIdeal := one_lt_absNorm_heightOne v
    have hp : (Ideal.absNorm v.asIdeal).minFac.Prime := Nat.minFac_prime hgt1.ne'
    have hle : (Ideal.absNorm v.asIdeal).minFac ≤ Ideal.absNorm v.asIdeal :=
      Nat.minFac_le (by omega)
    exact Finset.mem_Icc.mpr ⟨hp.one_lt.le, hle.trans hv_le⟩
  have hfiber := Finset.sum_fiberwise_of_maps_to hmaps
    (fun v => (1 : ℝ) / (Ideal.absNorm v.asIdeal : ℝ) ^ 2)
  rw [← hfiber]
  calc ∑ p ∈ Finset.Icc 1 N,
        ∑ v ∈ S_N with (Ideal.absNorm v.asIdeal).minFac = p,
          (1 : ℝ) / (Ideal.absNorm v.asIdeal : ℝ) ^ 2
      ≤ ∑ p ∈ Finset.Icc 1 N, (Module.finrank ℤ (𝓞 K) : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun p hpI => ?_
        by_cases hp : p.Prime
        · have hsub : (S_N.filter fun v => (Ideal.absNorm v.asIdeal).minFac = p) ⊆
              (finite_heightOne_dvd_absNorm (K := K) hp).toFinset := by
            intro v hv
            rw [Finset.mem_filter] at hv
            rw [Set.Finite.mem_toFinset]
            exact hv.2 ▸ Nat.minFac_dvd (Ideal.absNorm v.asIdeal)
          have hcard : (S_N.filter fun v => (Ideal.absNorm v.asIdeal).minFac = p).card ≤
              Module.finrank ℤ (𝓞 K) :=
            (Finset.card_le_card hsub).trans (card_heightOne_dvd_absNorm_le (K := K) hp)
          calc ∑ v ∈ S_N with (Ideal.absNorm v.asIdeal).minFac = p,
                (1 : ℝ) / (Ideal.absNorm v.asIdeal : ℝ) ^ 2
              ≤ ∑ _v ∈ S_N with (Ideal.absNorm _v.asIdeal).minFac = p,
                  (1 : ℝ) / (p : ℝ) ^ 2 := by
                refine Finset.sum_le_sum fun v hv => ?_
                rw [Finset.mem_filter] at hv
                have hgt1 : 1 < Ideal.absNorm v.asIdeal := one_lt_absNorm_heightOne v
                have hple : p ≤ Ideal.absNorm v.asIdeal := hv.2 ▸ Nat.minFac_le (by omega)
                have hpleR : (p : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast hple
                have hppos : (0 : ℝ) < (p : ℝ) ^ 2 := by
                  have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
                  positivity
                exact one_div_le_one_div_of_le hppos (pow_le_pow_left₀ (by positivity) hpleR 2)
            _ = ((S_N.filter fun v => (Ideal.absNorm v.asIdeal).minFac = p).card : ℝ) *
                  ((1 : ℝ) / (p : ℝ) ^ 2) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (Module.finrank ℤ (𝓞 K) : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) := by
                gcongr
        · have hempty : (S_N.filter fun v => (Ideal.absNorm v.asIdeal).minFac = p) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro v _ hEq
            have hgt1 : 1 < Ideal.absNorm v.asIdeal := one_lt_absNorm_heightOne v
            exact hp (hEq ▸ Nat.minFac_prime hgt1.ne')
          rw [hempty, Finset.sum_empty]
          positivity
    _ = (Module.finrank ℤ (𝓞 K) : ℝ) * ∑ p ∈ Finset.Icc 1 N, (1 : ℝ) / (p : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ (Module.finrank ℤ (𝓞 K) : ℝ) * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := by
        gcongr
        exact summable_inv_sq.sum_le_tsum (Finset.Icc 1 N) (fun n _ => by positivity)

end ResidueFieldAndPlaces

section AbscissaBound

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

theorem abscissa_le_three_of_local_s3
    {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K)
    (hs3 : ∀ (v : HeightOneSpectrum (𝓞 K)) (N : ℕ),
      ∑ m ∈ Finset.Icc 1 N,
        (|((E.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)) m| : ℝ) /
          (m : ℝ) ^ 3 ≤
        Real.exp (2 / (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) : ℝ) ^ 2))
    (hprod_bd : ∀ (T : Finset (HeightOneSpectrum (𝓞 K))) (N : ℕ),
      ∑ n ∈ Finset.Icc 1 N,
        (|(∏ v ∈ T, (E.baseChange (v.adicCompletion K)).localEulerFactor
            (v.adicCompletionIntegers K)) n| : ℝ) / (n : ℝ) ^ 3 ≤
        ∏ v ∈ T, ∑ m ∈ Finset.Icc 1 N,
          (|((E.baseChange (v.adicCompletion K)).localEulerFactor
              (v.adicCompletionIntegers K)) m| : ℝ) / (m : ℝ) ^ 3)
    (hsupp : ∀ (v : HeightOneSpectrum (𝓞 K)) (m : ℕ),
      ((E.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)) m ≠ 0 →
        ∃ r : ℕ, m = (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))) ^ r)
    (hone : ∀ (v : HeightOneSpectrum (𝓞 K)),
      ((E.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)) 1 = 1) :
    LSeriesSummable (fun n ↦ (E.LFunction n : ℂ)) (3 : ℂ) := by
  classical
  let f : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℤ := fun v =>
    (E.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)
  have hf_supp : ∀ (v : HeightOneSpectrum (𝓞 K)) (m : ℕ),
      f v m ≠ 0 → ∃ r : ℕ, m = (Ideal.absNorm v.asIdeal) ^ r := by
    intro v m hm
    simpa [card_residueField_adicCompletionIntegers v] using hsupp v m hm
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
        exact hr ▸ Nat.le_self_pow hr0 _
  have hL_eq_prod : ∀ (N n : ℕ), n ∈ Finset.Icc 1 N →
      E.LFunction n = (∏ v ∈ (finite_heightOne_absNorm_le (K := K) N).toFinset, f v) n := by
    intro N n hn
    set S_N := (finite_heightOne_absNorm_le (K := K) N).toFinset
    have hn_le : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hev := ArithmeticFunction.tendsTo_eulerProduct_of_tendsTo f hf_tends n
    rw [Filter.eventually_atTop] at hev
    obtain ⟨s₀, hs₀⟩ := hev
    set s := s₀ ∪ S_N
    have hs_eq : (∏ v ∈ s, f v) n = E.LFunction n := hs₀ s Finset.subset_union_left
    rw [← hs_eq]
    have hsplit : ∏ v ∈ s, f v = (∏ v ∈ S_N, f v) * (∏ v ∈ s \ S_N, f v) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset Finset.subset_union_right]
    have hrest_one : ∀ v ∈ s \ S_N, ∀ m, m ∣ n → f v m = (1 : ArithmeticFunction ℤ) m := by
      intro v hv m hm
      have hv_gt : N < Ideal.absNorm v.asIdeal := by
        have h1 := (Finset.mem_sdiff.mp hv).2
        dsimp [S_N] at h1
        rw [Set.Finite.mem_toFinset] at h1
        exact Nat.lt_of_not_ge h1
      rcases eq_or_ne m 1 with rfl | hm1
      · simpa [f] using hone v
      · rw [ArithmeticFunction.one_apply_ne hm1]
        by_contra hne
        obtain ⟨r, hr⟩ := hf_supp v m hne
        have hr0 : r ≠ 0 := by
          rintro rfl
          simp at hr
          exact hm1 hr
        have hm_pos : 0 < n := (Finset.mem_Icc.mp hn).1
        have hm_le : m ≤ n := Nat.le_of_dvd hm_pos hm
        have hq_le : Ideal.absNorm v.asIdeal ≤ m := hr ▸ Nat.le_self_pow hr0 _
        omega
    rw [hsplit, ArithmeticFunction.mul_apply]
    have hterm : ∀ x ∈ n.divisorsAntidiagonal,
        (∏ v ∈ S_N, f v) x.1 * (∏ v ∈ s \ S_N, f v) x.2 =
        (∏ v ∈ S_N, f v) x.1 * (1 : ArithmeticFunction ℤ) x.2 := by
      intro x hx
      rw [Nat.mem_divisorsAntidiagonal] at hx
      have hx2 : x.2 ∣ n := ⟨x.1, by linarith [hx.1]⟩
      rw [finset_prod_eq_one_on_divisors (s \ S_N) f hrest_one x.2 hx2]
    rw [Finset.sum_congr rfl hterm, ← ArithmeticFunction.mul_apply, mul_one]
  set C : ℝ := Real.exp (2 * (Module.finrank ℤ (𝓞 K) : ℝ) * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2)
  have hsum_range : ∀ M : ℕ,
      ∑ n ∈ Finset.range M, ‖LSeries.term (fun n ↦ (E.LFunction n : ℂ)) (3 : ℂ) n‖ ≤ C := by
    intro M
    have hsub : ∑ n ∈ Finset.range M, ‖LSeries.term (fun n ↦ (E.LFunction n : ℂ)) (3 : ℂ) n‖ ≤
        ∑ n ∈ Finset.Icc 1 M, (|E.LFunction n| : ℝ) / (n : ℝ) ^ 3 := by
      have hsub_set : Finset.range M ⊆ insert 0 (Finset.Icc 1 M) := by
        intro n hn
        rw [Finset.mem_range] at hn
        rw [Finset.mem_insert, Finset.mem_Icc]
        omega
      calc ∑ n ∈ Finset.range M, ‖LSeries.term (fun n ↦ (E.LFunction n : ℂ)) (3 : ℂ) n‖
          ≤ ∑ n ∈ insert 0 (Finset.Icc 1 M),
              ‖LSeries.term (fun n ↦ (E.LFunction n : ℂ)) (3 : ℂ) n‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_set (fun _ _ _ => norm_nonneg _)
        _ = ∑ n ∈ Finset.Icc 1 M, ‖LSeries.term (fun n ↦ (E.LFunction n : ℂ)) (3 : ℂ) n‖ := by
            rw [Finset.sum_insert (by simp)]
            simp [LSeries.term_zero]
        _ = ∑ n ∈ Finset.Icc 1 M, (|E.LFunction n| : ℝ) / (n : ℝ) ^ 3 := by
            refine Finset.sum_congr rfl fun n hn => ?_
            have hn0 : n ≠ 0 := by
              have := (Finset.mem_Icc.mp hn).1
              omega
            rw [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_intCast,
              show (3 : ℂ) = ((3 : ℕ) : ℂ) from by norm_num, Complex.cpow_natCast, norm_pow,
              Complex.norm_natCast]
    set S_M := (finite_heightOne_absNorm_le (K := K) M).toFinset
    calc ∑ n ∈ Finset.range M, ‖LSeries.term (fun n ↦ (E.LFunction n : ℂ)) (3 : ℂ) n‖
        ≤ ∑ n ∈ Finset.Icc 1 M, (|E.LFunction n| : ℝ) / (n : ℝ) ^ 3 := hsub
      _ = ∑ n ∈ Finset.Icc 1 M, (|(∏ v ∈ S_M, f v) n| : ℝ) / (n : ℝ) ^ 3 := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [hL_eq_prod M n hn]
      _ ≤ ∏ v ∈ S_M, ∑ m ∈ Finset.Icc 1 M, (|f v m| : ℝ) / (m : ℝ) ^ 3 := hprod_bd S_M M
      _ ≤ ∏ v ∈ S_M, Real.exp (2 / (Ideal.absNorm v.asIdeal : ℝ) ^ 2) := by
          refine Finset.prod_le_prod (fun v _ => Finset.sum_nonneg fun m _ => by positivity)
            fun v _ => ?_
          simpa [card_residueField_adicCompletionIntegers v] using hs3 v M
      _ = Real.exp (∑ v ∈ S_M, 2 / (Ideal.absNorm v.asIdeal : ℝ) ^ 2) :=
          (Real.exp_sum S_M _).symm
      _ ≤ C := by
          apply Real.exp_le_exp.mpr
          have hmul : ∑ v ∈ S_M, 2 / (Ideal.absNorm v.asIdeal : ℝ) ^ 2 =
              2 * ∑ v ∈ S_M, (1 : ℝ) / (Ideal.absNorm v.asIdeal : ℝ) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => by ring
          rw [hmul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (sum_inv_absNorm_sq_le (K := K) M) (by norm_num)
  exact (summable_of_sum_range_le (fun _ => norm_nonneg _) hsum_range).of_norm

end AbscissaBound

end GlobalS3Conv


namespace LFuncS3

theorem summable_abs_LFunction_div_cube
    (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] :
    Summable (fun n : ℕ => |(E.LFunction n : ℝ)| / (n : ℝ) ^ 3) := by
  have hL : LSeriesSummable (fun n ↦ (E.LFunction n : ℂ)) (3 : ℂ) := by
    refine GlobalS3Conv.abscissa_le_three_of_local_s3 E ?_ ?_ ?_ ?_
    · intro v N
      have : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
        GlobalS3Conv.finite_residueField_adicCompletionIntegers v
      simpa only [Int.cast_abs] using
        LocalEulerS3.localEulerFactor_s3_sum_le (v.adicCompletionIntegers K)
          (E.baseChange (v.adicCompletion K)) N
    · intro T N
      simpa only [Int.cast_abs] using
        LocalEulerS3.sum_Icc_finset_prod_div_cube_le T
          (fun v => (E.baseChange (v.adicCompletion K)).localEulerFactor
            (v.adicCompletionIntegers K)) N
    · intro v m hm
      have hq_gt1 : 1 < Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
        rw [GlobalS3Conv.card_residueField_adicCompletionIntegers v]
        exact GlobalS3Conv.one_lt_absNorm_heightOne v
      by_contra h
      push Not at h
      apply hm
      rw [WeierstrassCurve.localEulerFactor, ArithmeticFunction.ofPowerSeries_apply hq_gt1]
      exact Function.extend_apply' _ _ _ (fun ⟨r, hr⟩ => h r hr.symm)
    · intro v
      rw [WeierstrassCurve.localEulerFactor, ArithmeticFunction.ofPowerSeries_apply_one,
        WeierstrassCurve.localPowerSeries]
      have hconst : ((E.baseChange (v.adicCompletion K)).localPolynomial
          (v.adicCompletionIntegers K) : PowerSeries ℤ).constantCoeff = 1 := by
        unfold WeierstrassCurve.localPolynomial
        split_ifs <;> simp
      have hmul := PowerSeries.mul_invOfUnit (R := ℤ)
        ((E.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K))
        (1 : ℤˣ) (by simpa using hconst)
      have hc := congrArg PowerSeries.constantCoeff hmul
      simp only [map_mul, hconst, one_mul, map_one] at hc
      exact hc
  have hnorm : Summable (fun n : ℕ => ‖LSeries.term (fun k ↦ (E.LFunction k : ℂ)) (3 : ℂ) n‖) :=
    hL.norm
  refine hnorm.congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_intCast,
      show (3 : ℂ) = ((3 : ℕ) : ℂ) from by norm_num, Complex.cpow_natCast, norm_pow,
      Complex.norm_natCast]

end LFuncS3

/-
# Multivariate Mellin–Bessel Overlap Kernel Bounds

For any `m : ℕ`, defines
  `W m t = ∫ u : Fin m → ℝ, exp (-(t * exp (-∑ i, u i) + ∑ i, exp (u i)))`,
proves:
1. Elementary power decay `0 ≤ W m t ≤ C(m, k) / t^k` for all `k ≥ 1, t > 0` via `x^k / k! ≤ e^x`.
2. Continuity of `W m` on `(0, ∞)` by dominated convergence.
3. For any `A : ℕ → ℝ` with `A 0 = 0` and `Summable (fun n => |A n| / n^3)`:
   - pointwise summability `∀ u, Summable (fun n => A n * W m (n * exp u))`,
   - pairwise overlap integrability `∀ b r, Integrable (fun u => T r.1 u * T r.2 (2*b - u))`,
   - joint double-summability `∀ b, Summable (fun r : ℕ × ℕ => ∫ u, ‖T r.1 u * T r.2 (2*b - u)‖)`.
-/

namespace OverlapKernel

open Real Set MeasureTheory Filter
open scoped Topology BigOperators

/-- Integrability of `u ↦ exp (σ * u - exp u)` on `ℝ` for `σ > 0`. -/
private lemma integrable_exp_sub_exp {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun u : ℝ => Real.exp (σ * u - Real.exp u)) volume := by
  have hcont : Continuous (fun u : ℝ => Real.exp (σ * u - Real.exp u)) := by fun_prop
  have hleft : IntegrableOn (fun u : ℝ => Real.exp (σ * u - Real.exp u)) (Iic 0) volume := by
    have h1 : IntegrableOn (fun u : ℝ => Real.exp (-σ * u)) (Ioi 0) volume :=
      exp_neg_integrableOn_Ioi 0 hσ
    rw [← integrable_indicator_iff measurableSet_Ioi] at h1
    have h2 := h1.comp_neg
    have hdom : IntegrableOn (fun u : ℝ => Real.exp (σ * u)) (Iic 0) volume := by
      rw [← integrable_indicator_iff measurableSet_Iic]
      refine h2.congr ?_
      have hne : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by
        rw [ae_iff]; simp [measure_singleton (0 : ℝ)]
      filter_upwards [hne] with u hu
      by_cases hle : u ≤ 0
      · have hpos : 0 < -u := by linarith [lt_of_le_of_ne hle hu]
        simp [Set.indicator, hpos, hle, mul_neg]
      · have hnpos : ¬(0 < -u) := by linarith
        simp [Set.indicator, hnpos, hle]
    refine hdom.mono' hcont.aestronglyMeasurable.restrict (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by linarith [Real.exp_pos u])
  have hright : IntegrableOn (fun u : ℝ => Real.exp (σ * u - Real.exp u)) (Ioi 0) volume := by
    let a : ℝ := σ + 1
    have ha : 0 < a := by linarith
    have hbound : ∀ u : ℝ, 0 < u → σ * u - Real.exp u ≤ (a * (Real.log a - 1) + a) + -(1 : ℝ) * u := by
      intro u _
      have h1 : (u - Real.log a) + 1 ≤ Real.exp (u - Real.log a) := Real.add_one_le_exp _
      rw [Real.exp_sub, Real.exp_log ha, le_div_iff₀ ha] at h1
      have : a * (u - Real.log a + 1) ≤ Real.exp u := by linarith
      dsimp only [a] at this ⊢
      linarith
    let C : ℝ := Real.exp (a * (Real.log a - 1) + a)
    have hdom : IntegrableOn (fun u : ℝ => C * Real.exp (-(1 : ℝ) * u)) (Ioi 0) volume :=
      (exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1)).const_mul C
    refine hdom.mono' hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h2 := Real.exp_le_exp.mpr (hbound u (Set.mem_Ioi.mp hu))
    simpa only [C, Real.exp_add] using h2
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hleft.union hright

/-- The 1D moment constant `I_k = ∫ u, exp (k * u - exp u)`. -/
private noncomputable def moment1D (k : ℕ) : ℝ :=
  ∫ u : ℝ, Real.exp ((k : ℝ) * u - Real.exp u)

private lemma moment1D_nonneg (k : ℕ) : 0 ≤ moment1D k :=
  integral_nonneg fun _ => (Real.exp_pos _).le

/-- Product-of-1D integrability on `Fin m → ℝ`. -/
private lemma integrable_prod_exp (m k : ℕ) (hk : 1 ≤ k) :
    Integrable (fun u : Fin m → ℝ => ∏ i : Fin m, Real.exp ((k : ℝ) * u i - Real.exp (u i))) volume := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  exact Integrable.fintype_prod (f := fun (_ : Fin m) (x : ℝ) => Real.exp ((k : ℝ) * x - Real.exp x))
    (fun _ => integrable_exp_sub_exp hk_pos)

/-- Product-of-1D integral equals `(moment1D k) ^ m`. -/
private lemma integral_prod_exp (m k : ℕ) :
    (∫ u : Fin m → ℝ, ∏ i : Fin m, Real.exp ((k : ℝ) * u i - Real.exp (u i))) =
      (moment1D k) ^ m := by
  change (∫ u : Fin m → ℝ, ∏ i : Fin m, Real.exp ((k : ℝ) * u i - Real.exp (u i))
    ∂Measure.pi (fun _ : Fin m => (volume : Measure ℝ))) = (moment1D k) ^ m
  rw [MeasureTheory.integral_fintype_prod_eq_pow
    (f := fun x : ℝ => Real.exp ((k : ℝ) * x - Real.exp x))]
  simp [moment1D]

/-- Pointwise domination of the multivariate Mellin–Bessel integrand by `(k! / t^k) * ∏ exp(k u_i - exp u_i)`. -/
private lemma integrand_le_pow (m k : ℕ) {t : ℝ} (ht : 0 < t) (u : Fin m → ℝ) :
    Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) ≤
      ((k.factorial : ℝ) / t ^ k) * ∏ i : Fin m, Real.exp ((k : ℝ) * u i - Real.exp (u i)) := by
  let x : ℝ := t * Real.exp (-(∑ i, u i))
  have hx : 0 < x := mul_pos ht (Real.exp_pos _)
  have hexp_bound : x ^ k / (k.factorial : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx.le k
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hinv : Real.exp (-x) ≤ (k.factorial : ℝ) / x ^ k := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos x) (div_pos hfac_pos (pow_pos hx k)),
      inv_div]
    exact hexp_bound
  have hprod_eq : ∏ i : Fin m, Real.exp ((k : ℝ) * u i - Real.exp (u i)) =
      Real.exp ((k : ℝ) * (∑ i, u i) - ∑ i, Real.exp (u i)) := by
    rw [← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hxpow : x ^ k = t ^ k * Real.exp (-((k : ℝ) * ∑ i, u i)) := by
    dsimp only [x]
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2; ring
  have hrew : Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) =
      Real.exp (-x) * Real.exp (-(∑ i, Real.exp (u i))) := by
    dsimp only [x]; rw [← Real.exp_add]; congr 1; ring
  rw [hrew, hprod_eq]
  calc Real.exp (-x) * Real.exp (-(∑ i, Real.exp (u i)))
      ≤ ((k.factorial : ℝ) / x ^ k) * Real.exp (-(∑ i, Real.exp (u i))) :=
        mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
    _ = ((k.factorial : ℝ) / t ^ k) * Real.exp ((k : ℝ) * (∑ i, u i) - ∑ i, Real.exp (u i)) := by
        rw [hxpow, Real.exp_sub, Real.exp_neg]
        field_simp [pow_ne_zero k ht.ne', (Real.exp_pos _).ne']
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Power decay bound on the multivariate Mellin–Bessel kernel `W_m(t)`. -/
private lemma W_le_pow (m k : ℕ) (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    (∫ u : Fin m → ℝ, Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))) ≤
      ((k.factorial : ℝ) * (moment1D k) ^ m) / t ^ k := by
  have hdom : Integrable
      (fun u : Fin m → ℝ =>
        ((k.factorial : ℝ) / t ^ k) * ∏ i : Fin m, Real.exp ((k : ℝ) * u i - Real.exp (u i))) volume :=
    (integrable_prod_exp m k hk).const_mul _
  have hint : Integrable
      (fun u : Fin m → ℝ => Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))) volume := by
    refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact integrand_le_pow m k ht u
  calc (∫ u : Fin m → ℝ, Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))))
      ≤ ∫ u : Fin m → ℝ, ((k.factorial : ℝ) / t ^ k) *
          ∏ i : Fin m, Real.exp ((k : ℝ) * u i - Real.exp (u i)) :=
        integral_mono hint hdom (integrand_le_pow m k ht)
    _ = ((k.factorial : ℝ) / t ^ k) * (moment1D k) ^ m := by
        rw [integral_const_mul, integral_prod_exp]
    _ = ((k.factorial : ℝ) * (moment1D k) ^ m) / t ^ k := by ring

/-- Continuity of `W_m` on `(0, ∞)` by dominated convergence. -/
private lemma continuousOn_W (m : ℕ) :
    ContinuousOn
      (fun t : ℝ => ∫ u : Fin m → ℝ, Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))))
      (Ioi (0 : ℝ)) := by
  intro t₀ ht₀
  have ht₀_pos : 0 < t₀ := Set.mem_Ioi.mp ht₀
  have hcont_at : ContinuousAt
      (fun t : ℝ => ∫ u : Fin m → ℝ, Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))) t₀ := by
    let δ : ℝ := t₀ / 2
    have hδ : 0 < δ := by positivity
    let bound : (Fin m → ℝ) → ℝ := fun u =>
      ((1 : ℝ) / δ) * ∏ i : Fin m, Real.exp (((1 : ℕ) : ℝ) * u i - Real.exp (u i))
    have hbound_int : Integrable bound volume := (integrable_prod_exp m 1 le_rfl).const_mul _
    refine continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
    · exact Filter.Eventually.of_forall fun t => by fun_prop
    · filter_upwards [eventually_gt_nhds (show δ < t₀ by dsimp only [δ]; linarith)] with t ht
      refine Filter.Eventually.of_forall fun u => ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have ht_pos : 0 < t := lt_trans hδ ht
      have h1 := integrand_le_pow m 1 ht_pos u
      simp only [Nat.factorial_one, Nat.cast_one, pow_one] at h1
      have hinv : (1 : ℝ) / t ≤ 1 / δ := one_div_le_one_div_of_le hδ ht.le
      have hprod_nn : 0 ≤ ∏ i : Fin m, Real.exp (((1 : ℕ) : ℝ) * u i - Real.exp (u i)) :=
        Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
      simpa only [bound, Nat.cast_one] using le_trans h1 (mul_le_mul_of_nonneg_right hinv (by simpa using hprod_nn))
    · exact Filter.Eventually.of_forall fun u => by fun_prop
  exact hcont_at.continuousWithinAt

/-- Integrability of `u ↦ exp (-u)` on `Ici b` with exact integral `exp (-b)`. -/
private lemma integrableOn_exp_neg_Ici (b : ℝ) :
    IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ici b) volume ∧
      (∫ u in Ici b, Real.exp (-u)) = Real.exp (-b) := by
  have hint_oi : IntegrableOn (fun u : ℝ => Real.exp (-(1 : ℝ) * u)) (Ioi b) volume :=
    exp_neg_integrableOn_Ioi b (by norm_num : (0 : ℝ) < 1)
  have hint : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ici b) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    simpa using hint_oi
  refine ⟨hint, ?_⟩
  rw [integral_Ici_eq_integral_Ioi]
  have hderiv : ∀ u ∈ Ici b, HasDerivAt (fun x => -Real.exp (-x)) (Real.exp (-u)) u := by
    intro u _
    have h1 := (hasDerivAt_id u).neg.exp.neg
    refine h1.congr_deriv ?_; simp only [Pi.neg_apply, id_eq]; ring
  have htend : Tendsto (fun x : ℝ => -Real.exp (-x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa using h1.neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (by rwa [← integrableOn_Ici_iff_integrableOn_Ioi]) htend
  linarith

/-- Integrability of `u ↦ exp u` on `Iio b` with exact integral `exp b`. -/
private lemma integrableOn_exp_Iio (b : ℝ) :
    IntegrableOn (fun u : ℝ => Real.exp u) (Iio b) volume ∧
      (∫ u in Iio b, Real.exp u) = Real.exp b := by
  have h1 := integrableOn_exp_neg_Ici (-b)
  have hint_ic : IntegrableOn (fun u : ℝ => Real.exp u) (Iic b) volume := by
    rw [← integrable_indicator_iff measurableSet_Iic]
    have hcomp := ((integrable_indicator_iff measurableSet_Ici).mpr h1.1).comp_neg
    refine hcomp.congr (Filter.Eventually.of_forall fun u => ?_)
    by_cases hu : u ≤ b
    · have : -b ≤ -u := by linarith
      simp [Set.indicator, hu, this]
    · have : ¬(-b ≤ -u) := by linarith
      simp [Set.indicator, hu, this]
  have hint : IntegrableOn (fun u : ℝ => Real.exp u) (Iio b) volume :=
    hint_ic.mono_set Iio_subset_Iic_self
  refine ⟨hint, ?_⟩
  rw [setIntegral_congr_set Iio_ae_eq_Iic]
  have hderiv : ∀ u ∈ Iic b, HasDerivAt Real.exp (Real.exp u) u := fun u _ => Real.hasDerivAt_exp u
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint_ic Real.tendsto_exp_atBot
  linarith

/-- Main analytic theorem for Mission #30: pointwise summability, pairwise overlap integrability,
and joint double-summability of the overlap integrals for any sequence `A` with `A 0 = 0` and
`Summable (fun n => |A n| / n^3)`. -/
theorem overlap_summable (m : ℕ) (A : ℕ → ℝ) (hA0 : A 0 = 0)
    (hA : Summable (fun n : ℕ => |A n| / (n : ℝ) ^ 3)) :
    let W := fun t : ℝ => ∫ u : Fin m → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let T := fun (n : ℕ) (u : ℝ) => A n * W (n * Real.exp u)
    (∀ u, Summable (fun n => T n u)) ∧ ∀ b : ℝ,
      (∀ r : ℕ × ℕ, Integrable (fun u => T r.1 u * T r.2 (2 * b - u))) ∧
      Summable (fun r : ℕ × ℕ => ∫ u, ‖T r.1 u * T r.2 (2 * b - u)‖) := by
  intro W T
  let C3 : ℝ := ((3 : ℕ).factorial : ℝ) * (moment1D 3) ^ m
  let C4 : ℝ := ((4 : ℕ).factorial : ℝ) * (moment1D 4) ^ m
  have hC3_nn : 0 ≤ C3 := mul_nonneg (by positivity) (pow_nonneg (moment1D_nonneg 3) m)
  have hC4_nn : 0 ≤ C4 := mul_nonneg (by positivity) (pow_nonneg (moment1D_nonneg 4) m)
  have hW_nn : ∀ t : ℝ, 0 ≤ W t := fun t => integral_nonneg fun _ => (Real.exp_pos _).le
  have hW3 : ∀ {t : ℝ}, 0 < t → W t ≤ C3 / t ^ 3 := fun ht => W_le_pow m 3 (by omega) ht
  have hW4 : ∀ {t : ℝ}, 0 < t → W t ≤ C4 / t ^ 4 := fun ht => W_le_pow m 4 (by omega) ht
  constructor
  · -- Part 1: Pointwise summability `∀ u, Summable (fun n => T n u)`
    intro u
    refine Summable.of_norm_bounded (g := fun n : ℕ => (C3 * Real.exp (-3 * u)) * (|A n| / (n : ℝ) ^ 3))
      (hA.mul_left _) fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [T, hA0]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have ht_pos : 0 < (n : ℝ) * Real.exp u := mul_pos hn_pos (Real.exp_pos u)
      dsimp only [T]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW_nn _)]
      have hbd := hW3 ht_pos
      have he3 : (Real.exp u) ^ 3 = (Real.exp (-3 * u))⁻¹ := by
        rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
      calc |A n| * W ((n : ℝ) * Real.exp u)
          ≤ |A n| * (C3 / ((n : ℝ) * Real.exp u) ^ 3) :=
            mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
        _ = (C3 * Real.exp (-3 * u)) * (|A n| / (n : ℝ) ^ 3) := by
            rw [mul_pow, he3]
            field_simp [pow_ne_zero 3 hn_pos.ne', (Real.exp_pos (-3 * u)).ne']
  · -- Part 2: Pairwise overlap integrability and joint double-summability
    intro b
    have hpair : ∀ r : ℕ × ℕ,
        Integrable (fun u => T r.1 u * T r.2 (2 * b - u)) volume ∧
        (∫ u, ‖T r.1 u * T r.2 (2 * b - u)‖) ≤
          (2 * C3 * C4 * Real.exp (-7 * b)) * ((|A r.1| / (r.1 : ℝ) ^ 3) * (|A r.2| / (r.2 : ℝ) ^ 3)) := by
      rintro ⟨n₁, n₂⟩
      rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
      · simp [T, hA0]
      rcases Nat.eq_zero_or_pos n₂ with rfl | hn₂
      · simp [T, hA0]
      have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast hn₁
      have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := by exact_mod_cast hn₂
      have hn₁_ge1 : (1 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn₁
      have hn₂_ge1 : (1 : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hn₂
      have hcont_f : Continuous (fun u : ℝ => T n₁ u * T n₂ (2 * b - u)) := by
        have h1 : Continuous (fun u : ℝ => W ((n₁ : ℝ) * Real.exp u)) :=
          (continuousOn_W m).comp_continuous (by fun_prop) fun u => mul_pos hn₁_pos (Real.exp_pos u)
        have h2 : Continuous (fun u : ℝ => W ((n₂ : ℝ) * Real.exp (2 * b - u))) :=
          (continuousOn_W m).comp_continuous (by fun_prop) fun u => mul_pos hn₂_pos (Real.exp_pos _)
        exact (continuous_const.mul h1).mul (continuous_const.mul h2)
      let P : ℝ := (|A n₁| / (n₁ : ℝ) ^ 3) * (|A n₂| / (n₂ : ℝ) ^ 3)
      have hP_nn : 0 ≤ P := by positivity
      -- Right side `u ∈ Ici b`: bound by `C3 * C4 * exp(-6*b) * P * exp(-u)`
      have hright_bd : ∀ u : ℝ,
          ‖T n₁ u * T n₂ (2 * b - u)‖ ≤
            (C3 * C4 * Real.exp (-6 * b) * P) * Real.exp (-u) := by
        intro u
        dsimp only [T, P]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hW_nn _), abs_of_nonneg (hW_nn _)]
        have h1 := hW4 (mul_pos hn₁_pos (Real.exp_pos u))
        have h2 := hW3 (mul_pos hn₂_pos (Real.exp_pos (2 * b - u)))
        have hmul : W ((n₁ : ℝ) * Real.exp u) * W ((n₂ : ℝ) * Real.exp (2 * b - u)) ≤
            (C4 / ((n₁ : ℝ) * Real.exp u) ^ 4) * (C3 / ((n₂ : ℝ) * Real.exp (2 * b - u)) ^ 3) :=
          mul_le_mul h1 h2 (hW_nn _) (div_nonneg hC4_nn (by positivity))
        have hpow_le : (1 : ℝ) / (n₁ : ℝ) ^ 4 ≤ 1 / (n₁ : ℝ) ^ 3 :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith [pow_nonneg hn₁_pos.le 3])
        have hexp_eq : ((Real.exp u) ^ 4 * (Real.exp (2 * b - u)) ^ 3)⁻¹ =
            Real.exp (-6 * b) * Real.exp (-u) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_neg, ← Real.exp_add]
          congr 1; ring
        calc |A n₁| * W ((n₁ : ℝ) * Real.exp u) * (|A n₂| * W ((n₂ : ℝ) * Real.exp (2 * b - u)))
            = (|A n₁| * |A n₂|) * (W ((n₁ : ℝ) * Real.exp u) * W ((n₂ : ℝ) * Real.exp (2 * b - u))) := by ring
          _ ≤ (|A n₁| * |A n₂|) *
                ((C4 / ((n₁ : ℝ) * Real.exp u) ^ 4) * (C3 / ((n₂ : ℝ) * Real.exp (2 * b - u)) ^ 3)) :=
              mul_le_mul_of_nonneg_left hmul (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = (C3 * C4 * Real.exp (-6 * b) * Real.exp (-u) * (|A n₁| * (|A n₂| / (n₂ : ℝ) ^ 3))) *
                (1 / (n₁ : ℝ) ^ 4) := by
              rw [mul_pow, mul_pow]
              have hinv_e : (1 : ℝ) / ((Real.exp u) ^ 4 * (Real.exp (2 * b - u)) ^ 3) =
                  Real.exp (-6 * b) * Real.exp (-u) := by
                rw [one_div]; exact hexp_eq
              calc (|A n₁| * |A n₂|) *
                    (C4 / ((n₁ : ℝ) ^ 4 * (Real.exp u) ^ 4) * (C3 / ((n₂ : ℝ) ^ 3 * (Real.exp (2 * b - u)) ^ 3)))
                  = (C3 * C4 * (|A n₁| * (|A n₂| / (n₂ : ℝ) ^ 3)) * (1 / (n₁ : ℝ) ^ 4)) *
                      (1 / ((Real.exp u) ^ 4 * (Real.exp (2 * b - u)) ^ 3)) := by ring
                _ = (C3 * C4 * Real.exp (-6 * b) * Real.exp (-u) * (|A n₁| * (|A n₂| / (n₂ : ℝ) ^ 3))) *
                      (1 / (n₁ : ℝ) ^ 4) := by rw [hinv_e]; ring
          _ ≤ (C3 * C4 * Real.exp (-6 * b) * Real.exp (-u) * (|A n₁| * (|A n₂| / (n₂ : ℝ) ^ 3))) *
                (1 / (n₁ : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ = (C3 * C4 * Real.exp (-6 * b) * ((|A n₁| / (n₁ : ℝ) ^ 3) * (|A n₂| / (n₂ : ℝ) ^ 3))) *
                Real.exp (-u) := by ring
      -- Left side `u ∈ Iio b`: bound by `C3 * C4 * exp(-8*b) * P * exp(u)`
      have hleft_bd : ∀ u : ℝ,
          ‖T n₁ u * T n₂ (2 * b - u)‖ ≤
            (C3 * C4 * Real.exp (-8 * b) * P) * Real.exp u := by
        intro u
        dsimp only [T, P]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hW_nn _), abs_of_nonneg (hW_nn _)]
        have h1 := hW3 (mul_pos hn₁_pos (Real.exp_pos u))
        have h2 := hW4 (mul_pos hn₂_pos (Real.exp_pos (2 * b - u)))
        have hmul : W ((n₁ : ℝ) * Real.exp u) * W ((n₂ : ℝ) * Real.exp (2 * b - u)) ≤
            (C3 / ((n₁ : ℝ) * Real.exp u) ^ 3) * (C4 / ((n₂ : ℝ) * Real.exp (2 * b - u)) ^ 4) :=
          mul_le_mul h1 h2 (hW_nn _) (div_nonneg hC3_nn (by positivity))
        have hpow_le : (1 : ℝ) / (n₂ : ℝ) ^ 4 ≤ 1 / (n₂ : ℝ) ^ 3 :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith [pow_nonneg hn₂_pos.le 3])
        have hexp_eq : ((Real.exp u) ^ 3 * (Real.exp (2 * b - u)) ^ 4)⁻¹ =
            Real.exp (-8 * b) * Real.exp u := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_neg, ← Real.exp_add]
          congr 1; ring
        calc |A n₁| * W ((n₁ : ℝ) * Real.exp u) * (|A n₂| * W ((n₂ : ℝ) * Real.exp (2 * b - u)))
            = (|A n₁| * |A n₂|) * (W ((n₁ : ℝ) * Real.exp u) * W ((n₂ : ℝ) * Real.exp (2 * b - u))) := by ring
          _ ≤ (|A n₁| * |A n₂|) *
                ((C3 / ((n₁ : ℝ) * Real.exp u) ^ 3) * (C4 / ((n₂ : ℝ) * Real.exp (2 * b - u)) ^ 4)) :=
              mul_le_mul_of_nonneg_left hmul (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = (C3 * C4 * Real.exp (-8 * b) * Real.exp u * ((|A n₁| / (n₁ : ℝ) ^ 3) * |A n₂|)) *
                (1 / (n₂ : ℝ) ^ 4) := by
              rw [mul_pow, mul_pow]
              have hinv_e : (1 : ℝ) / ((Real.exp u) ^ 3 * (Real.exp (2 * b - u)) ^ 4) =
                  Real.exp (-8 * b) * Real.exp u := by
                rw [one_div]; exact hexp_eq
              calc (|A n₁| * |A n₂|) *
                    (C3 / ((n₁ : ℝ) ^ 3 * (Real.exp u) ^ 3) * (C4 / ((n₂ : ℝ) ^ 4 * (Real.exp (2 * b - u)) ^ 4)))
                  = (C3 * C4 * ((|A n₁| / (n₁ : ℝ) ^ 3) * |A n₂|) * (1 / (n₂ : ℝ) ^ 4)) *
                      (1 / ((Real.exp u) ^ 3 * (Real.exp (2 * b - u)) ^ 4)) := by ring
                _ = (C3 * C4 * Real.exp (-8 * b) * Real.exp u * ((|A n₁| / (n₁ : ℝ) ^ 3) * |A n₂|)) *
                      (1 / (n₂ : ℝ) ^ 4) := by rw [hinv_e]; ring
          _ ≤ (C3 * C4 * Real.exp (-8 * b) * Real.exp u * ((|A n₁| / (n₁ : ℝ) ^ 3) * |A n₂|)) *
                (1 / (n₂ : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ = (C3 * C4 * Real.exp (-8 * b) * ((|A n₁| / (n₁ : ℝ) ^ 3) * (|A n₂| / (n₂ : ℝ) ^ 3))) *
                Real.exp u := by ring
      have hdom_r := integrableOn_exp_neg_Ici b
      have hdom_l := integrableOn_exp_Iio b
      have hint_r : IntegrableOn (fun u => T n₁ u * T n₂ (2 * b - u)) (Ici b) volume :=
        (hdom_r.1.const_mul _).mono' hcont_f.aestronglyMeasurable.restrict
          (Filter.Eventually.of_forall hright_bd)
      have hint_l : IntegrableOn (fun u => T n₁ u * T n₂ (2 * b - u)) (Iio b) volume :=
        (hdom_l.1.const_mul _).mono' hcont_f.aestronglyMeasurable.restrict
          (Filter.Eventually.of_forall hleft_bd)
      have hint_all : Integrable (fun u => T n₁ u * T n₂ (2 * b - u)) volume := by
        rw [← integrableOn_univ, ← Iio_union_Ici (a := b)]
        exact hint_l.union hint_r
      refine ⟨hint_all, ?_⟩
      have hsplit : (∫ u, ‖T n₁ u * T n₂ (2 * b - u)‖) =
          (∫ u in Iio b, ‖T n₁ u * T n₂ (2 * b - u)‖) +
            (∫ u in Ici b, ‖T n₁ u * T n₂ (2 * b - u)‖) := by
        rw [← setIntegral_univ, ← Iio_union_Ici (a := b),
          setIntegral_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici hint_l.norm hint_r.norm]
      rw [hsplit]
      have hl_int : (∫ u in Iio b, ‖T n₁ u * T n₂ (2 * b - u)‖) ≤
          C3 * C4 * Real.exp (-7 * b) * P := by
        calc (∫ u in Iio b, ‖T n₁ u * T n₂ (2 * b - u)‖)
            ≤ ∫ u in Iio b, (C3 * C4 * Real.exp (-8 * b) * P) * Real.exp u :=
              setIntegral_mono_on hint_l.norm (hdom_l.1.const_mul _) measurableSet_Iio
                fun u _ => hleft_bd u
          _ = (C3 * C4 * Real.exp (-8 * b) * P) * Real.exp b := by
              rw [integral_const_mul, hdom_l.2]
          _ = C3 * C4 * Real.exp (-7 * b) * P := by
              have : Real.exp (-8 * b) * Real.exp b = Real.exp (-7 * b) := by
                rw [← Real.exp_add]; congr 1; ring
              calc (C3 * C4 * Real.exp (-8 * b) * P) * Real.exp b
                  = C3 * C4 * (Real.exp (-8 * b) * Real.exp b) * P := by ring
                _ = C3 * C4 * Real.exp (-7 * b) * P := by rw [this]
      have hr_int : (∫ u in Ici b, ‖T n₁ u * T n₂ (2 * b - u)‖) ≤
          C3 * C4 * Real.exp (-7 * b) * P := by
        calc (∫ u in Ici b, ‖T n₁ u * T n₂ (2 * b - u)‖)
            ≤ ∫ u in Ici b, (C3 * C4 * Real.exp (-6 * b) * P) * Real.exp (-u) :=
              setIntegral_mono_on hint_r.norm (hdom_r.1.const_mul _) measurableSet_Ici
                fun u _ => hright_bd u
          _ = (C3 * C4 * Real.exp (-6 * b) * P) * Real.exp (-b) := by
              rw [integral_const_mul, hdom_r.2]
          _ = C3 * C4 * Real.exp (-7 * b) * P := by
              have : Real.exp (-6 * b) * Real.exp (-b) = Real.exp (-7 * b) := by
                rw [← Real.exp_add]; congr 1; ring
              calc (C3 * C4 * Real.exp (-6 * b) * P) * Real.exp (-b)
                  = C3 * C4 * (Real.exp (-6 * b) * Real.exp (-b)) * P := by ring
                _ = C3 * C4 * Real.exp (-7 * b) * P := by rw [this]
      dsimp only [P] at hl_int hr_int ⊢
      linarith
    refine ⟨fun r => (hpair r).1, ?_⟩
    have hprod_sum : Summable (fun r : ℕ × ℕ => (|A r.1| / (r.1 : ℝ) ^ 3) * (|A r.2| / (r.2 : ℝ) ^ 3)) :=
      Summable.mul_of_nonneg (f := fun n : ℕ => |A n| / (n : ℝ) ^ 3)
        (g := fun n : ℕ => |A n| / (n : ℝ) ^ 3) hA hA (fun _ => by positivity) (fun _ => by positivity)
    have hscaled : Summable (fun r : ℕ × ℕ =>
        (2 * C3 * C4 * Real.exp (-7 * b)) * ((|A r.1| / (r.1 : ℝ) ^ 3) * (|A r.2| / (r.2 : ℝ) ^ 3))) :=
      hprod_sum.mul_left (2 * C3 * C4 * Real.exp (-7 * b))
    exact Summable.of_nonneg_of_le (fun r => integral_nonneg fun _ => norm_nonneg _)
      (fun r => (hpair r).2) hscaled

end OverlapKernel


theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R3.H2 := by
  intro K _ _ _ E _
  exact OverlapKernel.overlap_summable (Module.finrank ℚ K - 1)
    (fun n ↦ (E.LFunction n : ℝ)) (by simp)
    (LFuncS3.summable_abs_LFunction_div_cube K E)
