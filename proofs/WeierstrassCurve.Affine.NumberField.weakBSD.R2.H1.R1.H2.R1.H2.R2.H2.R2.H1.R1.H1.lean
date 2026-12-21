import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2_H2_R2_H1_R1
import Mathlib

-- WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H2.R2.H2.R2.H1.R1.H1: projection of the merged proof proofs/WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H2.R2.H2.R2.H1.lean (its author is credited in its own text below).
-- H1 of reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H2.R2.H2.R2.H1.R1.lean is the parent statement with one extra hypothesis, so the parent proof applies.

/-!
# Real-Analyticity and Stirling Power-Series Expansion of the Elliptic Mellin-Theta Series

Proves `OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2_H2_R2.H1`:
for every number field `K` of degree `d ≥ 2`, every elliptic curve `E` over `K`, and every `c > 0`,
the complexified Mellin-theta series
`g c t = exp t * ∑' n, (E.LFunction n : ℂ) * W (c * n * exp t)`
is real-analytic on all of `ℝ`, and admits the convergent Stirling power-series expansion
`HasSum (fun m => A c m * (t : ℂ) ^ m) (g c t)` in a neighborhood of `0`.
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

/-
# Multivariable Mellin–Bessel Kernel Analysis

For `m ≥ 1` and `x > 0`, we analyze the integral kernel
`W m x = ∫ u : Fin m → ℝ, exp (-(x * exp (-(∑ i, u i)) + ∑ i, exp (u i)))`,
proving continuity on `(0, ∞)`, stretched-exponential decay `O(exp (-((m+1)/2) * x^(1/(m+1))))`,
summability of polynomial × stretched-exponential weights, and integrability of
`exp ((k + 1) * t - c * exp (t / d))` on `[0, ∞)`.
-/

namespace BesselKernel

open MeasureTheory Set Filter

/-- The `m`-dimensional log-gamma Mellin–Bessel kernel `W m x`. -/
noncomputable def W (m : ℕ) (x : ℝ) : ℝ :=
  ∫ u : Fin m → ℝ, Real.exp (-(x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))

/-- Elementary AM–GM lower bound via `1 + y ≤ exp y`:
`x * exp(-∑ u_i) + ∑ exp(u_i) ≥ (m + 1) * x ^ (1 / (m + 1))` for all `x > 0`. -/
lemma amgm_exp_bound {m : ℕ} {x : ℝ} (hx : 0 < x) (u : Fin m → ℝ) :
    ((m : ℝ) + 1) * x ^ (1 / ((m : ℝ) + 1)) ≤
      x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) := by
  set d : ℝ := (m : ℝ) + 1
  have hd_pos : 0 < d := by positivity
  set s : ℝ := Real.log x / d
  have hpow : x ^ (1 / d) = Real.exp s := by
    rw [Real.rpow_def_of_pos hx, mul_one_div]
  have hx_eq : x = Real.exp (d * s) := by
    rw [show d * s = Real.log x by simp only [s]; field_simp [ne_of_gt hd_pos], Real.exp_log hx]
  have h0 : 1 + ((m : ℝ) * s - ∑ i, u i) ≤ Real.exp ((m : ℝ) * s - ∑ i, u i) := by
    linarith [Real.add_one_le_exp ((m : ℝ) * s - ∑ i, u i)]
  have hi : ∀ i : Fin m, 1 + (u i - s) ≤ Real.exp (u i - s) := fun i => by
    linarith [Real.add_one_le_exp (u i - s)]
  have hsum :
      d ≤ Real.exp ((m : ℝ) * s - ∑ i, u i) + ∑ i : Fin m, Real.exp (u i - s) := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    linarith
  have hscale :
      Real.exp s * (Real.exp ((m : ℝ) * s - ∑ i, u i) + ∑ i : Fin m, Real.exp (u i - s)) =
      x * Real.exp (-(∑ i, u i)) + ∑ i : Fin m, Real.exp (u i) := by
    rw [mul_add, ← Real.exp_add, Finset.mul_sum]
    have hfirst : s + ((m : ℝ) * s - ∑ i, u i) = d * s + -(∑ i, u i) := by
      simp only [d]; ring
    rw [hfirst, Real.exp_add, ← hx_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hpow, ← hscale]
  calc d * Real.exp s = Real.exp s * d := mul_comm _ _
    _ ≤ Real.exp s * (Real.exp ((m : ℝ) * s - ∑ i, u i) + ∑ i : Fin m, Real.exp (u i - s)) :=
        mul_le_mul_of_nonneg_left hsum (le_of_lt (Real.exp_pos s))

/-- Linear `ℓ¹` lower bound:
`x₀ * exp(-∑ u_i) + ∑ exp(u_i) ≥ (min x₀ 1 / 2) * ∑ |u_i|` for all `x₀ > 0`. -/
lemma l1_exp_bound {m : ℕ} {x₀ : ℝ} (hx₀ : 0 < x₀) (u : Fin m → ℝ) :
    (min x₀ 1 / 2) * ∑ i, |u i| ≤
      x₀ * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) := by
  set β := min x₀ 1
  have hβ_pos : 0 < β := lt_min hx₀ zero_lt_one
  have hβ_x₀ : β ≤ x₀ := min_le_left x₀ 1
  have hβ_1 : β ≤ 1 := min_le_right x₀ 1
  let P : ℝ := ∑ i : Fin m, max (u i) 0
  let N : ℝ := ∑ i : Fin m, max (-(u i)) 0
  have hP_nonneg : 0 ≤ P := Finset.sum_nonneg fun i _ => le_max_right _ _
  have hN_nonneg : 0 ≤ N := Finset.sum_nonneg fun i _ => le_max_right _ _
  have hsum_abs : ∑ i : Fin m, |u i| = P + N := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total (u i) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add]
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero]
  have hsum_neg : -(∑ i : Fin m, u i) = N - P := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total (u i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), sub_zero]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), zero_sub]
  have hexp_ge_max : ∀ t : ℝ, max t 0 ≤ Real.exp t := fun t =>
    max_le (by linarith [Real.add_one_le_exp t]) (le_of_lt (Real.exp_pos t))
  have hP_le : P ≤ ∑ i : Fin m, Real.exp (u i) :=
    Finset.sum_le_sum fun i _ => hexp_ge_max (u i)
  have hNP_le : max (N - P) 0 ≤ Real.exp (-(∑ i, u i)) := by
    rw [hsum_neg]; exact hexp_ge_max (N - P)
  have hhalf : (P + N) / 2 ≤ max (N - P) 0 + P := by
    rcases le_total P N with h | h
    · rw [max_eq_left (sub_nonneg.mpr h)]; linarith
    · rw [max_eq_right (sub_nonpos.mpr h)]; linarith
  calc (β / 2) * ∑ i, |u i|
      = β * ((P + N) / 2) := by rw [hsum_abs]; ring
    _ ≤ β * (max (N - P) 0 + P) := mul_le_mul_of_nonneg_left hhalf (le_of_lt hβ_pos)
    _ = β * max (N - P) 0 + β * P := mul_add _ _ _
    _ ≤ x₀ * Real.exp (-(∑ i, u i)) + 1 * ∑ i, Real.exp (u i) := by
        apply add_le_add
        · exact mul_le_mul hβ_x₀ hNP_le (le_max_right _ _) (le_of_lt hx₀)
        · exact mul_le_mul hβ_1 hP_le hP_nonneg zero_le_one
    _ = x₀ * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) := by rw [one_mul]

/-- The 1D Laplace kernel `t ↦ exp (-γ * |t|)` is integrable on `ℝ` for `γ > 0`. -/
private lemma integrable_exp_neg_mul_abs {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun t : ℝ => Real.exp (-γ * |t|)) := by
  have hpos : IntegrableOn (fun t : ℝ => Real.exp (-γ * |t|)) (Ioi 0) := by
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-γ * t)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [mem_Ioi] at ht
    rw [abs_of_pos ht]
  have hneg : IntegrableOn (fun t : ℝ => Real.exp (-γ * |t|)) (Iic 0) := by
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (γ * t)) (Iic 0) :=
      integrableOn_exp_mul_Iic hγ 0
    refine h1.congr_fun (fun t ht => ?_) measurableSet_Iic
    simp only [mem_Iic] at ht
    rw [abs_of_nonpos ht]; ring_nf
  have hunion : IntegrableOn (fun t : ℝ => Real.exp (-γ * |t|)) (Iic 0 ∪ Ioi 0) :=
    hneg.union hpos
  have hall : (Iic (0 : ℝ) ∪ Ioi 0) = univ := Iic_union_Ioi
  rwa [hall, integrableOn_univ] at hunion

/-- Product of 1D Laplace kernels is integrable on `Fin m → ℝ`. -/
lemma integrable_prod_exp_neg_mul_abs (m : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun u : Fin m → ℝ => Real.exp (-γ * ∑ i, |u i|)) := by
  have heq : (fun u : Fin m → ℝ => Real.exp (-γ * ∑ i, |u i|)) =
      (fun u : Fin m → ℝ => ∏ i : Fin m, Real.exp (-γ * |u i|)) := by
    ext u
    rw [Finset.mul_sum, Real.exp_sum]
  rw [heq]
  exact Integrable.fintype_prod (f := fun (_ : Fin m) (t : ℝ) => Real.exp (-γ * |t|))
    fun _ => integrable_exp_neg_mul_abs hγ

/-- Continuity of `W m` on `(0, ∞)`. -/
theorem continuousOn_W (m : ℕ) (_hm : 1 ≤ m) : ContinuousOn (W m) (Ioi 0) := by
  intro x hx
  simp only [mem_Ioi] at hx
  set x₀ := x / 2
  have hx₀ : 0 < x₀ := half_pos hx
  set γ := min x₀ 1 / 2
  have hγ : 0 < γ := half_pos (lt_min hx₀ zero_lt_one)
  have hcont_at : ContinuousAt (W m) x := by
    refine continuousAt_of_dominated
      (F := fun x' (u : Fin m → ℝ) =>
        Real.exp (-(x' * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))))
      (bound := fun u : Fin m → ℝ => Real.exp (-γ * ∑ i, |u i|)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun x' =>
        (by fun_prop : Continuous fun u : Fin m → ℝ =>
          Real.exp (-(x' * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))).aestronglyMeasurable
    · filter_upwards [Ioi_mem_nhds (half_lt_self hx)] with x' hx'
      refine Eventually.of_forall fun u => ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      have h1 : x₀ * Real.exp (-(∑ i, u i)) ≤ x' * Real.exp (-(∑ i, u i)) :=
        mul_le_mul_of_nonneg_right (le_of_lt hx') (le_of_lt (Real.exp_pos _))
      have h2 := l1_exp_bound hx₀ u
      simp only [γ]
      linarith
    · exact integrable_prod_exp_neg_mul_abs m hγ
    · refine Eventually.of_forall fun u => ?_
      exact (by fun_prop : Continuous fun x' : ℝ =>
        Real.exp (-(x' * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))).continuousAt
  exact hcont_at.continuousWithinAt

/-- Stretched-exponential decay of `W m x` for all `x ≥ x₀ > 0`. -/
theorem W_bound (m : ℕ) (_hm : 1 ≤ m) (x₀ : ℝ) (hx₀ : 0 < x₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x₀ ≤ x →
      |W m x| ≤ C * Real.exp (-(((m : ℝ) + 1) / 2) * x ^ (1 / ((m : ℝ) + 1))) := by
  set γ := min x₀ 1 / 4
  have hγ : 0 < γ := by positivity
  set C := ∫ u : Fin m → ℝ, Real.exp (-γ * ∑ i, |u i|)
  have hC_nonneg : 0 ≤ C := integral_nonneg fun u => le_of_lt (Real.exp_pos _)
  refine ⟨C, hC_nonneg, fun x hx => ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le hx₀ hx
  have hW_nonneg : 0 ≤ W m x := integral_nonneg fun u => le_of_lt (Real.exp_pos _)
  rw [abs_of_nonneg hW_nonneg]
  have hint_bound : Integrable (fun u : Fin m → ℝ =>
      Real.exp (-(((m : ℝ) + 1) / 2) * x ^ (1 / ((m : ℝ) + 1))) *
        Real.exp (-γ * ∑ i, |u i|)) :=
    (integrable_prod_exp_neg_mul_abs m hγ).const_mul _
  have hpt : ∀ u : Fin m → ℝ,
      Real.exp (-(x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) ≤
      Real.exp (-(((m : ℝ) + 1) / 2) * x ^ (1 / ((m : ℝ) + 1))) *
        Real.exp (-γ * ∑ i, |u i|) := fun u => by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 := amgm_exp_bound hx_pos u
    have h2 := l1_exp_bound hx₀ u
    have h3 : x₀ * Real.exp (-(∑ i, u i)) ≤ x * Real.exp (-(∑ i, u i)) :=
      mul_le_mul_of_nonneg_right hx (le_of_lt (Real.exp_pos _))
    have hγeq : γ = (min x₀ 1 / 2) / 2 := by simp only [γ]; ring
    rw [hγeq]
    linarith
  have hint_W : Integrable (fun u : Fin m → ℝ =>
      Real.exp (-(x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))) := by
    refine hint_bound.mono' ?_ (Eventually.of_forall fun u => ?_)
    · exact (by fun_prop : Continuous fun u : Fin m → ℝ =>
        Real.exp (-(x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt u
  calc W m x
      ≤ ∫ u : Fin m → ℝ,
          Real.exp (-(((m : ℝ) + 1) / 2) * x ^ (1 / ((m : ℝ) + 1))) *
            Real.exp (-γ * ∑ i, |u i|) := integral_mono hint_W hint_bound hpt
    _ = Real.exp (-(((m : ℝ) + 1) / 2) * x ^ (1 / ((m : ℝ) + 1))) * C := integral_const_mul _ _
    _ = C * Real.exp (-(((m : ℝ) + 1) / 2) * x ^ (1 / ((m : ℝ) + 1))) := mul_comm _ _

/-- Summability of polynomial × stretched-exponential weights `n^3 * exp(-c * n^(1/d))`. -/
theorem summable_poly_stretched_exp (d : ℕ) (hd : 1 ≤ d) (c : ℝ) (hc : 0 < c) :
    Summable (fun n : ℕ => ((n : ℝ) ^ 3) * Real.exp (-c * (n : ℝ) ^ (1 / (d : ℝ)))) := by
  let M : ℝ := ((5 * d).factorial : ℝ) / c ^ (5 * d)
  have hsum_inv : Summable (fun n : ℕ => M * (1 / ((n : ℝ) ^ 2))) := by
    have h2 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) := by
      simp only [one_div]
      exact Real.summable_nat_pow_inv.mpr (by omega : 1 < 2)
    exact h2.mul_left M
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hsum_inv
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    set y : ℝ := c * (n : ℝ) ^ (1 / (d : ℝ))
    have hy_nonneg : 0 ≤ y := by positivity
    have hexp_ge : y ^ (5 * d) / ((5 * d).factorial : ℝ) ≤ Real.exp y :=
      Real.pow_div_factorial_le_exp y hy_nonneg (5 * d)
    have hy_pow : y ^ (5 * d) = c ^ (5 * d) * (n : ℝ) ^ 5 := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / (d : ℝ))),
        ← Real.rpow_mul (le_of_lt hn_pos)]
      have hexp : (1 : ℝ) / (d : ℝ) * ((5 * d : ℕ) : ℝ) = (5 : ℕ) := by
        push_cast
        have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hd0]
      rw [hexp, Real.rpow_natCast]
    have hfac_pos : (0 : ℝ) < ((5 * d).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (5 * d)
    have hcn_pos : (0 : ℝ) < c ^ (5 * d) * (n : ℝ) ^ 5 := by positivity
    have hbound : Real.exp (-y) ≤ ((5 * d).factorial : ℝ) / (c ^ (5 * d) * (n : ℝ) ^ 5) := by
      rw [Real.exp_neg, inv_eq_one_div]
      rw [div_le_div_iff₀ (Real.exp_pos y) hcn_pos, one_mul]
      rw [hy_pow] at hexp_ge
      have := mul_le_mul_of_nonneg_left hexp_ge (le_of_lt hfac_pos)
      rw [mul_div_cancel₀ _ (ne_of_gt hfac_pos)] at this
      linarith
    calc ((n : ℝ) ^ 3) * Real.exp (-c * (n : ℝ) ^ (1 / (d : ℝ)))
        = ((n : ℝ) ^ 3) * Real.exp (-y) := by simp only [y, neg_mul]
      _ ≤ ((n : ℝ) ^ 3) * (((5 * d).factorial : ℝ) / (c ^ (5 * d) * (n : ℝ) ^ 5)) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = M * (1 / ((n : ℝ) ^ 2)) := by
          simp only [M]
          field_simp [ne_of_gt hn_pos, ne_of_gt hc]


end BesselKernel

namespace HolomorphicBesselStirling

open MeasureTheory Set Filter Topology

/-- Complexified `m`-dimensional Bessel-type kernel `Wℂ m w`. -/
noncomputable def Wℂ (m : ℕ) (w : ℂ) : ℂ :=
  ∫ u : Fin m → ℝ,
    Complex.exp (-(w * (Real.exp (-(∑ i, u i)) : ℂ) + ((∑ i, Real.exp (u i) : ℝ) : ℂ)))

lemma Wℂ_ofReal (m : ℕ) (x : ℝ) : Wℂ m (x : ℂ) = (BesselKernel.W m x : ℂ) := by
  unfold Wℂ BesselKernel.W
  have h1 : (∫ u : Fin m → ℝ,
      Complex.exp (-(↑x * ↑(Real.exp (-(∑ i, u i))) + ((∑ i, Real.exp (u i) : ℝ) : ℂ)))) =
      ∫ u : Fin m → ℝ, ((Real.exp (-(x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) : ℝ) : ℂ) := by
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  rw [h1]
  simpa only [RCLike.ofReal_eq_complex_ofReal] using
    (integral_ofReal (𝕜 := ℂ) (f := fun u : Fin m → ℝ =>
      Real.exp (-(x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))))

lemma norm_Wℂ_integrand (m : ℕ) (w : ℂ) (u : Fin m → ℝ) :
    ‖Complex.exp (-(w * (Real.exp (-(∑ i, u i)) : ℂ) + ((∑ i, Real.exp (u i) : ℝ) : ℂ)))‖ =
      Real.exp (-(w.re * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, -Complex.ofReal_exp]

lemma norm_Wℂ_le_W_re (m : ℕ) (w : ℂ) :
    ‖Wℂ m w‖ ≤ BesselKernel.W m w.re := by
  calc ‖Wℂ m w‖
      ≤ ∫ u : Fin m → ℝ,
          ‖Complex.exp (-(w * (Real.exp (-(∑ i, u i)) : ℂ) + ((∑ i, Real.exp (u i) : ℝ) : ℂ)))‖ :=
        norm_integral_le_integral_norm _
    _ = BesselKernel.W m w.re := by
        unfold BesselKernel.W
        refine integral_congr_ae (Eventually.of_forall fun u => norm_Wℂ_integrand m w u)

lemma Wℂ_bound (m : ℕ) (hm : 1 ≤ m) (x₀ : ℝ) (hx₀ : 0 < x₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, x₀ ≤ w.re →
      ‖Wℂ m w‖ ≤ C * Real.exp (-(((m : ℝ) + 1) / 2) * (w.re) ^ (1 / ((m : ℝ) + 1))) := by
  obtain ⟨C, hC0, hC⟩ := BesselKernel.W_bound m hm x₀ hx₀
  refine ⟨C, hC0, fun w hw => ?_⟩
  have h1 := norm_Wℂ_le_W_re m w
  have h2 := hC w.re hw
  have hW0 : 0 ≤ BesselKernel.W m w.re := integral_nonneg fun u => le_of_lt (Real.exp_pos _)
  rw [abs_of_nonneg hW0] at h2
  exact le_trans h1 h2

private lemma mul_exp_neg_mul_le_inv {δ a : ℝ} (hδ : 0 < δ) (_ha : 0 ≤ a) :
    a * Real.exp (-(δ * a)) ≤ 1 / δ := by
  have h1 : δ * a ≤ Real.exp (δ * a) := by linarith [Real.add_one_le_exp (δ * a)]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hδ]
  linarith

lemma integrable_Wℂ_integrand (m : ℕ) {w : ℂ} (hw : 0 < w.re) :
    Integrable (fun u : Fin m → ℝ =>
      Complex.exp (-(w * (Real.exp (-(∑ i, u i)) : ℂ) + ((∑ i, Real.exp (u i) : ℝ) : ℂ)))) := by
  set γ := min w.re 1 / 2
  have hγ : 0 < γ := half_pos (lt_min hw zero_lt_one)
  refine (BesselKernel.integrable_prod_exp_neg_mul_abs m hγ).mono' ?_ (Eventually.of_forall fun u => ?_)
  · exact (by fun_prop : Continuous fun u : Fin m → ℝ =>
      Complex.exp (-(w * (Real.exp (-(∑ i, u i)) : ℂ) + ((∑ i, Real.exp (u i) : ℝ) : ℂ)))).aestronglyMeasurable
  · rw [norm_Wℂ_integrand]
    apply Real.exp_le_exp.mpr
    have h := BesselKernel.l1_exp_bound hw u
    simp only [γ]
    linarith

/-- `Wℂ m` is holomorphic on the open right half-plane `{w : ℂ | 0 < w.re}`. -/
theorem differentiableOn_Wℂ (m : ℕ) :
    DifferentiableOn ℂ (Wℂ m) {w : ℂ | 0 < w.re} := by
  intro w₀ hw₀
  change 0 < w₀.re at hw₀
  set r := w₀.re / 2
  have hr : 0 < r := half_pos hw₀
  set γ := min (r / 2) 1 / 2
  have hγ : 0 < γ := half_pos (lt_min (half_pos hr) zero_lt_one)
  let F : ℂ → (Fin m → ℝ) → ℂ := fun w u =>
    Complex.exp (-(w * (Real.exp (-(∑ i, u i)) : ℂ) + ((∑ i, Real.exp (u i) : ℝ) : ℂ)))
  let F' : ℂ → (Fin m → ℝ) → ℂ := fun w u =>
    -((Real.exp (-(∑ i, u i)) : ℝ) : ℂ) * F w u
  have hderiv : HasDerivAt (Wℂ m) (∫ u : Fin m → ℝ, F' w₀ u) w₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
      (s := Metric.ball w₀ r) (F := F) (F' := F')
      (bound := fun u : Fin m → ℝ => (2 / r) * Real.exp (-γ * ∑ i, |u i|))
      (Metric.ball_mem_nhds w₀ hr) ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Eventually.of_forall fun w =>
        (by fun_prop : Continuous fun u : Fin m → ℝ => F w u).aestronglyMeasurable
    · exact integrable_Wℂ_integrand m hw₀
    · exact (by fun_prop : Continuous fun u : Fin m → ℝ => F' w₀ u).aestronglyMeasurable
    · refine Eventually.of_forall fun u w hw => ?_
      have hre : r ≤ w.re := by
        have hdist : ‖w - w₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have h1 : |w.re - w₀.re| ≤ ‖w - w₀‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - w₀)
        have h2 := (abs_le.mp (le_trans h1 (le_of_lt hdist))).1
        simp only [r] at h2 ⊢
        linarith
      dsimp only [F', F]
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        norm_Wℂ_integrand]
      set a := Real.exp (-(∑ i, u i))
      have ha_pos : 0 < a := Real.exp_pos _
      have hsplit : Real.exp (-(w.re * a + ∑ i, Real.exp (u i))) ≤
          Real.exp (-(r / 2 * a)) * Real.exp (-((r / 2) * a + ∑ i, Real.exp (u i))) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith
      have h1 : a * Real.exp (-(r / 2 * a)) ≤ 2 / r := by
        have := mul_exp_neg_mul_le_inv (half_pos hr) (le_of_lt ha_pos)
        rwa [one_div_div] at this
      have h2 : Real.exp (-((r / 2) * a + ∑ i, Real.exp (u i))) ≤ Real.exp (-γ * ∑ i, |u i|) := by
        apply Real.exp_le_exp.mpr
        have hl := BesselKernel.l1_exp_bound (half_pos hr) u
        simp only [γ]
        linarith
      calc a * Real.exp (-(w.re * a + ∑ i, Real.exp (u i)))
          ≤ a * (Real.exp (-(r / 2 * a)) * Real.exp (-((r / 2) * a + ∑ i, Real.exp (u i)))) :=
            mul_le_mul_of_nonneg_left hsplit (le_of_lt ha_pos)
        _ = (a * Real.exp (-(r / 2 * a))) * Real.exp (-((r / 2) * a + ∑ i, Real.exp (u i))) := by ring
        _ ≤ (2 / r) * Real.exp (-γ * ∑ i, |u i|) :=
            mul_le_mul h1 h2 (le_of_lt (Real.exp_pos _)) (by positivity)
    · exact (BesselKernel.integrable_prod_exp_neg_mul_abs m hγ).const_mul (2 / r)
    · refine Eventually.of_forall fun u w _ => ?_
      dsimp only [F, F']
      have hlin : HasDerivAt
          (fun w : ℂ => -(w * (Real.exp (-(∑ i, u i)) : ℂ) + ((∑ i, Real.exp (u i) : ℝ) : ℂ)))
          (-((Real.exp (-(∑ i, u i)) : ℝ) : ℂ)) w := by
        have h1 : HasDerivAt (fun w : ℂ => w * (Real.exp (-(∑ i, u i)) : ℂ))
            (1 * (Real.exp (-(∑ i, u i)) : ℂ)) w := (hasDerivAt_id w).mul_const _
        have h2 := (h1.add_const ((∑ i, Real.exp (u i) : ℝ) : ℂ)).fun_neg
        simpa only [one_mul] using h2
      simpa [mul_comm] using hlin.cexp
  exact hderiv.differentiableAt.differentiableWithinAt

/-- Complexified Mellin-theta function `G m a c z = exp z * ∑' n, a n * Wℂ m (c * n * exp z)`. -/
noncomputable def G (m : ℕ) (a : ℕ → ℝ) (c : ℝ) (z : ℂ) : ℂ :=
  Complex.exp z * ∑' n : ℕ, (a n : ℂ) * Wℂ m ((c * (n : ℝ) : ℂ) * Complex.exp z)

lemma G_ofReal (m : ℕ) (a : ℕ → ℝ) (c t : ℝ) :
    G m a c (t : ℂ) = (Real.exp t : ℂ) * ∑' n : ℕ, (a n : ℂ) * (BesselKernel.W m (c * (n : ℝ) * Real.exp t) : ℂ) := by
  unfold G
  rw [← Complex.ofReal_exp]
  congr 1
  refine tsum_congr fun n => ?_
  have harg : (c * (n : ℝ) : ℂ) * (Real.exp t : ℂ) = ((c * (n : ℝ) * Real.exp t : ℝ) : ℂ) := by
    push_cast; ring
  rw [harg, Wℂ_ofReal]

/-- Real-analyticity on `ℝ` of `g c t = exp t * ∑' n, a n * W (c * n * exp t)`. -/
theorem analyticAt_real_of_bounds
    {d : ℕ} (hd : 2 ≤ d)
    (a : ℕ → ℝ) (ha0 : a 0 = 0)
    (ha_bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |a n| ≤ B * (n : ℝ) ^ 3)
    {c : ℝ} (hc : 0 < c) :
    ∀ t : ℝ, AnalyticAt ℝ
      (fun t : ℝ => (Real.exp t : ℂ) *
        ∑' n : ℕ, (a n : ℂ) * (BesselKernel.W (d - 1) (c * (n : ℝ) * Real.exp t) : ℂ)) t := by
  obtain ⟨B, hB0, hB⟩ := ha_bd
  set m := d - 1
  have hm : 1 ≤ m := by omega
  have hmd : (m : ℝ) + 1 = (d : ℝ) := by
    have : m + 1 = d := Nat.sub_add_cancel (by omega)
    exact_mod_cast this
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hinv_d_pos : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr hd_pos
  have hcos_pos : 0 < Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]
    positivity
  intro t
  let U : Set ℂ := {z : ℂ | t - 1 < z.re ∧ |z.im| < Real.pi / 4}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have ht_mem : (t : ℂ) ∈ U := by
    simp only [U, Set.mem_ofPred_eq, Complex.ofReal_re, Complex.ofReal_im, abs_zero]
    exact ⟨by linarith, by positivity⟩
  set e₀ := Real.exp (t - 1) * Real.cos (Real.pi / 4)
  have he₀ : 0 < e₀ := mul_pos (Real.exp_pos _) hcos_pos
  have hcexp_re : ∀ z ∈ U, e₀ ≤ (Complex.exp z).re := by
    intro z hz
    rw [Complex.exp_re]
    have hre_le : Real.exp (t - 1) ≤ Real.exp z.re := Real.exp_le_exp.mpr (le_of_lt hz.1)
    have hcos_le : Real.cos (Real.pi / 4) ≤ Real.cos z.im := by
      rw [← Real.cos_abs z.im]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) (le_of_lt hz.2)
    exact mul_le_mul hre_le hcos_le (le_of_lt hcos_pos) (le_of_lt (Real.exp_pos _))
  set x₀ := c * e₀
  have hx₀ : 0 < x₀ := mul_pos hc he₀
  obtain ⟨C, hC0, hC⟩ := Wℂ_bound m hm x₀ hx₀
  set c₀ := ((d : ℝ) / 2) * x₀ ^ (1 / (d : ℝ))
  have hc₀ : 0 < c₀ := mul_pos (by positivity) (Real.rpow_pos_of_pos hx₀ _)
  let u : ℕ → ℝ := fun n => (B * C) * (((n : ℝ) ^ 3) * Real.exp (-c₀ * (n : ℝ) ^ (1 / (d : ℝ))))
  have hu : Summable u := (BesselKernel.summable_poly_stretched_exp d (by omega) c₀ hc₀).mul_left (B * C)
  have htsum_diff : DifferentiableOn ℂ
      (fun z : ℂ => ∑' n : ℕ, (a n : ℂ) * Wℂ m ((c * (n : ℝ) : ℂ) * Complex.exp z)) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu (fun n => ?_) hU_open (fun n z hz => ?_)
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [ha0, Complex.ofReal_zero, zero_mul]
        exact differentiableOn_const 0
      · refine (differentiableOn_const _).mul ((differentiableOn_Wℂ m).comp ?_ ?_)
        · exact ((differentiableOn_const _).mul Complex.differentiable_exp.differentiableOn)
        · intro z hz
          change 0 < ((c * (n : ℝ) : ℂ) * Complex.exp z).re
          have hre_eq : ((c * (n : ℝ) : ℂ) * Complex.exp z).re = c * (n : ℝ) * (Complex.exp z).re := by
            have : (c * (n : ℝ) : ℂ) = ((c * (n : ℝ) : ℝ) : ℂ) := by push_cast; rfl
            rw [this, Complex.re_ofReal_mul]
          rw [hre_eq]
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          have := lt_of_lt_of_le he₀ (hcexp_re z hz)
          positivity
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [ha0, u]
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hre_eq : ((c * (n : ℝ) : ℂ) * Complex.exp z).re = c * (n : ℝ) * (Complex.exp z).re := by
          have : (c * (n : ℝ) : ℂ) = ((c * (n : ℝ) : ℝ) : ℂ) := by push_cast; rfl
          rw [this, Complex.re_ofReal_mul]
        have hre_ge : x₀ * (n : ℝ) ≤ ((c * (n : ℝ) : ℂ) * Complex.exp z).re := by
          rw [hre_eq]
          have hcn_nn : 0 ≤ c * (n : ℝ) := by positivity
          have := mul_le_mul_of_nonneg_left (hcexp_re z hz) hcn_nn
          dsimp only [x₀]
          linarith
        have hre_ge_x₀ : x₀ ≤ ((c * (n : ℝ) : ℂ) * Complex.exp z).re := by nlinarith
        have hW_le := hC ((c * (n : ℝ) : ℂ) * Complex.exp z) hre_ge_x₀
        rw [hmd] at hW_le
        have hrpow : x₀ ^ (1 / (d : ℝ)) * (n : ℝ) ^ (1 / (d : ℝ)) ≤
            (((c * (n : ℝ) : ℂ) * Complex.exp z).re) ^ (1 / (d : ℝ)) := by
          rw [← Real.mul_rpow (le_of_lt hx₀) (by positivity)]
          exact Real.rpow_le_rpow (by positivity) hre_ge hinv_d_pos.le
        have hexp_le : Real.exp (-((d : ℝ) / 2) * (((c * (n : ℝ) : ℂ) * Complex.exp z).re) ^ (1 / (d : ℝ))) ≤
            Real.exp (-c₀ * (n : ℝ) ^ (1 / (d : ℝ))) := by
          apply Real.exp_le_exp.mpr
          dsimp only [c₀]
          nlinarith
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |a n| * ‖Wℂ m ((c * (n : ℝ) : ℂ) * Complex.exp z)‖
            ≤ (B * (n : ℝ) ^ 3) * (C * Real.exp (-((d : ℝ) / 2) *
                (((c * (n : ℝ) : ℂ) * Complex.exp z).re) ^ (1 / (d : ℝ)))) :=
              mul_le_mul (hB n) hW_le (norm_nonneg _) (by positivity)
          _ ≤ (B * (n : ℝ) ^ 3) * (C * Real.exp (-c₀ * (n : ℝ) ^ (1 / (d : ℝ)))) := by gcongr
          _ = u n := by dsimp only [u]; ring
  have hG_diff : DifferentiableOn ℂ (G m a c) U :=
    Complex.differentiable_exp.differentiableOn.mul htsum_diff
  have hG_an : AnalyticAt ℂ (G m a c) (t : ℂ) := hG_diff.analyticAt (hU_open.mem_nhds ht_mem)
  have hreal_an : AnalyticAt ℝ (fun s : ℝ => G m a c (s : ℂ)) t :=
    (hG_an.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt t)
  have heq : (fun s : ℝ => G m a c (s : ℂ)) =
      (fun s : ℝ => (Real.exp s : ℂ) *
        ∑' n : ℕ, (a n : ℂ) * (BesselKernel.W m (c * (n : ℝ) * Real.exp s) : ℂ)) := by
    ext s
    exact G_ofReal m a c s
  rwa [heq] at hreal_an

/- ### Stirling Derivatives and 1D Power-Series Expansion of `exp z * exp (α * exp z)` -/

/-- Exact `k`-th complex derivative of `z ↦ exp z * exp (α * exp z)` via Stirling numbers of the
second kind. -/
lemma iteratedDeriv_exp_mul_exp_exp (α : ℂ) :
    ∀ (k : ℕ) (z : ℂ),
      iteratedDeriv k (fun w : ℂ => Complex.exp w * Complex.exp (α * Complex.exp w)) z =
        Complex.exp (α * Complex.exp z) *
          ∑ j ∈ Finset.range (k + 1),
            (Nat.stirlingSecond (k + 1) (j + 1) : ℂ) * α ^ j * (Complex.exp z) ^ (j + 1)
  | 0, z => by
      simp [Nat.stirlingSecond, mul_comm]
  | k + 1, z => by
      rw [iteratedDeriv_succ]
      have hfn : iteratedDeriv k (fun w : ℂ => Complex.exp w * Complex.exp (α * Complex.exp w)) =
          fun w : ℂ => Complex.exp (α * Complex.exp w) *
            ∑ j ∈ Finset.range (k + 1),
              (Nat.stirlingSecond (k + 1) (j + 1) : ℂ) * α ^ j * (Complex.exp w) ^ (j + 1) := by
        ext w
        exact iteratedDeriv_exp_mul_exp_exp α k w
      rw [hfn]
      have hd1 : HasDerivAt (fun w : ℂ => Complex.exp (α * Complex.exp w))
          (Complex.exp (α * Complex.exp z) * (α * Complex.exp z)) z := by
        have h := ((Complex.hasDerivAt_exp z).const_mul α).cexp
        simpa [mul_comm] using h
      have hd2 : HasDerivAt
          (fun w : ℂ => ∑ j ∈ Finset.range (k + 1),
            (Nat.stirlingSecond (k + 1) (j + 1) : ℂ) * α ^ j * (Complex.exp w) ^ (j + 1))
          (∑ j ∈ Finset.range (k + 1),
            (Nat.stirlingSecond (k + 1) (j + 1) : ℂ) * α ^ j *
              (((j + 1 : ℕ) : ℂ) * (Complex.exp z) ^ (j + 1))) z := by
        refine HasDerivAt.fun_sum fun j _ => ?_
        have hp : HasDerivAt (fun w : ℂ => (Complex.exp w) ^ (j + 1))
            (((j + 1 : ℕ) : ℂ) * (Complex.exp z) ^ (j + 1)) z := by
          have h := (Complex.hasDerivAt_exp z).fun_pow (j + 1)
          have heq : ((j + 1 : ℕ) : ℂ) * Complex.exp z ^ (j + 1 - 1) * Complex.exp z =
              ((j + 1 : ℕ) : ℂ) * Complex.exp z ^ (j + 1) := by
            rw [Nat.add_sub_cancel, pow_succ, mul_assoc]
          rwa [heq] at h
        exact hp.const_mul _
      rw [(hd1.fun_mul hd2).deriv]
      have hfactor :
          Complex.exp (α * Complex.exp z) * (α * Complex.exp z) *
              (∑ j ∈ Finset.range (k + 1),
                (Nat.stirlingSecond (k + 1) (j + 1) : ℂ) * α ^ j * (Complex.exp z) ^ (j + 1)) +
            Complex.exp (α * Complex.exp z) *
              (∑ j ∈ Finset.range (k + 1),
                (Nat.stirlingSecond (k + 1) (j + 1) : ℂ) * α ^ j *
                  (((j + 1 : ℕ) : ℂ) * (Complex.exp z) ^ (j + 1))) =
          Complex.exp (α * Complex.exp z) *
            ((∑ j ∈ Finset.range (k + 1),
                (Nat.stirlingSecond (k + 1) (j + 1) : ℂ) * α ^ (j + 1) * (Complex.exp z) ^ (j + 2)) +
              (∑ j ∈ Finset.range (k + 1),
                (((j + 1 : ℕ) : ℂ) * (Nat.stirlingSecond (k + 1) (j + 1) : ℂ)) *
                  α ^ j * (Complex.exp z) ^ (j + 1))) := by
        rw [mul_assoc, ← mul_add]
        congr 1
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        · refine Finset.sum_congr rfl fun j _ => ?_
          ring
      rw [hfactor]
      congr 1
      -- Combine the two sums using `Nat.stirlingSecond_succ_succ`
      have hsplit_rhs :
          ∑ j ∈ Finset.range (k + 2),
            (Nat.stirlingSecond (k + 2) (j + 1) : ℂ) * α ^ j * (Complex.exp z) ^ (j + 1) =
          (∑ j ∈ Finset.range (k + 2),
              (((j + 1 : ℕ) : ℂ) * (Nat.stirlingSecond (k + 1) (j + 1) : ℂ)) *
                α ^ j * (Complex.exp z) ^ (j + 1)) +
          (∑ j ∈ Finset.range (k + 2),
              (Nat.stirlingSecond (k + 1) j : ℂ) * α ^ j * (Complex.exp z) ^ (j + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hs : (Nat.stirlingSecond (k + 2) (j + 1) : ℂ) =
            ((j + 1 : ℕ) : ℂ) * (Nat.stirlingSecond (k + 1) (j + 1) : ℂ) +
              (Nat.stirlingSecond (k + 1) j : ℂ) := by
          exact_mod_cast Nat.stirlingSecond_succ_succ (k + 1) j
        rw [hs]; ring
      rw [hsplit_rhs, add_comm]
      congr 1
      · symm
        rw [Finset.sum_range_succ]
        have hzero : Nat.stirlingSecond (k + 1) (k + 2) = 0 :=
          Nat.stirlingSecond_eq_zero_of_lt (by omega)
        simp [hzero]
      · symm
        rw [Finset.sum_range_succ']
        simp

/-- Global Stirling Taylor series for `w ↦ exp w * exp (α * exp w)` on all of `ℂ`. -/
lemma hasSum_stirling_cexp (α w : ℂ) :
    HasSum
      (fun k : ℕ =>
        (Complex.exp α *
          ∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond (k + 1) (j + 1) : ℂ) * α ^ j) /
            (k.factorial : ℂ) * w ^ k)
      (Complex.exp w * Complex.exp (α * Complex.exp w)) := by
  let f : ℂ → ℂ := fun z => Complex.exp z * Complex.exp (α * Complex.exp z)
  have hf_diff : Differentiable ℂ f :=
    Complex.differentiable_exp.mul (Complex.differentiable_exp.const_mul α).cexp
  have hps : HasFPowerSeriesOnBall f (cauchyPowerSeries f 0 (1 : NNReal)) 0 ⊤ :=
    hf_diff.hasFPowerSeriesOnBall 0 one_pos
  have hsum := hps.hasSum (y := w) (by simp)
  rw [zero_add] at hsum
  refine hsum.congr_fun fun k => ?_
  have hfac := hps.factorial_smul w k
  have hiter : (iteratedFDeriv ℂ k f 0) (fun _ => w) = w ^ k * iteratedDeriv k f 0 := by
    have hsmul : (fun _ : Fin k => w) = fun _ : Fin k => w • (1 : ℂ) := by
      ext _; simp
    rw [hsmul, (iteratedFDeriv ℂ k f 0).map_smul_univ]
    simp [Finset.prod_const, iteratedDeriv_eq_iteratedFDeriv]
  rw [hiter, iteratedDeriv_exp_mul_exp_exp α k 0] at hfac
  simp only [Complex.exp_zero, mul_one, one_pow, nsmul_eq_mul] at hfac
  have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  apply mul_left_cancel₀ hk_ne
  rw [hfac]
  field_simp [hk_ne]

/-- Exact real-valued positive majorant sum for the Stirling Taylor series (`α = y ≥ 0`, `w = |t|`). -/
lemma hasSum_stirling_majorant (y t : ℝ) :
    HasSum
      (fun k : ℕ =>
        (Real.exp (-y) *
          ∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond (k + 1) (j + 1) : ℝ) * y ^ j) /
            (k.factorial : ℝ) * |t| ^ k)
      (Real.exp |t| * Real.exp (-y * (2 - Real.exp |t|))) := by
  have hℂ := hasSum_stirling_cexp (y : ℂ) ((|t| : ℝ) : ℂ)
  have hℝ := hℂ.map Complex.reCLM Complex.reCLM.continuous
  have hscaled := hℝ.mul_left (Real.exp (-2 * y))
  have hrhs : Real.exp (-2 * y) *
      Complex.reCLM (Complex.exp ((|t| : ℝ) : ℂ) * Complex.exp ((y : ℂ) * Complex.exp ((|t| : ℝ) : ℂ))) =
      Real.exp |t| * Real.exp (-y * (2 - Real.exp |t|)) := by
    have h1 : Complex.exp ((|t| : ℝ) : ℂ) * Complex.exp ((y : ℂ) * Complex.exp ((|t| : ℝ) : ℂ)) =
        ((Real.exp |t| * Real.exp (y * Real.exp |t|) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    rw [h1, Complex.reCLM_apply, Complex.ofReal_re]
    calc Real.exp (-2 * y) * (Real.exp |t| * Real.exp (y * Real.exp |t|))
        = Real.exp |t| * (Real.exp (-2 * y) * Real.exp (y * Real.exp |t|)) := by ring
      _ = Real.exp |t| * Real.exp (-2 * y + y * Real.exp |t|) := by rw [← Real.exp_add]
      _ = Real.exp |t| * Real.exp (-y * (2 - Real.exp |t|)) := by congr 2; ring
  rw [hrhs] at hscaled
  refine hscaled.congr_fun fun k => ?_
  have hterm :
      (Complex.exp (y : ℂ) *
        ∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond (k + 1) (j + 1) : ℂ) * (y : ℂ) ^ j) /
          (k.factorial : ℂ) * ((|t| : ℝ) : ℂ) ^ k =
      (((Real.exp y *
        ∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond (k + 1) (j + 1) : ℝ) * y ^ j) /
          (k.factorial : ℝ) * |t| ^ k : ℝ) : ℂ) := by
    push_cast [← Complex.ofReal_exp]; rfl
  rw [Function.comp_apply, hterm, Complex.reCLM_apply, Complex.ofReal_re]
  have hexp : Real.exp (-2 * y) * Real.exp y = Real.exp (-y) := by
    rw [← Real.exp_add]; congr 1; ring
  symm
  calc Real.exp (-2 * y) *
        ((Real.exp y *
          ∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond (k + 1) (j + 1) : ℝ) * y ^ j) /
            (k.factorial : ℝ) * |t| ^ k)
      = ((Real.exp (-2 * y) * Real.exp y) *
          ∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond (k + 1) (j + 1) : ℝ) * y ^ j) /
            (k.factorial : ℝ) * |t| ^ k := by ring
    _ = (Real.exp (-y) *
          ∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond (k + 1) (j + 1) : ℝ) * y ^ j) /
            (k.factorial : ℝ) * |t| ^ k := by rw [hexp]

private lemma exp_quarter_le_three_halves : Real.exp (1 / 4 : ℝ) ≤ 3 / 2 := by
  have hpow : (Real.exp (1 / 4 : ℝ)) ^ (4 : ℕ) < (3 / 2 : ℝ) ^ (4 : ℕ) := by
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  by_contra h
  push Not at h
  have hge : (3 / 2 : ℝ) ^ (4 : ℕ) ≤ (Real.exp (1 / 4 : ℝ)) ^ (4 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) (le_of_lt h) 4
  linarith

/-- Convergent Stirling power-series expansion of `g c t` for `|t| < 1 / 4`. -/
theorem hasSum_stirling_series_of_bounds
    {d : ℕ} (hd : 2 ≤ d)
    (a : ℕ → ℝ) (ha0 : a 0 = 0)
    (ha_bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |a n| ≤ B * (n : ℝ) ^ 3)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ t : ℝ in 𝓝 0,
      HasSum
        (fun k : ℕ =>
          (∑' n : ℕ, (a n : ℂ) *
            ((∫ u : Fin (d - 1) → ℝ,
              let y := c * (n : ℝ) * Real.exp (-(∑ i, u i))
              Real.exp (-(y + ∑ i, Real.exp (u i))) *
                (∑ j ∈ Finset.range (k + 1),
                  (Nat.stirlingSecond (k + 1) (j + 1) : ℝ) * (-y) ^ j)) : ℂ) /
              (k.factorial : ℂ)) * (t : ℂ) ^ k)
        ((Real.exp t : ℂ) *
          ∑' n : ℕ, (a n : ℂ) * (BesselKernel.W (d - 1) (c * (n : ℝ) * Real.exp t) : ℂ)) := by
  obtain ⟨B, hB0, hB⟩ := ha_bd
  set m := d - 1
  have hm : 1 ≤ m := by omega
  have hmd : (m : ℝ) + 1 = (d : ℝ) := by
    have : m + 1 = d := Nat.sub_add_cancel (by omega)
    exact_mod_cast this
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hinv_d_pos : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr hd_pos
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with t ht
  have ht_abs : |t| < 1 / 4 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
  have hexp_t_le : Real.exp |t| ≤ 3 / 2 :=
    le_trans (Real.exp_le_exp.mpr (le_of_lt ht_abs)) exp_quarter_le_three_halves
  -- Per-(n, k) kernel integral term (already multiplied by t^k / k! and a n)
  let F : ℕ → ℕ → (Fin m → ℝ) → ℂ := fun n k u =>
    let y := c * (n : ℝ) * Real.exp (-(∑ i, u i))
    ((Real.exp (-(y + ∑ i, Real.exp (u i))) *
      (∑ j ∈ Finset.range (k + 1),
        (Nat.stirlingSecond (k + 1) (j + 1) : ℝ) * (-y) ^ j)) : ℂ) /
      (k.factorial : ℂ) * (t : ℂ) ^ k
  let M : ℕ → ℕ → (Fin m → ℝ) → ℝ := fun n k u =>
    let y := c * (n : ℝ) * Real.exp (-(∑ i, u i))
    Real.exp (-(∑ i, Real.exp (u i))) *
      ((Real.exp (-y) *
        (∑ j ∈ Finset.range (k + 1),
          (Nat.stirlingSecond (k + 1) (j + 1) : ℝ) * y ^ j)) /
        (k.factorial : ℝ) * |t| ^ k)
  have hM_nonneg : ∀ n k u, 0 ≤ M n k u := fun n k u => by
    dsimp only [M]
    have hy0 : 0 ≤ c * (n : ℝ) * Real.exp (-(∑ i, u i)) := by positivity
    have hsum0 : 0 ≤ ∑ j ∈ Finset.range (k + 1),
        (Nat.stirlingSecond (k + 1) (j + 1) : ℝ) * (c * (n : ℝ) * Real.exp (-(∑ i, u i))) ^ j :=
      Finset.sum_nonneg fun j _ => by positivity
    positivity
  have hnorm_F_le : ∀ n k u, ‖F n k u‖ ≤ M n k u := fun n k u => by
    dsimp only [F, M]
    set y := c * (n : ℝ) * Real.exp (-(∑ i, u i))
    have hy0 : 0 ≤ y := by positivity
    rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hexp_split : Real.exp (-(y + ∑ i, Real.exp (u i))) =
        Real.exp (-(∑ i, Real.exp (u i))) * Real.exp (-y) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsum_abs : |∑ j ∈ Finset.range (k + 1),
          (Nat.stirlingSecond (k + 1) (j + 1) : ℝ) * (-y) ^ j| ≤
        ∑ j ∈ Finset.range (k + 1),
          (Nat.stirlingSecond (k + 1) (j + 1) : ℝ) * y ^ j := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg hy0, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [hexp_split]
    calc Real.exp (-(∑ i, Real.exp (u i))) * Real.exp (-y) *
            |∑ j ∈ Finset.range (k + 1),
              (Nat.stirlingSecond (k + 1) (j + 1) : ℝ) * (-y) ^ j| /
            (k.factorial : ℝ) * |t| ^ k
        ≤ Real.exp (-(∑ i, Real.exp (u i))) * Real.exp (-y) *
            (∑ j ∈ Finset.range (k + 1),
              (Nat.stirlingSecond (k + 1) (j + 1) : ℝ) * y ^ j) /
            (k.factorial : ℝ) * |t| ^ k := by gcongr
      _ = Real.exp (-(∑ i, Real.exp (u i))) *
            ((Real.exp (-y) *
              ∑ j ∈ Finset.range (k + 1),
                (Nat.stirlingSecond (k + 1) (j + 1) : ℝ) * y ^ j) /
              (k.factorial : ℝ) * |t| ^ k) := by ring
  -- For each n ≥ 1, the majorant series sums pointwise to ≤ 2 * W-integrand at (c/2)*n
  have hM_tsum_le : ∀ (n : ℕ) (u : Fin m → ℝ),
      ∑' k : ℕ, M n k u ≤
        2 * Real.exp (-((c / 2 * (n : ℝ)) * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) := by
    intro n u
    set y := c * (n : ℝ) * Real.exp (-(∑ i, u i))
    have hy0 : 0 ≤ y := by positivity
    have hsum := (hasSum_stirling_majorant y t).mul_left (Real.exp (-(∑ i, Real.exp (u i))))
    rw [hsum.tsum_eq]
    have h1 : Real.exp |t| ≤ 2 := by linarith
    have h2 : Real.exp (-y * (2 - Real.exp |t|)) ≤ Real.exp (-(1 / 2 * y)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have h3 : Real.exp (-(∑ i, Real.exp (u i))) * Real.exp (-(1 / 2 * y)) =
        Real.exp (-((c / 2 * (n : ℝ)) * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [y]
      ring
    calc Real.exp (-(∑ i, Real.exp (u i))) * (Real.exp |t| * Real.exp (-y * (2 - Real.exp |t|)))
        = Real.exp |t| * (Real.exp (-(∑ i, Real.exp (u i))) * Real.exp (-y * (2 - Real.exp |t|))) := by ring
      _ ≤ 2 * (Real.exp (-(∑ i, Real.exp (u i))) * Real.exp (-(1 / 2 * y))) := by gcongr
      _ = 2 * Real.exp (-((c / 2 * (n : ℝ)) * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) := by rw [h3]
  -- Integrability of the dominant kernel at (c/2)*n for n ≥ 1
  have hdom_int : ∀ n : ℕ, 1 ≤ n →
      Integrable (fun u : Fin m → ℝ =>
        2 * Real.exp (-((c / 2 * (n : ℝ)) * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))) := by
    intro n hn
    have hcn : 0 < c / 2 * (n : ℝ) := by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      positivity
    set γ := min (c / 2 * (n : ℝ)) 1 / 2
    have hγ : 0 < γ := half_pos (lt_min hcn zero_lt_one)
    refine ((BesselKernel.integrable_prod_exp_neg_mul_abs m hγ).const_mul 2).mono' ?_
      (Eventually.of_forall fun u => ?_)
    · exact (by fun_prop : Continuous fun u : Fin m → ℝ =>
        2 * Real.exp (-((c / 2 * (n : ℝ)) * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      gcongr
      have hl := BesselKernel.l1_exp_bound hcn u
      simp only [γ]
      linarith
  -- For each n ≥ 1, swap `∫ u` and `∑' k` and bound `∑' k, ‖∫ u, F n k u‖`
  have hswap_n : ∀ n : ℕ, 1 ≤ n →
      (∑' k : ℕ, ∫ u : Fin m → ℝ, F n k u) =
        (Real.exp t : ℂ) * (BesselKernel.W m (c * (n : ℝ) * Real.exp t) : ℂ) ∧
      Summable (fun k : ℕ => ‖∫ u : Fin m → ℝ, F n k u‖) ∧
      (∑' k : ℕ, ‖∫ u : Fin m → ℝ, F n k u‖) ≤ 2 * BesselKernel.W m (c / 2 * (n : ℝ)) := by
    intro n hn
    have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F n k) volume := fun k =>
      (by fun_prop : Continuous fun u : Fin m → ℝ => F n k u).aestronglyMeasurable
    have hM_meas : ∀ k : ℕ, Measurable (fun u : Fin m → ℝ => ENNReal.ofReal (M n k u)) := fun k =>
      ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun u : Fin m → ℝ => M n k u).measurable
    have hdom_lt_top :
        ∫⁻ u : Fin m → ℝ,
          ENNReal.ofReal (2 * Real.exp (-((c / 2 * (n : ℝ)) * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))) ≠ ⊤ := by
      have h := (hdom_int n hn).hasFiniteIntegral
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun u => by positivity)] at h
      exact h.ne
    have htonelli :
        (∑' k : ℕ, ∫⁻ u : Fin m → ℝ, ‖F n k u‖ₑ) ≤
          ∫⁻ u : Fin m → ℝ,
            ENNReal.ofReal (2 * Real.exp (-((c / 2 * (n : ℝ)) * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))) := by
      calc (∑' k : ℕ, ∫⁻ u : Fin m → ℝ, ‖F n k u‖ₑ)
          ≤ ∑' k : ℕ, ∫⁻ u : Fin m → ℝ, ENNReal.ofReal (M n k u) := by
            refine ENNReal.tsum_le_tsum fun k => lintegral_mono fun u => ?_
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hnorm_F_le n k u)
        _ = ∫⁻ u : Fin m → ℝ, ∑' k : ℕ, ENNReal.ofReal (M n k u) :=
            (lintegral_tsum (fun k => (hM_meas k).aemeasurable)).symm
        _ ≤ ∫⁻ u : Fin m → ℝ,
              ENNReal.ofReal (2 * Real.exp (-((c / 2 * (n : ℝ)) * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))) := by
            refine lintegral_mono fun u => ?_
            have hsumm_M : Summable (fun k => M n k u) :=
              ((hasSum_stirling_majorant (c * (n : ℝ) * Real.exp (-(∑ i, u i))) t).mul_left
                (Real.exp (-(∑ i, Real.exp (u i))))).summable
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => hM_nonneg n k u) hsumm_M]
            exact ENNReal.ofReal_le_ofReal (hM_tsum_le n u)
    have hne_top : (∑' k : ℕ, ∫⁻ u : Fin m → ℝ, ‖F n k u‖ₑ) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt htonelli hdom_lt_top.lt_top)
    have hint_eq : (∑' k : ℕ, ∫ u : Fin m → ℝ, F n k u) =
        ∫ u : Fin m → ℝ, ∑' k : ℕ, F n k u :=
      (MeasureTheory.integral_tsum hF_meas hne_top).symm
    have hpt_sum : ∀ u : Fin m → ℝ,
        (∑' k : ℕ, F n k u) =
          (Real.exp t : ℂ) *
            ((Real.exp (-((c * (n : ℝ) * Real.exp t) * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) : ℝ) : ℂ) := by
      intro u
      set y := c * (n : ℝ) * Real.exp (-(∑ i, u i))
      have hℂ := (hasSum_stirling_cexp (-(y : ℂ)) (t : ℂ)).mul_left
        ((Real.exp (-(∑ i, Real.exp (u i))) : ℝ) : ℂ)
      have hterm_eq : ∀ k : ℕ,
          F n k u =
          ((Real.exp (-(∑ i, Real.exp (u i))) : ℝ) : ℂ) *
            ((Complex.exp (-(y : ℂ)) *
              ∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond (k + 1) (j + 1) : ℂ) * (-(y : ℂ)) ^ j) /
                (k.factorial : ℂ) * (t : ℂ) ^ k) := by
        intro k
        dsimp only [F]
        have h1 : ((Real.exp (-(∑ i, Real.exp (u i))) : ℝ) : ℂ) * Complex.exp (-(y : ℂ)) =
            ((Real.exp (-(y + ∑ i, Real.exp (u i))) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add]
          congr 2; ring
        have h2 : ∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond (k + 1) (j + 1) : ℂ) * (-(y : ℂ)) ^ j =
            ((∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond (k + 1) (j + 1) : ℝ) * (-y) ^ j : ℝ) : ℂ) := by
          push_cast; rfl
        rw [h2]
        calc ((Real.exp (-(y + ∑ i, Real.exp (u i))) : ℝ) : ℂ) *
              ((∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond (k + 1) (j + 1) : ℝ) * (-y) ^ j : ℝ) : ℂ) /
                (k.factorial : ℂ) * (t : ℂ) ^ k
            = (((Real.exp (-(∑ i, Real.exp (u i))) : ℝ) : ℂ) * Complex.exp (-(y : ℂ))) *
              ((∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond (k + 1) (j + 1) : ℝ) * (-y) ^ j : ℝ) : ℂ) /
                (k.factorial : ℂ) * (t : ℂ) ^ k := by rw [h1]
          _ = ((Real.exp (-(∑ i, Real.exp (u i))) : ℝ) : ℂ) *
              (Complex.exp (-(y : ℂ)) *
                ((∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond (k + 1) (j + 1) : ℝ) * (-y) ^ j : ℝ) : ℂ) /
                  (k.factorial : ℂ) * (t : ℂ) ^ k) := by ring
      have hsum_F := hℂ.congr_fun hterm_eq
      rw [hsum_F.tsum_eq]
      rw [← Complex.ofReal_exp]
      have harg : (-(y : ℂ)) * (Real.exp t : ℂ) = (((-y * Real.exp t : ℝ)) : ℂ) := by
        push_cast; ring
      rw [harg, ← Complex.ofReal_exp]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      calc Real.exp (-(∑ i, Real.exp (u i))) * (Real.exp t * Real.exp (-y * Real.exp t))
          = Real.exp t * (Real.exp (-y * Real.exp t) * Real.exp (-(∑ i, Real.exp (u i)))) := by ring
        _ = Real.exp t * Real.exp (-y * Real.exp t + -(∑ i, Real.exp (u i))) := by rw [← Real.exp_add]
        _ = Real.exp t * Real.exp (-((c * (n : ℝ) * Real.exp t) * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) := by
            congr 2; dsimp only [y]; ring
    have hsum_val : (∑' k : ℕ, ∫ u : Fin m → ℝ, F n k u) =
        (Real.exp t : ℂ) * (BesselKernel.W m (c * (n : ℝ) * Real.exp t) : ℂ) := by
      rw [hint_eq]
      have : (∫ u : Fin m → ℝ, ∑' k : ℕ, F n k u) =
          ∫ u : Fin m → ℝ, (Real.exp t : ℂ) *
            ((Real.exp (-((c * (n : ℝ) * Real.exp t) * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) : ℝ) : ℂ) :=
        integral_congr_ae (Eventually.of_forall hpt_sum)
      rw [this, integral_const_mul]
      congr 1
      unfold BesselKernel.W
      exact integral_ofReal (𝕜 := ℂ)
    have hnorm_enn_le :
        (∑' k : ℕ, ENNReal.ofReal ‖∫ u : Fin m → ℝ, F n k u‖) ≤
          ENNReal.ofReal (2 * BesselKernel.W m (c / 2 * (n : ℝ))) := by
      calc (∑' k : ℕ, ENNReal.ofReal ‖∫ u : Fin m → ℝ, F n k u‖)
          ≤ ∑' k : ℕ, ∫⁻ u : Fin m → ℝ, ‖F n k u‖ₑ := by
            refine ENNReal.tsum_le_tsum fun k => ?_
            rw [ofReal_norm]
            exact enorm_integral_le_lintegral_enorm _
        _ ≤ ∫⁻ u : Fin m → ℝ,
              ENNReal.ofReal (2 * Real.exp (-((c / 2 * (n : ℝ)) * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))) :=
            htonelli
        _ = ENNReal.ofReal (∫ u : Fin m → ℝ,
              2 * Real.exp (-((c / 2 * (n : ℝ)) * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))) :=
            (ofReal_integral_eq_lintegral_ofReal (hdom_int n hn) (Eventually.of_forall fun _ => by positivity)).symm
        _ = ENNReal.ofReal (2 * BesselKernel.W m (c / 2 * (n : ℝ))) := by
            rw [integral_const_mul]; rfl
    have hnorm_summ : Summable (fun k : ℕ => ‖∫ u : Fin m → ℝ, F n k u‖) := by
      have h := ENNReal.summable_toReal (ne_of_lt (lt_of_le_of_lt hnorm_enn_le ENNReal.ofReal_lt_top))
      simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using h
    have hnorm_tsum : (∑' k : ℕ, ‖∫ u : Fin m → ℝ, F n k u‖) ≤ 2 * BesselKernel.W m (c / 2 * (n : ℝ)) := by
      have h1 : ENNReal.ofReal (∑' k : ℕ, ‖∫ u : Fin m → ℝ, F n k u‖) ≤
          ENNReal.ofReal (2 * BesselKernel.W m (c / 2 * (n : ℝ))) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hnorm_summ]
        exact hnorm_enn_le
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
        (integral_nonneg fun _ => le_of_lt (Real.exp_pos _)))).mp h1
    exact ⟨hsum_val, hnorm_summ, hnorm_tsum⟩
  -- Global Fubini over `(n, k)` via stretched-exponential decay of `W m (c/2 * n)`
  let T : ℕ → ℕ → ℂ := fun n k => (a n : ℂ) * ∫ u : Fin m → ℝ, F n k u
  have hT_norm_uncurry : Summable (fun p : ℕ × ℕ => ‖T p.1 p.2‖) := by
    obtain ⟨C, hC0, hC⟩ := BesselKernel.W_bound m hm (c / 2) (half_pos hc)
    set c₁ := ((d : ℝ) / 2) * (c / 2) ^ (1 / (d : ℝ))
    have hc₁ : 0 < c₁ := mul_pos (by positivity) (Real.rpow_pos_of_pos (half_pos hc) _)
    let u_bd : ℕ → ℝ := fun n => (2 * B * C) * (((n : ℝ) ^ 3) * Real.exp (-c₁ * (n : ℝ) ^ (1 / (d : ℝ))))
    have hu_bd : Summable u_bd :=
      (BesselKernel.summable_poly_stretched_exp d (by omega) c₁ hc₁).mul_left (2 * B * C)
    have hrow_summ : ∀ n : ℕ, Summable (fun k : ℕ => ‖T n k‖) := fun n => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [T, ha0]
      · simpa only [T, norm_mul] using (hswap_n n hn).2.1.mul_left ‖(a n : ℂ)‖
    have hcol_summ : Summable (fun n : ℕ => ∑' k : ℕ, ‖T n k‖) := by
      refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) (fun n => ?_) hu_bd
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [T, ha0, u_bd]
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hcn_ge : c / 2 ≤ c / 2 * (n : ℝ) := by nlinarith
        have hW_le := hC (c / 2 * (n : ℝ)) hcn_ge
        have hW_nn : 0 ≤ BesselKernel.W m (c / 2 * (n : ℝ)) :=
          integral_nonneg fun _ => le_of_lt (Real.exp_pos _)
        rw [hmd, abs_of_nonneg hW_nn] at hW_le
        have hrpow : (c / 2 * (n : ℝ)) ^ (1 / (d : ℝ)) =
            (c / 2) ^ (1 / (d : ℝ)) * (n : ℝ) ^ (1 / (d : ℝ)) :=
          Real.mul_rpow (le_of_lt (half_pos hc)) (by positivity)
        have hrow_le := (hswap_n n hn).2.2
        calc (∑' k : ℕ, ‖T n k‖)
            = ‖(a n : ℂ)‖ * ∑' k : ℕ, ‖∫ u : Fin m → ℝ, F n k u‖ := by
                simp only [T, norm_mul, tsum_mul_left]
          _ ≤ (B * (n : ℝ) ^ 3) * (2 * BesselKernel.W m (c / 2 * (n : ℝ))) := by
                rw [Complex.norm_real, Real.norm_eq_abs]
                exact mul_le_mul (hB n) hrow_le (tsum_nonneg fun _ => norm_nonneg _) (by positivity)
          _ ≤ (B * (n : ℝ) ^ 3) * (2 * (C * Real.exp (-((d : ℝ) / 2) * (c / 2 * (n : ℝ)) ^ (1 / (d : ℝ))))) := by
                gcongr
          _ = u_bd n := by
                rw [hrpow]
                dsimp only [u_bd, c₁]
                ring_nf
    exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨hrow_summ, hcol_summ⟩
  have hT_uncurry_summ : Summable (Function.uncurry T) := Summable.of_norm hT_norm_uncurry
  have hcomm : (∑' k : ℕ, ∑' n : ℕ, T n k) = ∑' n : ℕ, ∑' k : ℕ, T n k :=
    hT_uncurry_summ.tsum_comm
  have houter_summ : Summable (fun k : ℕ => ∑' n : ℕ, T n k) := by
    have hswap_norm : Summable (fun p : ℕ × ℕ => ‖T p.2 p.1‖) := hT_norm_uncurry.prod_symm
    obtain ⟨hcol_n, hsum_k⟩ := (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hswap_norm
    exact Summable.of_norm_bounded hsum_k fun k => norm_tsum_le_tsum_norm (hcol_n k)
  have hrhs_eq : (∑' n : ℕ, ∑' k : ℕ, T n k) =
      (Real.exp t : ℂ) * ∑' n : ℕ, (a n : ℂ) * (BesselKernel.W m (c * (n : ℝ) * Real.exp t) : ℂ) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [T, ha0]
    · simp only [T, tsum_mul_left, (hswap_n n hn).1]
      ring
  have hhasSum : HasSum (fun k : ℕ => ∑' n : ℕ, T n k)
      ((Real.exp t : ℂ) * ∑' n : ℕ, (a n : ℂ) * (BesselKernel.W m (c * (n : ℝ) * Real.exp t) : ℂ)) := by
    rw [← hrhs_eq, ← hcomm]
    exact houter_summ.hasSum
  refine hhasSum.congr_fun fun k => ?_
  rw [← tsum_mul_right]
  refine tsum_congr fun n => ?_
  dsimp only [T, F]
  rw [integral_mul_const, integral_div]
  ring

end HolomorphicBesselStirling

theorem OMA.P45proj_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1.mainProof :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2_H2_R2.H1 := by
  intro K _ _ _ E _ hdeg
  dsimp only
  intro c hc
  set d : ℕ := Module.finrank ℚ K
  have hsumm3 : LSeriesSummable (fun n ↦ (E.LFunction n : ℂ)) (3 : ℂ) := by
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
  have hnorm_sum : Summable (fun n => ‖LSeries.term (fun n ↦ (E.LFunction n : ℂ)) (3 : ℂ) n‖) :=
    hsumm3.norm
  have ha_bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |(E.LFunction n : ℝ)| ≤ B * (n : ℝ) ^ 3 := by
    refine ⟨∑' m : ℕ, ‖LSeries.term (fun n ↦ (E.LFunction n : ℂ)) (3 : ℂ) m‖,
      tsum_nonneg (fun _ => norm_nonneg _), fun n => ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hle := hnorm_sum.le_tsum n (fun _ _ => norm_nonneg _)
      have hterm_eq : ‖LSeries.term (fun n ↦ (E.LFunction n : ℂ)) (3 : ℂ) n‖ =
          |(E.LFunction n : ℝ)| / (n : ℝ) ^ 3 := by
        rw [LSeries.term_of_ne_zero hn.ne', norm_div, Complex.norm_intCast,
          show (3 : ℂ) = ((3 : ℕ) : ℂ) from by norm_num, Complex.cpow_natCast, norm_pow,
          Complex.norm_natCast]
      rw [hterm_eq] at hle
      have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
      exact (div_le_iff₀ hn3).mp hle
  have hcast : ∀ n : ℕ, ((E.LFunction n : ℝ) : ℂ) = (E.LFunction n : ℂ) := fun n => by
    simp
  refine ⟨?_, ?_⟩
  · simpa only [hcast, BesselKernel.W] using
      HolomorphicBesselStirling.analyticAt_real_of_bounds hdeg
        (fun n => (E.LFunction n : ℝ)) (by simp) ha_bd hc
  · simpa only [hcast, BesselKernel.W] using
      HolomorphicBesselStirling.hasSum_stirling_series_of_bounds hdeg
        (fun n => (E.LFunction n : ℝ)) (by simp) ha_bd hc

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2_H2_R2_H1_R1.H1 := by
  have hm := @OMA.P45proj_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1.mainProof
  unfold OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2_H2_R2_H1_R1.H1
  intros
  apply hm <;> assumption
