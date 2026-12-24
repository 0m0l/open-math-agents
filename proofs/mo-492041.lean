import OMAStatements.S_mo_492041
import Mathlib

namespace OMA_mo_492041

open MeasureTheory

/-- Uniform probability measure on `Bool`. -/
private noncomputable def μY : Measure Bool :=
  (2⁻¹ : ENNReal) • Measure.count

private instance : IsProbabilityMeasure μY where
  measure_univ := by
    rw [μY, Measure.smul_apply, Measure.count_univ, smul_eq_mul]
    simp [ENNReal.inv_mul_cancel]

private lemma μY_singleton (y : Bool) : μY {y} = (2⁻¹ : ENNReal) := by
  simp [μY]

private lemma ae_iff_forall_μY {P : Bool → Prop} : (∀ᵐ y ∂μY, P y) ↔ ∀ y, P y := by
  rw [ae_iff]
  constructor
  · intro h y
    by_contra hy
    have hle : μY {y} ≤ μY {x | ¬ P x} := measure_mono (Set.singleton_subset_iff.mpr hy)
    rw [h, μY_singleton] at hle
    exact (by simp : (2⁻¹ : ENNReal) ≠ 0) (le_antisymm hle bot_le)
  · intro h
    have hempty : {x : Bool | ¬ P x} = ∅ := by
      ext x
      simp [h x]
    simp [hempty]

private lemma integral_μY (g : Bool → ℝ) :
    ∫ y, g y ∂μY = (2 : ℝ)⁻¹ * (g true + g false) := by
  simp [μY, integral_smul_measure, integral_count]

private noncomputable def toL1Y (g : Bool → ℝ) : Lp ℝ 1 μY :=
  (memLp_one_iff_integrable.mpr (Integrable.of_finite)).toLp g

private lemma toL1Y_apply (g : Bool → ℝ) (y : Bool) : (toL1Y g : Bool → ℝ) y = g y :=
  ae_iff_forall_μY.mp (MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr Integrable.of_finite)) y

private lemma Lp_ext_μY {g₁ g₂ : Lp ℝ 1 μY} (h : ∀ y, g₁ y = g₂ y) : g₁ = g₂ :=
  Lp.ext (ae_iff_forall_μY.mpr h)

private lemma Lp_nonneg_of_forall_μY {g : Lp ℝ 1 μY} (h : ∀ y, 0 ≤ g y) :
    (0 : Lp ℝ 1 μY) ≤ g := by
  rw [← Lp.coeFn_le]
  have h0 : ∀ᵐ y ∂μY, (0 : Lp ℝ 1 μY) y = 0 := Lp.coeFn_zero ℝ 1 μY
  filter_upwards [h0] with y hy
  rw [hy]
  exact h y

private lemma Lp_norm_μY (g : Lp ℝ 1 μY) :
    ‖g‖ = (2 : ℝ)⁻¹ * (|g true| + |g false|) := by
  rw [L1.norm_eq_integral_norm, integral_μY]
  simp [Real.norm_eq_abs]

private lemma Lp_const_one_μY (y : Bool) : (Lp.const 1 μY (1 : ℝ) : Bool → ℝ) y = 1 :=
  ae_iff_forall_μY.mp (Lp.coeFn_const 1 μY (1 : ℝ)) y

/-- Geometric probability measure on `ℕ` with weight `2^{-(m+1)}` at `m`. -/
private noncomputable def νN : Measure ℕ :=
  Measure.sum (fun m : ℕ => ((2⁻¹ : ENNReal) ^ (m + 1)) • Measure.dirac m)

private lemma tsum_inv_two_pow_succ :
    ∑' m : ℕ, ((2⁻¹ : ENNReal) ^ (m + 1)) = 1 := by
  have h1 : ∀ m : ℕ, (2⁻¹ : ENNReal) ^ (m + 1) = (2⁻¹ : ENNReal) * (2⁻¹ : ENNReal) ^ m := by
    intro m
    rw [pow_succ']
  simp_rw [h1]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub : (1 : ENNReal) - 2⁻¹ = 2⁻¹ := by
    rw [ENNReal.sub_eq_of_eq_add (by simp)]
    rw [← two_mul, ENNReal.mul_inv_cancel (by simp) (by simp)]
  rw [hsub, ENNReal.mul_inv_cancel (by simp) (by simp)]

private instance : IsProbabilityMeasure νN where
  measure_univ := by
    rw [νN, Measure.sum_apply _ MeasurableSet.univ]
    simp [tsum_inv_two_pow_succ]

private lemma νN_singleton (m : ℕ) : νN {m} = (2⁻¹ : ENNReal) ^ (m + 1) := by
  rw [νN, Measure.sum_apply _ (measurableSet_singleton m)]
  rw [tsum_eq_single m]
  · simp
  · intro k hk
    simp [Measure.dirac_apply' _ (measurableSet_singleton m), Ne.symm hk]

/-- Product probability measure on `X = ℕ × Bool`. -/
private noncomputable def νX : Measure (ℕ × Bool) :=
  νN.prod μY

private instance : IsProbabilityMeasure νX := by
  unfold νX
  infer_instance

private lemma νX_singleton (m : ℕ) (b : Bool) :
    νX {(m, b)} = (2⁻¹ : ENNReal) ^ (m + 2) := by
  have hset : ({(m, b)} : Set (ℕ × Bool)) = {m} ×ˢ {b} := by
    ext ⟨k, c⟩
    simp
  rw [hset, νX, Measure.prod_prod, νN_singleton, μY_singleton, ← pow_succ]

private lemma νX_real_singleton (m : ℕ) (b : Bool) :
    νX.real {(m, b)} = (2 : ℝ)⁻¹ ^ (m + 2) := by
  rw [Measure.real, νX_singleton, ENNReal.toReal_pow, ENNReal.toReal_inv]
  norm_num

/-- Weight kernel `p : ℕ × Bool → ℝ` satisfying `0 < p x < 1` everywhere and
`p (m, true) + p (m, false) = 1`. -/
private noncomputable def p (x : ℕ × Bool) : ℝ :=
  if x.2 then (2 : ℝ)⁻¹ ^ (x.1 + 2) else 1 - (2 : ℝ)⁻¹ ^ (x.1 + 2)

private lemma pow_inv_two_pos (n : ℕ) : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n :=
  pow_pos (by norm_num) n

private lemma pow_inv_two_le_quarter (m : ℕ) : (2 : ℝ)⁻¹ ^ (m + 2) ≤ 4⁻¹ := by
  have h : (2 : ℝ)⁻¹ ^ (m + 2) = (2 : ℝ)⁻¹ ^ m * (2 : ℝ)⁻¹ ^ 2 := by
    rw [pow_add]
  rw [h]
  have hm : (2 : ℝ)⁻¹ ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith [show (2 : ℝ)⁻¹ ^ 2 = 4⁻¹ by norm_num]

private lemma p_pos (x : ℕ × Bool) : 0 < p x := by
  rcases x with ⟨m, b⟩
  cases b
  · dsimp [p]
    linarith [pow_inv_two_le_quarter m]
  · dsimp [p]
    exact pow_inv_two_pos (m + 2)

private lemma p_lt_one (x : ℕ × Bool) : p x < 1 := by
  rcases x with ⟨m, b⟩
  cases b
  · dsimp [p]
    linarith [pow_inv_two_pos (m + 2)]
  · dsimp [p]
    linarith [pow_inv_two_le_quarter m]

private lemma one_sub_p_pos (x : ℕ × Bool) : 0 < 1 - p x :=
  sub_pos.mpr (p_lt_one x)

private lemma p_nonneg (x : ℕ × Bool) : 0 ≤ p x :=
  le_of_lt (p_pos x)

private lemma one_sub_p_nonneg (x : ℕ × Bool) : 0 ≤ 1 - p x :=
  le_of_lt (one_sub_p_pos x)

private lemma p_measurable : Measurable p := by
  unfold p
  exact Measurable.ite (measurable_snd (measurableSet_singleton true))
    (measurable_of_countable _) (measurable_of_countable _)

private lemma one_sub_p_measurable : Measurable (fun x => 1 - p x) :=
  measurable_const.sub p_measurable

private lemma integrable_p_mul (f : Lp ℝ 1 νX) :
    Integrable (fun x => p x * f x) νX :=
  (L1.integrable_coeFn f).mono
    (p_measurable.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (p_nonneg x)]
      exact mul_le_of_le_one_left (abs_nonneg _) (le_of_lt (p_lt_one x)))

private lemma integrable_one_sub_p_mul (f : Lp ℝ 1 νX) :
    Integrable (fun x => (1 - p x) * f x) νX :=
  (L1.integrable_coeFn f).mono
    (one_sub_p_measurable.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (one_sub_p_nonneg x)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [p_pos x]))

private noncomputable def Tval (f : Lp ℝ 1 νX) (y : Bool) : ℝ :=
  if y then 2 * ∫ x, p x * f x ∂νX else 2 * ∫ x, (1 - p x) * f x ∂νX

private lemma Tval_add (f g : Lp ℝ 1 νX) (y : Bool) :
    Tval (f + g) y = Tval f y + Tval g y := by
  have hfg : ∀ᵐ x ∂νX, (f + g : Lp ℝ 1 νX) x = f x + g x := Lp.coeFn_add f g
  cases y
  · simp only [Tval, Bool.false_eq_true, ↓reduceIte]
    have hcongr : ∫ x, (1 - p x) * (f + g : Lp ℝ 1 νX) x ∂νX =
        ∫ x, ((1 - p x) * f x + (1 - p x) * g x) ∂νX := by
      apply integral_congr_ae
      filter_upwards [hfg] with x hx
      rw [hx, mul_add]
    rw [hcongr, integral_add (integrable_one_sub_p_mul f) (integrable_one_sub_p_mul g), mul_add]
  · simp only [Tval, ↓reduceIte]
    have hcongr : ∫ x, p x * (f + g : Lp ℝ 1 νX) x ∂νX =
        ∫ x, (p x * f x + p x * g x) ∂νX := by
      apply integral_congr_ae
      filter_upwards [hfg] with x hx
      rw [hx, mul_add]
    rw [hcongr, integral_add (integrable_p_mul f) (integrable_p_mul g), mul_add]

private lemma Tval_smul (c : ℝ) (f : Lp ℝ 1 νX) (y : Bool) :
    Tval (c • f) y = c * Tval f y := by
  have hcf : ∀ᵐ x ∂νX, (c • f : Lp ℝ 1 νX) x = c * f x := Lp.coeFn_smul c f
  cases y
  · simp only [Tval, Bool.false_eq_true, ↓reduceIte]
    have hcongr : ∫ x, (1 - p x) * (c • f : Lp ℝ 1 νX) x ∂νX =
        ∫ x, c * ((1 - p x) * f x) ∂νX := by
      apply integral_congr_ae
      filter_upwards [hcf] with x hx
      rw [hx]
      ring
    rw [hcongr, integral_const_mul]
    ring
  · simp only [Tval, ↓reduceIte]
    have hcongr : ∫ x, p x * (c • f : Lp ℝ 1 νX) x ∂νX =
        ∫ x, c * (p x * f x) ∂νX := by
      apply integral_congr_ae
      filter_upwards [hcf] with x hx
      rw [hx]
      ring
    rw [hcongr, integral_const_mul]
    ring

private noncomputable def Tlin : Lp ℝ 1 νX →ₗ[ℝ] Lp ℝ 1 μY where
  toFun f := toL1Y (Tval f)
  map_add' f g := by
    apply Lp_ext_μY
    intro y
    have hadd : ∀ᵐ z ∂μY, (toL1Y (Tval f) + toL1Y (Tval g) : Lp ℝ 1 μY) z =
        toL1Y (Tval f) z + toL1Y (Tval g) z := Lp.coeFn_add _ _
    rw [ae_iff_forall_μY.mp hadd y, toL1Y_apply, toL1Y_apply, toL1Y_apply, Tval_add]
  map_smul' c f := by
    apply Lp_ext_μY
    intro y
    have hsmul : ∀ᵐ z ∂μY, (c • toL1Y (Tval f) : Lp ℝ 1 μY) z =
        c * toL1Y (Tval f) z := Lp.coeFn_smul c _
    rw [RingHom.id_apply, ae_iff_forall_μY.mp hsmul y, toL1Y_apply, toL1Y_apply, Tval_smul]

private lemma Tlin_apply (f : Lp ℝ 1 νX) (y : Bool) : (Tlin f : Bool → ℝ) y = Tval f y :=
  toL1Y_apply (Tval f) y

private lemma Tlin_norm_le (f : Lp ℝ 1 νX) : ‖Tlin f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul, Lp_norm_μY, L1.norm_eq_integral_norm, Tlin_apply, Tlin_apply]
  simp only [Tval, ↓reduceIte, Bool.false_eq_true]
  have h1 : |2 * ∫ x, p x * f x ∂νX| = 2 * |∫ x, p x * f x ∂νX| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2 : |2 * ∫ x, (1 - p x) * f x ∂νX| = 2 * |∫ x, (1 - p x) * f x ∂νX| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [h1, h2]
  have hsimp : (2 : ℝ)⁻¹ * (2 * |∫ x, p x * f x ∂νX| + 2 * |∫ x, (1 - p x) * f x ∂νX|) =
      |∫ x, p x * f x ∂νX| + |∫ x, (1 - p x) * f x ∂νX| := by ring
  rw [hsimp]
  have ha : |∫ x, p x * f x ∂νX| ≤ ∫ x, p x * |f x| ∂νX := by
    calc |∫ x, p x * f x ∂νX|
        ≤ ∫ x, |p x * f x| ∂νX := abs_integral_le_integral_abs
      _ = ∫ x, p x * |f x| ∂νX := by
          congr 1; ext x; rw [abs_mul, abs_of_nonneg (p_nonneg x)]
  have hb : |∫ x, (1 - p x) * f x ∂νX| ≤ ∫ x, (1 - p x) * |f x| ∂νX := by
    calc |∫ x, (1 - p x) * f x ∂νX|
        ≤ ∫ x, |(1 - p x) * f x| ∂νX := abs_integral_le_integral_abs
      _ = ∫ x, (1 - p x) * |f x| ∂νX := by
          congr 1; ext x; rw [abs_mul, abs_of_nonneg (one_sub_p_nonneg x)]
  have hint_a : Integrable (fun x => p x * |f x|) νX := by
    have := (integrable_p_mul f).norm
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (p_nonneg x)]
  have hint_b : Integrable (fun x => (1 - p x) * |f x|) νX := by
    have := (integrable_one_sub_p_mul f).norm
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (one_sub_p_nonneg x)]
  calc |∫ x, p x * f x ∂νX| + |∫ x, (1 - p x) * f x ∂νX|
      ≤ (∫ x, p x * |f x| ∂νX) + (∫ x, (1 - p x) * |f x| ∂νX) := add_le_add ha hb
    _ = ∫ x, (p x * |f x| + (1 - p x) * |f x|) ∂νX := (integral_add hint_a hint_b).symm
    _ = ∫ x, ‖f x‖ ∂νX := by
        congr 1; ext x; rw [Real.norm_eq_abs]; ring

private noncomputable def T : Lp ℝ 1 νX →L[ℝ] Lp ℝ 1 μY :=
  Tlin.mkContinuous 1 Tlin_norm_le

private lemma T_apply (f : Lp ℝ 1 νX) (y : Bool) : (T f : Bool → ℝ) y = Tval f y :=
  toL1Y_apply (Tval f) y

private lemma T_norm_le (f : Lp ℝ 1 νX) : ‖T f‖ ≤ ‖f‖ := by
  simpa [T, LinearMap.mkContinuous_apply] using Tlin_norm_le f

private lemma integral_p_eq_half : ∫ x, p x ∂νX = (2 : ℝ)⁻¹ := by
  have hp_int : Integrable p νX :=
    (integrable_const (1 : ℝ)).mono' p_measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (p_nonneg x)]
        exact le_of_lt (p_lt_one x))
  rw [νX, integral_prod p hp_int]
  have hinner : ∀ m : ℕ, ∫ b, p (m, b) ∂μY = (2 : ℝ)⁻¹ := by
    intro m
    rw [integral_μY]
    dsimp [p]
    ring
  simp_rw [hinner]
  simp

private lemma T_isMarkov : OMA.S_mo_492041.IsMarkovOperator T := by
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    apply Lp_nonneg_of_forall_μY
    intro y
    rw [T_apply]
    have hf0 : ∀ᵐ x ∂νX, 0 ≤ f x := by
      have hle : ∀ᵐ x ∂νX, (0 : Lp ℝ 1 νX) x ≤ f x := (Lp.coeFn_le 0 f).mpr hf
      have hz : ∀ᵐ x ∂νX, (0 : Lp ℝ 1 νX) x = 0 := Lp.coeFn_zero ℝ 1 νX
      filter_upwards [hle, hz] with x hx hzx
      rwa [hzx] at hx
    cases y
    · simp only [Tval, Bool.false_eq_true, ↓reduceIte]
      refine mul_nonneg (by norm_num) (integral_nonneg_of_ae ?_)
      filter_upwards [hf0] with x hx
      exact mul_nonneg (one_sub_p_nonneg x) hx
    · simp only [Tval, ↓reduceIte]
      refine mul_nonneg (by norm_num) (integral_nonneg_of_ae ?_)
      filter_upwards [hf0] with x hx
      exact mul_nonneg (p_nonneg x) hx
  · apply Lp_ext_μY
    intro y
    rw [T_apply, Lp_const_one_μY]
    have h1 : ∀ᵐ x ∂νX, (Lp.const 1 νX (1 : ℝ) : ℕ × Bool → ℝ) x = 1 :=
      Lp.coeFn_const 1 νX (1 : ℝ)
    cases y
    · simp only [Tval, Bool.false_eq_true, ↓reduceIte]
      have hcongr : ∫ x, (1 - p x) * (Lp.const 1 νX (1 : ℝ)) x ∂νX =
          ∫ x, (1 - p x) ∂νX := by
        apply integral_congr_ae
        filter_upwards [h1] with x hx
        rw [hx, mul_one]
      have hp_int : Integrable p νX :=
        (integrable_const (1 : ℝ)).mono' p_measurable.aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (p_nonneg x)]
            exact le_of_lt (p_lt_one x))
      rw [hcongr, integral_sub (integrable_const 1) hp_int, integral_const, integral_p_eq_half]
      simp
      norm_num
    · simp only [Tval, ↓reduceIte]
      have hcongr : ∫ x, p x * (Lp.const 1 νX (1 : ℝ)) x ∂νX = ∫ x, p x ∂νX := by
        apply integral_congr_ae
        filter_upwards [h1] with x hx
        rw [hx, mul_one]
      rw [hcongr, integral_p_eq_half]
      norm_num
  · intro f
    rw [integral_μY, T_apply, T_apply]
    simp only [Tval, ↓reduceIte, Bool.false_eq_true]
    have hsimp : (2 : ℝ)⁻¹ * (2 * ∫ x, p x * f x ∂νX + 2 * ∫ x, (1 - p x) * f x ∂νX) =
        (∫ x, p x * f x ∂νX) + (∫ x, (1 - p x) * f x ∂νX) := by ring
    rw [hsimp, ← integral_add (integrable_p_mul f) (integrable_one_sub_p_mul f)]
    congr 1
    ext x
    ring

private lemma integral_two_point (m : ℕ) (c₁ c₂ : ℝ) (h : ℕ × Bool → ℝ) :
    ∫ x, h x * (Set.indicator {(m, true)} (fun _ => c₁) x +
      Set.indicator {(m, false)} (fun _ => c₂) x) ∂νX =
    (2 : ℝ)⁻¹ ^ (m + 2) * (h (m, true) * c₁ + h (m, false) * c₂) := by
  have heq : (fun x => h x * (Set.indicator {(m, true)} (fun _ => c₁) x +
      Set.indicator {(m, false)} (fun _ => c₂) x)) =
      (fun x => Set.indicator {(m, true)} (fun _ => h (m, true) * c₁) x +
        Set.indicator {(m, false)} (fun _ => h (m, false) * c₂) x) := by
    ext x
    by_cases h1 : x = (m, true)
    · subst h1; simp
    · by_cases h2 : x = (m, false)
      · subst h2; simp
      · simp [Set.indicator_of_notMem, h1, h2]
  rw [heq]
  have hi1 : Integrable (Set.indicator {(m, true)} (fun _ : ℕ × Bool => h (m, true) * c₁)) νX :=
    (integrable_const _).indicator (measurableSet_singleton _)
  have hi2 : Integrable (Set.indicator {(m, false)} (fun _ : ℕ × Bool => h (m, false) * c₂)) νX :=
    (integrable_const _).indicator (measurableSet_singleton _)
  rw [integral_add hi1 hi2,
    integral_indicator_const _ (measurableSet_singleton _),
    integral_indicator_const _ (measurableSet_singleton _),
    smul_eq_mul, smul_eq_mul, νX_real_singleton, νX_real_singleton]
  ring

private lemma T_image_ball :
    T '' Metric.ball (0 : Lp ℝ 1 νX) 1 = Metric.ball (0 : Lp ℝ 1 μY) 1 := by
  ext g
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hf ⊢
    exact lt_of_le_of_lt (T_norm_le f) hf
  · intro hg
    rw [Metric.mem_ball, dist_zero_right] at hg
    have hgap : 0 < 1 - ‖g‖ := sub_pos.mpr hg
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hgap (by norm_num : (2 : ℝ)⁻¹ < 1)
    set ε : ℝ := (2 : ℝ)⁻¹ ^ (m + 2)
    have hε_pos : 0 < ε := pow_inv_two_pos (m + 2)
    have hε_ne : ε ≠ 0 := ne_of_gt hε_pos
    have h2ε_lt : 2 * ε < 1 - ‖g‖ := by
      have h2ε : 2 * ε = (2 : ℝ)⁻¹ ^ (m + 1) := by
        dsimp [ε]
        rw [pow_succ']
        ring
      have hpow : (2 : ℝ)⁻¹ ^ (m + 1) ≤ (2 : ℝ)⁻¹ ^ m := by
        rw [pow_succ]
        nlinarith [pow_inv_two_pos m]
      linarith
    have hdenom_pos : 0 < 1 - 2 * ε := by linarith [norm_nonneg g]
    have hdenom_ne : 1 - 2 * ε ≠ 0 := ne_of_gt hdenom_pos
    have hε_lt_half : ε < 2⁻¹ := by linarith
    set u : ℝ := g true
    set v : ℝ := g false
    set a : ℝ := ((1 - ε) * (v / 2) - ε * (u / 2)) / (1 - 2 * ε)
    set b : ℝ := ((1 - ε) * (u / 2) - ε * (v / 2)) / (1 - 2 * ε)
    set ffun : ℕ × Bool → ℝ := fun x =>
      Set.indicator {(m, true)} (fun _ => a / ε) x +
      Set.indicator {(m, false)} (fun _ => b / ε) x
    have hf_int : Integrable ffun νX :=
      ((integrable_const _).indicator (measurableSet_singleton _)).add
        ((integrable_const _).indicator (measurableSet_singleton _))
    set f : Lp ℝ 1 νX := (memLp_one_iff_integrable.mpr hf_int).toLp ffun
    have hf_ae : ∀ᵐ x ∂νX, f x = ffun x :=
      MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr hf_int)
    refine ⟨f, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, L1.norm_eq_integral_norm]
      have hnorm_eq : ∫ x, ‖f x‖ ∂νX = ∫ x, |ffun x| ∂νX := by
        apply integral_congr_ae
        filter_upwards [hf_ae] with x hx
        rw [hx, Real.norm_eq_abs]
      rw [hnorm_eq]
      have habs_eq : (fun x => |ffun x|) = fun x =>
          1 * (Set.indicator {(m, true)} (fun _ => |a / ε|) x +
            Set.indicator {(m, false)} (fun _ => |b / ε|) x) := by
        ext x
        by_cases h1 : x = (m, true)
        · subst h1; simp [ffun]
        · by_cases h2 : x = (m, false)
          · subst h2; simp [ffun]
          · simp [ffun, Set.indicator_of_notMem, h1, h2]
      rw [habs_eq, integral_two_point]
      have habs_simp : (2 : ℝ)⁻¹ ^ (m + 2) * (1 * |a / ε| + 1 * |b / ε|) = |a| + |b| := by
        change ε * (1 * |a / ε| + 1 * |b / ε|) = |a| + |b|
        have h1 : ε * |a / ε| = |a| := by
          rw [abs_div, abs_of_pos hε_pos]
          field_simp [hε_ne]
        have h2 : ε * |b / ε| = |b| := by
          rw [abs_div, abs_of_pos hε_pos]
          field_simp [hε_ne]
        rw [one_mul, one_mul, mul_add, h1, h2]
      rw [habs_simp]
      have h1sub_nonneg : 0 ≤ 1 - ε := by linarith
      have ha_le : |a| ≤ ((1 - ε) * (|v| / 2) + ε * (|u| / 2)) / (1 - 2 * ε) := by
        dsimp [a]
        rw [abs_div, abs_of_pos hdenom_pos]
        apply div_le_div_of_nonneg_right _ (le_of_lt hdenom_pos)
        calc |(1 - ε) * (v / 2) - ε * (u / 2)|
            ≤ |(1 - ε) * (v / 2)| + |ε * (u / 2)| := abs_sub _ _
          _ = (1 - ε) * (|v| / 2) + ε * (|u| / 2) := by
              rw [abs_mul, abs_mul, abs_of_nonneg h1sub_nonneg, abs_of_pos hε_pos,
                abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hb_le : |b| ≤ ((1 - ε) * (|u| / 2) + ε * (|v| / 2)) / (1 - 2 * ε) := by
        dsimp [b]
        rw [abs_div, abs_of_pos hdenom_pos]
        apply div_le_div_of_nonneg_right _ (le_of_lt hdenom_pos)
        calc |(1 - ε) * (u / 2) - ε * (v / 2)|
            ≤ |(1 - ε) * (u / 2)| + |ε * (v / 2)| := abs_sub _ _
          _ = (1 - ε) * (|u| / 2) + ε * (|v| / 2) := by
              rw [abs_mul, abs_mul, abs_of_nonneg h1sub_nonneg, abs_of_pos hε_pos,
                abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hsum_le : |a| + |b| ≤ ‖g‖ / (1 - 2 * ε) := by
        have hgnorm : ‖g‖ = (|u| / 2 + |v| / 2) := by
          rw [Lp_norm_μY]
          dsimp [u, v]
          ring
        rw [hgnorm]
        have hadd := add_le_add ha_le hb_le
        have hrhs : ((1 - ε) * (|v| / 2) + ε * (|u| / 2)) / (1 - 2 * ε) +
            ((1 - ε) * (|u| / 2) + ε * (|v| / 2)) / (1 - 2 * ε) =
            (|u| / 2 + |v| / 2) / (1 - 2 * ε) := by ring
        linarith
      have hdiv_lt : ‖g‖ / (1 - 2 * ε) < 1 := by
        rw [div_lt_one hdenom_pos]
        linarith
      linarith
    · apply Lp_ext_μY
      intro y
      rw [T_apply]
      cases y
      · simp only [Tval, Bool.false_eq_true, ↓reduceIte]
        have hcongr : ∫ x, (1 - p x) * f x ∂νX = ∫ x, (1 - p x) * ffun x ∂νX := by
          apply integral_congr_ae
          filter_upwards [hf_ae] with x hx
          rw [hx]
        rw [hcongr, integral_two_point]
        have hp1 : 1 - p (m, true) = 1 - ε := by simp [p, ε]
        have hp2 : 1 - p (m, false) = ε := by simp [p, ε]
        rw [hp1, hp2]
        change 2 * (ε * ((1 - ε) * (a / ε) + ε * (b / ε))) = v
        dsimp [a, b]
        field_simp [hε_ne, hdenom_ne]
        ring
      · simp only [Tval, ↓reduceIte]
        have hcongr : ∫ x, p x * f x ∂νX = ∫ x, p x * ffun x ∂νX := by
          apply integral_congr_ae
          filter_upwards [hf_ae] with x hx
          rw [hx]
        rw [hcongr, integral_two_point]
        have hp1 : p (m, true) = ε := by simp [p, ε]
        have hp2 : p (m, false) = 1 - ε := by simp [p, ε]
        rw [hp1, hp2]
        change 2 * (ε * (ε * (a / ε) + (1 - ε) * (b / ε))) = u
        dsimp [a, b]
        field_simp [hε_ne, hdenom_ne]
        ring

private lemma counterexample
    (heq : T '' closure (Metric.ball (0 : Lp ℝ 1 νX) 1) =
      closure (Metric.ball (0 : Lp ℝ 1 μY) 1)) : False := by
  rw [closure_ball _ one_ne_zero, closure_ball _ one_ne_zero] at heq
  set g0 : Lp ℝ 1 μY := toL1Y (fun y => if y then (2 : ℝ) else 0)
  have hg0_mem : g0 ∈ Metric.closedBall (0 : Lp ℝ 1 μY) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, Lp_norm_μY, toL1Y_apply, toL1Y_apply]
    norm_num
  rw [← heq] at hg0_mem
  obtain ⟨f, hf_mem, hf_eq⟩ := hg0_mem
  rw [Metric.mem_closedBall, dist_zero_right] at hf_mem
  have hint_f : ∫ x, f x ∂νX = 1 := by
    have hpres := T_isMarkov.2.2 f
    rw [← hpres, hf_eq, integral_μY, toL1Y_apply, toL1Y_apply]
    norm_num
  have hint_abs_sub : ∫ x, (|f x| - f x) ∂νX = 0 := by
    have hle : ∫ x, (|f x| - f x) ∂νX ≤ 0 := by
      rw [integral_sub (L1.integrable_coeFn f).abs (L1.integrable_coeFn f)]
      have hnorm : ∫ x, |f x| ∂νX = ‖f‖ := by
        rw [L1.norm_eq_integral_norm]
        rfl
      rw [hnorm, hint_f]
      linarith
    have hge : 0 ≤ ∫ x, (|f x| - f x) ∂νX :=
      integral_nonneg fun x => sub_nonneg.mpr (le_abs_self (f x))
    linarith
  have hf_nonneg : ∀ᵐ x ∂νX, 0 ≤ f x := by
    have hzero : (fun x => |f x| - f x) =ᵐ[νX] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.mpr (le_abs_self (f x)))
        ((L1.integrable_coeFn f).abs.sub (L1.integrable_coeFn f))).mp hint_abs_sub
    filter_upwards [hzero] with x hx
    have habs : |f x| = f x := sub_eq_zero.mp hx
    rw [← habs]
    exact abs_nonneg _
  have hint_one_sub : ∫ x, (1 - p x) * f x ∂νX = 0 := by
    have hfalse : (T f : Bool → ℝ) false = 0 := by
      rw [hf_eq, toL1Y_apply]
      simp
    rw [T_apply] at hfalse
    simp only [Tval, Bool.false_eq_true, ↓reduceIte] at hfalse
    linarith
  have hprod_zero : (fun x => (1 - p x) * f x) =ᵐ[νX] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ (integrable_one_sub_p_mul f)).mp hint_one_sub
    filter_upwards [hf_nonneg] with x hx
    exact mul_nonneg (one_sub_p_nonneg x) hx
  have hf_zero : ∀ᵐ x ∂νX, f x = 0 := by
    filter_upwards [hprod_zero] with x hx
    have hne : 1 - p x ≠ 0 := ne_of_gt (one_sub_p_pos x)
    exact (mul_eq_zero.mp hx).resolve_left hne
  have hint_zero : ∫ x, f x ∂νX = 0 := by
    rw [integral_congr_ae hf_zero]
    simp
  linarith

end OMA_mo_492041

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492041.main) := by
  intro h
  exact OMA_mo_492041.counterexample
    (h (ℕ × Bool) Bool OMA_mo_492041.νX OMA_mo_492041.μY
      OMA_mo_492041.T OMA_mo_492041.T_isMarkov OMA_mo_492041.T_image_ball)
