import OMAStatements.S_arxiv_2305_14248
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

-- Problem: Sharp leading constant for the multivariate Wasserstein CLT
-- Upstream: formal-conjectures statements/arxiv-2305.14248.lean:0 (declaration OMA.S_arxiv_2305_14248.main)
-- Credit: @kent234535

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal Topology Pointwise

namespace OMA.P_arxiv_2305_14248

open OMA.S_arxiv_2305_14248

/-! ## Section 1: Shifted Exponential Counterexample Measure on `Vec 2` -/

/-- Standard exponential density on `ℝ`, supported on `(0, ∞)`. -/
noncomputable def expPDF (x : ℝ) : ℝ :=
  if 0 < x then Real.exp (-x) else 0

lemma expPDF_nonneg (x : ℝ) : 0 ≤ expPDF x := by
  unfold expPDF; split_ifs <;> positivity

lemma measurable_expPDF : Measurable expPDF :=
  (Real.measurable_exp.comp measurable_neg).ite measurableSet_Ioi measurable_const

/-- Standard `Exp(1)` probability measure on `ℝ`. -/
noncomputable def exp1 : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (expPDF x))

/-- Centered exponential measure `Exp(1) - 1` on `ℝ` (mean 0, variance 1, skewness 2). -/
noncomputable def μ₁ : Measure ℝ :=
  Measure.map (fun x : ℝ => x - 1) exp1

/-- Measurable equivalence `ℝ × ℝ ≃ᵐ Vec 2`. -/
noncomputable def toVec2 : ℝ × ℝ ≃ᵐ Vec 2 :=
  (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

lemma toVec2_apply_zero (p : ℝ × ℝ) : (toVec2 p).ofLp 0 = p.1 := rfl
lemma toVec2_apply_one (p : ℝ × ℝ) : (toVec2 p).ofLp 1 = p.2 := rfl

lemma toVec2_symm_apply (z : Vec 2) : toVec2.symm z = (z.ofLp 0, z.ofLp 1) := rfl

lemma norm_sq_toVec2 (p : ℝ × ℝ) : ‖toVec2 p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, toVec2_apply_zero, toVec2_apply_one]

/-- Product measure `μ₁ ⊗ μ₁` pushed to `Vec 2`. -/
noncomputable def μ2 : Measure (Vec 2) :=
  Measure.map toVec2 (μ₁.prod μ₁)

lemma volume_preserving_toVec2 : MeasurePreserving toVec2 volume volume := by
  change MeasurePreserving ((WithLp.toLp 2 : (Fin 2 → ℝ) → Vec 2) ∘
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm) volume volume
  exact (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

/-- `x^k * exp(-x)` is integrable on `(0, ∞)`. -/
lemma integrableOn_pow_mul_exp_neg (k : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ k * Real.exp (-x)) (Set.Ioi (0 : ℝ)) := by
  have h1 : IntegrableOn (fun x : ℝ => (2 ^ k * (Nat.factorial k : ℝ)) * Real.exp (-(1 / 2 : ℝ) * x))
      (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul _
  refine h1.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Set.mem_Ioi] at hx
  rw [Real.norm_of_nonneg (by positivity)]
  have hexp : (x / 2) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (x / 2) :=
    Real.pow_div_factorial_le_exp (x / 2) (by positivity) k
  have hfact : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
  have h1' : (x / 2) ^ k ≤ (Nat.factorial k : ℝ) * Real.exp (x / 2) := by
    rw [mul_comm]; exact (div_le_iff₀ hfact).mp hexp
  rw [div_pow] at h1'
  have hpow : x ^ k ≤ (2 ^ k * (Nat.factorial k : ℝ)) * Real.exp (x / 2) := by
    calc x ^ k = 2 ^ k * (x ^ k / 2 ^ k) := by field_simp
      _ ≤ 2 ^ k * ((Nat.factorial k : ℝ) * Real.exp (x / 2)) := by gcongr
      _ = (2 ^ k * (Nat.factorial k : ℝ)) * Real.exp (x / 2) := by ring
  calc x ^ k * Real.exp (-x)
      ≤ ((2 ^ k * (Nat.factorial k : ℝ)) * Real.exp (x / 2)) * Real.exp (-x) := by gcongr
    _ = (2 ^ k * (Nat.factorial k : ℝ)) * (Real.exp (x / 2) * Real.exp (-x)) := by ring
    _ = (2 ^ k * (Nat.factorial k : ℝ)) * Real.exp (-(1 / 2 : ℝ) * x) := by
        rw [← Real.exp_add]; congr 2; ring

/-- Exact exponential moments: `∫_{0}^{∞} x^k e^{-x} dx = k!`. -/
lemma integral_pow_mul_exp_neg (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ k * Real.exp (-x) = (Nat.factorial k : ℝ) := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, integral_exp_neg_Ioi_zero, Nat.factorial_zero, Nat.cast_one]
  | succ k ih =>
    have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun t : ℝ => -(t ^ (k + 1) * Real.exp (-t)))
          (x ^ (k + 1) * Real.exp (-x) - (k + 1 : ℝ) * (x ^ k * Real.exp (-x))) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => t ^ (k + 1)) ((k + 1 : ℝ) * x ^ k) x := by
        simpa using hasDerivAt_pow (k + 1) x
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_neg x).exp
      exact ((h1.mul h2).neg).congr_deriv (by ring)
    have htop : Tendsto (fun t : ℝ => -(t ^ (k + 1) * Real.exp (-t))) atTop (nhds 0) := by
      simpa [Real.exp_neg, div_eq_mul_inv] using
        (tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)).neg
    have hint : IntegrableOn (fun x : ℝ => x ^ (k + 1) * Real.exp (-x) -
        (k + 1 : ℝ) * (x ^ k * Real.exp (-x))) (Set.Ioi (0 : ℝ)) :=
      (integrableOn_pow_mul_exp_neg (k + 1)).sub ((integrableOn_pow_mul_exp_neg k).const_mul _)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop
    simp only [zero_pow (Nat.succ_ne_zero k), zero_mul, neg_zero, sub_self] at hftc
    rw [integral_sub (integrableOn_pow_mul_exp_neg (k + 1))
      ((integrableOn_pow_mul_exp_neg k).const_mul _), integral_const_mul, ih] at hftc
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    linarith

lemma lintegral_expPDF : ∫⁻ x, ENNReal.ofReal (expPDF x) = 1 := by
  have hint : Integrable expPDF := by
    have : expPDF = Set.indicator (Set.Ioi (0 : ℝ)) (fun x => Real.exp (-x)) := by
      ext x; simp [expPDF, Set.indicator_apply]
    rw [this, integrable_indicator_iff measurableSet_Ioi]
    exact integrableOn_exp_neg_Ioi 0
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ expPDF_nonneg)]
  have : ∫ x, expPDF x = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) := by
    have h1 : expPDF = Set.indicator (Set.Ioi (0 : ℝ)) (fun x => Real.exp (-x)) := by
      ext x; simp [expPDF, Set.indicator_apply]
    rw [h1, integral_indicator measurableSet_Ioi]
  rw [this, integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]

instance isProbabilityMeasure_exp1 : IsProbabilityMeasure exp1 := by
  constructor
  rw [exp1, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_expPDF]

instance isProbabilityMeasure_μ₁ : IsProbabilityMeasure μ₁ :=
  Measure.isProbabilityMeasure_map (by fun_prop : Measurable (fun x : ℝ => x - 1)).aemeasurable

instance isProbabilityMeasure_μ2 : IsProbabilityMeasure μ2 :=
  Measure.isProbabilityMeasure_map toVec2.measurable.aemeasurable

lemma integral_exp1 {f : ℝ → ℝ} :
    ∫ x, f x ∂exp1 = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * f x := by
  rw [exp1, integral_withDensity_eq_integral_toReal_smul (measurable_expPDF.ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  rw [← integral_indicator measurableSet_Ioi]
  congr 1; ext x
  simp only [smul_eq_mul, expPDF, Set.indicator_apply, Set.mem_Ioi]
  split_ifs <;> simp [Real.exp_nonneg]

lemma integrable_exp1_pow (k : ℕ) : Integrable (fun x : ℝ => x ^ k) exp1 := by
  rw [exp1, integrable_withDensity_iff (measurable_expPDF.ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have : (fun x : ℝ => x ^ k * (ENNReal.ofReal (expPDF x)).toReal) =
      Set.indicator (Set.Ioi (0 : ℝ)) (fun x => x ^ k * Real.exp (-x)) := by
    ext x
    simp only [expPDF, Set.indicator_apply, Set.mem_Ioi]
    split_ifs <;> simp [Real.exp_nonneg]
  rw [this, integrable_indicator_iff measurableSet_Ioi]
  exact integrableOn_pow_mul_exp_neg k

lemma integral_exp1_pow (k : ℕ) : ∫ x, x ^ k ∂exp1 = (Nat.factorial k : ℝ) := by
  rw [integral_exp1]
  simpa [mul_comm] using integral_pow_mul_exp_neg k

lemma integral_μ₁_id : ∫ x, x ∂μ₁ = 0 := by
  rw [μ₁, integral_map (by fun_prop : Measurable (fun x : ℝ => x - 1)).aemeasurable (by fun_prop)]
  have h1 : Integrable (fun x : ℝ => x) exp1 := by simpa using integrable_exp1_pow 1
  rw [integral_sub h1 (integrable_const 1)]
  have hv : ∫ x : ℝ, x ∂exp1 = 1 := by simpa using integral_exp1_pow 1
  simp [hv]

lemma integral_μ₁_sq : ∫ x, x ^ 2 ∂μ₁ = 1 := by
  rw [μ₁, integral_map (by fun_prop : Measurable (fun x : ℝ => x - 1)).aemeasurable (by fun_prop)]
  have h1 : Integrable (fun x : ℝ => x) exp1 := by simpa using integrable_exp1_pow 1
  have hv1 : ∫ x : ℝ, x ∂exp1 = 1 := by simpa using integral_exp1_pow 1
  have h21 : Integrable (fun x : ℝ => x ^ 2 - 2 * x) exp1 :=
    (integrable_exp1_pow 2).sub (h1.const_mul 2)
  have h : (fun x : ℝ => (x - 1) ^ 2) = fun x => (x ^ 2 - 2 * x) + 1 := by ext x; ring
  rw [h, integral_add h21 (integrable_const 1),
    integral_sub (integrable_exp1_pow 2) (h1.const_mul 2),
    integral_const_mul, integral_exp1_pow 2, hv1]
  norm_num

lemma integral_μ₁_cube : ∫ x, x ^ 3 ∂μ₁ = 2 := by
  rw [μ₁, integral_map (by fun_prop : Measurable (fun x : ℝ => x - 1)).aemeasurable (by fun_prop)]
  have h1 : Integrable (fun x : ℝ => x) exp1 := by simpa using integrable_exp1_pow 1
  have hv1 : ∫ x : ℝ, x ∂exp1 = 1 := by simpa using integral_exp1_pow 1
  have h32 : Integrable (fun x : ℝ => x ^ 3 - 3 * x ^ 2) exp1 :=
    (integrable_exp1_pow 3).sub ((integrable_exp1_pow 2).const_mul 3)
  have h321 : Integrable (fun x : ℝ => (x ^ 3 - 3 * x ^ 2) + 3 * x) exp1 :=
    h32.add (h1.const_mul 3)
  have h : (fun x : ℝ => (x - 1) ^ 3) = fun x => ((x ^ 3 - 3 * x ^ 2) + 3 * x) - 1 := by ext x; ring
  rw [h, integral_sub h321 (integrable_const 1),
    integral_add h32 (h1.const_mul 3),
    integral_sub (integrable_exp1_pow 3) ((integrable_exp1_pow 2).const_mul 3),
    integral_const_mul, integral_const_mul,
    integral_exp1_pow 3, integral_exp1_pow 2, hv1]
  norm_num

lemma integrable_μ₁_pow (k : ℕ) : Integrable (fun x : ℝ => |x| ^ k) μ₁ := by
  rw [μ₁, integrable_map_measure (by fun_prop)
    (by fun_prop : Measurable (fun x : ℝ => x - 1)).aemeasurable]
  have hbound : ∀ x : ℝ, ‖|x - 1| ^ k‖ ≤ (2 ^ k : ℝ) * (|x| ^ k + 1) := by
    intro x
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : |x - 1| ≤ |x| + 1 := by
      calc |x - 1| = |x + (-1)| := by ring_nf
        _ ≤ |x| + |-1| := abs_add_le x (-1)
        _ = |x| + 1 := by norm_num
    have h2 : (|x| + 1) ^ k ≤ (2 * max |x| 1) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith [le_max_left |x| 1, le_max_right |x| 1]) k
    have h3 : (max |x| 1) ^ k ≤ |x| ^ k + 1 := by
      rcases le_total |x| 1 with h | h
      · rw [max_eq_right h]; simp
      · rw [max_eq_left h]; linarith
    calc |x - 1| ^ k ≤ (|x| + 1) ^ k := pow_le_pow_left₀ (abs_nonneg _) h1 k
      _ ≤ (2 * max |x| 1) ^ k := h2
      _ = 2 ^ k * (max |x| 1) ^ k := mul_pow _ _ _
      _ ≤ 2 ^ k * (|x| ^ k + 1) := by gcongr
  have hint_abs : Integrable (fun x : ℝ => |x| ^ k) exp1 := by
    refine (integrable_exp1_pow k).congr ?_
    rw [Filter.EventuallyEq, ae_iff, exp1, withDensity_apply _ (by measurability)]
    have hsub : {x : ℝ | ¬ x ^ k = |x| ^ k} ⊆ Set.Iic 0 := by
      intro x hx
      by_contra hpos
      rw [Set.mem_Iic, not_le] at hpos
      exact hx (by rw [abs_of_pos hpos])
    refine le_antisymm ?_ bot_le
    calc ∫⁻ x in {x : ℝ | ¬ x ^ k = |x| ^ k}, ENNReal.ofReal (expPDF x)
        ≤ ∫⁻ x in Set.Iic 0, ENNReal.ofReal (expPDF x) := lintegral_mono_set hsub
      _ = 0 := setLIntegral_eq_zero measurableSet_Iic fun x hx => by
          simp [expPDF, not_lt.mpr (Set.mem_Iic.mp hx)]
  exact ((hint_abs.add (integrable_const 1)).const_mul (2 ^ k)).mono'
    (by fun_prop) (ae_of_all _ hbound)

lemma memLp_μ2_six : MemLp (fun x : Vec 2 => x) (ENNReal.ofReal (4 + 2)) μ2 := by
  have h6 : ENNReal.ofReal (4 + 2 : ℝ) = (6 : ℝ≥0∞) := by norm_num
  rw [h6]
  refine ⟨aestronglyMeasurable_id, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  rw [μ2, lintegral_map (by fun_prop) toVec2.measurable]
  have hle : ∀ p : ℝ × ℝ, ‖toVec2 p‖ₑ ^ (6 : ℝ) ≤
      ENNReal.ofReal (4 * |p.1| ^ 6) + ENNReal.ofReal (4 * |p.2| ^ 6) := by
    intro p
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hnorm : ‖toVec2 p‖ₑ = ENNReal.ofReal ‖toVec2 p‖ := by rw [ofReal_norm]
    rw [hnorm, show (6 : ℝ) = (6 : ℕ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (norm_nonneg _) 6]
    apply ENNReal.ofReal_le_ofReal
    have hrpow : ‖toVec2 p‖ ^ 6 = (‖toVec2 p‖ ^ 2) ^ 3 := by ring
    rw [hrpow, norm_sq_toVec2]
    have ha : p.1 ^ 2 = |p.1| ^ 2 := (sq_abs _).symm
    have hb : p.2 ^ 2 = |p.2| ^ 2 := (sq_abs _).symm
    rw [ha, hb]
    nlinarith [sq_nonneg (|p.1| ^ 2 - |p.2| ^ 2), sq_nonneg (|p.1| ^ 2 + |p.2| ^ 2),
      sq_nonneg |p.1|, sq_nonneg |p.2|]
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  rw [lintegral_add_left (by fun_prop)]
  have h1 : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (4 * |p.1| ^ 6) ∂(μ₁.prod μ₁) < ⊤ := by
    rw [lintegral_prod _ (by fun_prop)]
    simp only [lintegral_const, measure_univ, mul_one]
    have hi := (integrable_μ₁_pow 6).const_mul 4
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => by positivity)]
    exact ENNReal.ofReal_lt_top
  have h2 : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (4 * |p.2| ^ 6) ∂(μ₁.prod μ₁) < ⊤ := by
    rw [lintegral_prod _ (by fun_prop)]
    simp only [lintegral_const, measure_univ, mul_one]
    have hi := (integrable_μ₁_pow 6).const_mul 4
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => by positivity)]
    exact ENNReal.ofReal_lt_top
  exact ENNReal.add_lt_top.mpr ⟨h1, h2⟩

lemma integral_μ2_zero : ∫ x, x ∂μ2 = 0 := by
  have h6 : MemLp (fun x : Vec 2 => x) (6 : ℝ≥0∞) μ2 := by
    simpa [show ENNReal.ofReal (4 + 2 : ℝ) = 6 by norm_num] using memLp_μ2_six
  have hint : Integrable (fun x : Vec 2 => x) μ2 :=
    (h6.mono_exponent (p := 1) (by norm_num)).integrable le_rfl
  ext i
  have hproj := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i) hint
  change EuclideanSpace.proj i (∫ x, x ∂μ2) = 0
  rw [← hproj, μ2, integral_map toVec2.measurable.aemeasurable
    (EuclideanSpace.proj i).continuous.aestronglyMeasurable]
  fin_cases i
  · have h : (fun x : ℝ × ℝ => (EuclideanSpace.proj (0 : Fin 2)) (toVec2 x)) =
        fun p => p.1 * (1 : ℝ) := by ext p; simp [toVec2_apply_zero]
    change ∫ x : ℝ × ℝ, (EuclideanSpace.proj (0 : Fin 2)) (toVec2 x) ∂(μ₁.prod μ₁) = 0
    rw [h, integral_prod_mul (fun x => x) (fun _ => (1 : ℝ)), integral_μ₁_id, zero_mul]
  · have h : (fun x : ℝ × ℝ => (EuclideanSpace.proj (1 : Fin 2)) (toVec2 x)) =
        fun p => (1 : ℝ) * p.2 := by ext p; simp [toVec2_apply_one]
    change ∫ x : ℝ × ℝ, (EuclideanSpace.proj (1 : Fin 2)) (toVec2 x) ∂(μ₁.prod μ₁) = 0
    rw [h, integral_prod_mul (fun _ => (1 : ℝ)) (fun y => y), integral_μ₁_id, mul_zero]

lemma cov_μ2 (i j : Fin 2) :
    (∫ x, x.ofLp i * x.ofLp j ∂μ2) = if i = j then 1 else 0 := by
  rw [μ2, integral_map toVec2.measurable.aemeasurable (by fun_prop)]
  fin_cases i <;> fin_cases j
  · change ∫ p : ℝ × ℝ, p.1 * p.1 ∂(μ₁.prod μ₁) = 1
    have h : (fun p : ℝ × ℝ => p.1 * p.1) = fun p => p.1 ^ 2 * (1 : ℝ) := by ext p; ring
    rw [h, integral_prod_mul (fun x => x ^ 2) (fun _ => (1 : ℝ)), integral_μ₁_sq]; simp
  · change ∫ p : ℝ × ℝ, p.1 * p.2 ∂(μ₁.prod μ₁) = 0
    rw [integral_prod_mul (fun x => x) (fun y => y), integral_μ₁_id, zero_mul]
  · change ∫ p : ℝ × ℝ, p.2 * p.1 ∂(μ₁.prod μ₁) = 0
    have h : (fun p : ℝ × ℝ => p.2 * p.1) = fun p => p.1 * p.2 := by ext p; ring
    rw [h, integral_prod_mul (fun x => x) (fun y => y), integral_μ₁_id, zero_mul]
  · change ∫ p : ℝ × ℝ, p.2 * p.2 ∂(μ₁.prod μ₁) = 1
    have h : (fun p : ℝ × ℝ => p.2 * p.2) = fun p => (1 : ℝ) * p.2 ^ 2 := by ext p; ring
    rw [h, integral_prod_mul (fun _ => (1 : ℝ)) (fun y => y ^ 2), integral_μ₁_sq]; simp

lemma μ₁_ac_volume : μ₁ ≪ volume := by
  have h1 : exp1 ≪ volume := withDensity_absolutelyContinuous _ _
  have hmap : Measure.map (fun x : ℝ => x - 1) volume = volume := by
    have : (fun x : ℝ => x - 1) = fun x => x + (-1) := by ext x; ring
    rw [this]
    exact (measurePreserving_add_right volume (-1)).map_eq
  have h2 := h1.map (by fun_prop : Measurable (fun x : ℝ => x - 1))
  rw [hmap] at h2
  exact h2

lemma exists_ac_component_μ2 : ∃ ν : Measure (Vec 2), ν ≠ 0 ∧ ν ≪ volume ∧ ν ≤ μ2 := by
  refine ⟨μ2, ?_, ?_, le_rfl⟩
  · intro h0
    have : μ2 Set.univ = 1 := measure_univ
    rw [h0] at this
    simp at this
  · have hprod : μ₁.prod μ₁ ≪ volume.prod volume := μ₁_ac_volume.prod μ₁_ac_volume
    have hmap := hprod.map toVec2.measurable
    rw [← Measure.volume_eq_prod, volume_preserving_toVec2.map_eq] at hmap
    exact hmap

lemma thirdMoment_μ2 (i j k : Fin 2) :
    thirdMoment μ2 i j k = if i = j ∧ j = k then 2 else 0 := by
  unfold thirdMoment
  rw [μ2, integral_map toVec2.measurable.aemeasurable (by fun_prop)]
  fin_cases i <;> fin_cases j <;> fin_cases k
  · change ∫ p : ℝ × ℝ, p.1 * p.1 * p.1 ∂(μ₁.prod μ₁) = 2
    have h : (fun p : ℝ × ℝ => p.1 * p.1 * p.1) = fun p => p.1 ^ 3 * (1 : ℝ) := by ext p; ring
    rw [h, integral_prod_mul (fun x => x ^ 3) (fun _ => (1 : ℝ)), integral_μ₁_cube]; simp
  · change ∫ p : ℝ × ℝ, p.1 * p.1 * p.2 ∂(μ₁.prod μ₁) = 0
    have h : (fun p : ℝ × ℝ => p.1 * p.1 * p.2) = fun p => p.1 ^ 2 * p.2 := by ext p; ring
    rw [h, integral_prod_mul (fun x => x ^ 2) (fun y => y), integral_μ₁_id, mul_zero]
  · change ∫ p : ℝ × ℝ, p.1 * p.2 * p.1 ∂(μ₁.prod μ₁) = 0
    have h : (fun p : ℝ × ℝ => p.1 * p.2 * p.1) = fun p => p.1 ^ 2 * p.2 := by ext p; ring
    rw [h, integral_prod_mul (fun x => x ^ 2) (fun y => y), integral_μ₁_id, mul_zero]
  · change ∫ p : ℝ × ℝ, p.1 * p.2 * p.2 ∂(μ₁.prod μ₁) = 0
    have h : (fun p : ℝ × ℝ => p.1 * p.2 * p.2) = fun p => p.1 * p.2 ^ 2 := by ext p; ring
    rw [h, integral_prod_mul (fun x => x) (fun y => y ^ 2), integral_μ₁_id, zero_mul]
  · change ∫ p : ℝ × ℝ, p.2 * p.1 * p.1 ∂(μ₁.prod μ₁) = 0
    have h : (fun p : ℝ × ℝ => p.2 * p.1 * p.1) = fun p => p.1 ^ 2 * p.2 := by ext p; ring
    rw [h, integral_prod_mul (fun x => x ^ 2) (fun y => y), integral_μ₁_id, mul_zero]
  · change ∫ p : ℝ × ℝ, p.2 * p.1 * p.2 ∂(μ₁.prod μ₁) = 0
    have h : (fun p : ℝ × ℝ => p.2 * p.1 * p.2) = fun p => p.1 * p.2 ^ 2 := by ext p; ring
    rw [h, integral_prod_mul (fun x => x) (fun y => y ^ 2), integral_μ₁_id, zero_mul]
  · change ∫ p : ℝ × ℝ, p.2 * p.2 * p.1 ∂(μ₁.prod μ₁) = 0
    have h : (fun p : ℝ × ℝ => p.2 * p.2 * p.1) = fun p => p.1 * p.2 ^ 2 := by ext p; ring
    rw [h, integral_prod_mul (fun x => x) (fun y => y ^ 2), integral_μ₁_id, zero_mul]
  · change ∫ p : ℝ × ℝ, p.2 * p.2 * p.2 ∂(μ₁.prod μ₁) = 2
    have h : (fun p : ℝ × ℝ => p.2 * p.2 * p.2) = fun p => (1 : ℝ) * p.2 ^ 3 := by ext p; ring
    rw [h, integral_prod_mul (fun _ => (1 : ℝ)) (fun y => y ^ 3), integral_μ₁_cube]; simp

lemma exists_thirdMoment_ne_zero : ∃ i j k : Fin 2, thirdMoment μ2 i j k ≠ 0 :=
  ⟨0, 0, 0, by simp [thirdMoment_μ2]⟩

lemma correction_μ2 (z : Vec 2) :
    correction μ2 z = toVec2 (2 * (z.ofLp 0 ^ 2 - 1), 2 * (z.ofLp 1 ^ 2 - 1)) := by
  ext i
  fin_cases i
  · simp [correction, Fin.sum_univ_two, thirdMoment_μ2, toVec2_apply_zero, sq]
  · simp [correction, Fin.sum_univ_two, thirdMoment_μ2, toVec2_apply_one, sq]

/-! ## Section 2: Exact Law of `normalizedSum μ2 n` via `Gamma(n, 1)` -/

/-- `Gamma(n, 1)` density on `ℝ`, supported on `(0, ∞)` (for `n ≥ 1`). -/
noncomputable def gammaDensity (n : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then x ^ (n - 1) * Real.exp (-x) / (Nat.factorial (n - 1) : ℝ) else 0

lemma gammaDensity_nonneg (n : ℕ) (x : ℝ) : 0 ≤ gammaDensity n x := by
  unfold gammaDensity; split_ifs <;> positivity

lemma measurable_gammaDensity (n : ℕ) : Measurable (gammaDensity n) :=
  ((measurable_id.pow_const (n - 1)).mul (Real.measurable_exp.comp measurable_neg) |>.div_const _).ite
    measurableSet_Ioi measurable_const

noncomputable def gammaMeas (n : ℕ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (gammaDensity n x))

lemma gammaMeas_one : gammaMeas 1 = exp1 := by
  unfold gammaMeas exp1
  congr 1; ext x; simp [gammaDensity, expPDF]

/-- Convolution of `Gamma(n, 1)` with `Exp(1)` is `Gamma(n + 1, 1)`. -/
lemma map_add_gammaMeas_exp1 (n : ℕ) (hn : 1 ≤ n) :
    Measure.map (fun p : ℝ × ℝ => p.1 + p.2) ((gammaMeas n).prod exp1) = gammaMeas (n + 1) := by
  have hadd_meas : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := by fun_prop
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hadd_meas hs,
    show gammaMeas (n + 1) s = ∫⁻ x in s, ENNReal.ofReal (gammaDensity (n + 1) x) from
      withDensity_apply _ hs]
  rw [Measure.prod_apply (hadd_meas hs)]
  have hinner : ∀ x : ℝ, exp1 (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' s)) =
      ∫⁻ t : ℝ, Set.indicator s (fun t => ENNReal.ofReal (expPDF (t - x))) t := by
    intro x
    have hpre : MeasurableSet (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' s)) :=
      (hadd_meas hs).preimage measurable_prodMk_left
    rw [exp1, withDensity_apply _ hpre, ← lintegral_indicator hpre]
    have hshift := lintegral_add_right_eq_self (μ := volume)
      (fun y : ℝ => Set.indicator s (fun t => ENNReal.ofReal (expPDF (t - x))) y) x
    rw [← hshift]
    refine lintegral_congr fun y => ?_
    by_cases hxy : x + y ∈ s
    · have h1 : y + x ∈ s := by rwa [add_comm]
      simp [hxy, h1]
    · have h1 : y + x ∉ s := by rwa [add_comm]
      simp [hxy, h1]
  simp_rw [hinner]
  rw [gammaMeas, lintegral_withDensity_eq_lintegral_mul _ (measurable_gammaDensity n).ennreal_ofReal]
  swap
  · exact Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ =>
      Set.indicator s (fun t => ENNReal.ofReal (expPDF (t - p.1))) p.2)
      (by
        have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (expPDF (p.2 - p.1))) :=
          (measurable_expPDF.comp (measurable_snd.sub measurable_fst)).ennreal_ofReal
        exact hm.indicator (hs.preimage measurable_snd))
  have hm_t : ∀ x : ℝ, Measurable (Set.indicator s (fun t => ENNReal.ofReal (expPDF (t - x)))) :=
    fun x => ((measurable_expPDF.comp (by fun_prop : Measurable (fun t : ℝ => t - x))).ennreal_ofReal).indicator hs
  have hcm : ∀ x : ℝ,
      ENNReal.ofReal (gammaDensity n x) *
        ∫⁻ t : ℝ, Set.indicator s (fun t => ENNReal.ofReal (expPDF (t - x))) t =
      ∫⁻ t : ℝ, ENNReal.ofReal (gammaDensity n x) *
        Set.indicator s (fun t => ENNReal.ofReal (expPDF (t - x))) t :=
    fun x => (lintegral_const_mul _ (hm_t x)).symm
  simp only [Pi.mul_apply]
  simp_rw [hcm]
  rw [lintegral_lintegral_swap (by
    have h1 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (gammaDensity n p.1)) :=
      (measurable_gammaDensity n).ennreal_ofReal.comp measurable_fst
    have h2 : Measurable (fun p : ℝ × ℝ =>
        Set.indicator s (fun t => ENNReal.ofReal (expPDF (t - p.1))) p.2) :=
      ((measurable_expPDF.comp (measurable_snd.sub measurable_fst)).ennreal_ofReal).indicator
        (hs.preimage measurable_snd)
    exact (h1.mul h2).aemeasurable)]
  rw [← lintegral_indicator hs]
  congr 1; ext t
  by_cases ht : t ∈ s
  · simp only [Set.indicator_of_mem ht]
    by_cases htpos : 0 < t
    · have hfn : ∀ x : ℝ, ENNReal.ofReal (gammaDensity n x) * ENNReal.ofReal (expPDF (t - x)) =
          Set.indicator (Set.Ioo 0 t)
            (fun x => ENNReal.ofReal (x ^ (n - 1) * Real.exp (-t) / (Nat.factorial (n - 1) : ℝ))) x := by
        intro x
        rw [← ENNReal.ofReal_mul (gammaDensity_nonneg n x)]
        simp only [gammaDensity, expPDF, Set.indicator_apply, Set.mem_Ioo]
        by_cases hx0 : 0 < x
        · by_cases hxt : x < t
          · have htx : 0 < t - x := sub_pos.mpr hxt
            simp only [hx0, hxt, htx, ↓reduceIte, and_self]
            congr 1
            have hexp : Real.exp (-x) * Real.exp (-(t - x)) = Real.exp (-t) := by
              rw [← Real.exp_add]; congr 1; ring
            calc x ^ (n - 1) * Real.exp (-x) / (Nat.factorial (n - 1) : ℝ) * Real.exp (-(t - x))
                = x ^ (n - 1) * (Real.exp (-x) * Real.exp (-(t - x))) / (Nat.factorial (n - 1) : ℝ) := by ring
              _ = x ^ (n - 1) * Real.exp (-t) / (Nat.factorial (n - 1) : ℝ) := by rw [hexp]
          · have htx : ¬ (0 < t - x) := by linarith
            simp [hx0, hxt, htx]
        · simp [hx0]
      simp_rw [hfn, lintegral_indicator measurableSet_Ioo]
      have hint : IntegrableOn (fun x : ℝ => x ^ (n - 1) * Real.exp (-t) / (Nat.factorial (n - 1) : ℝ))
          (Set.Ioo 0 t) :=
        ((continuous_id.pow (n - 1)).mul continuous_const |>.div_const _).continuousOn.integrableOn_Icc.mono_set
          Set.Ioo_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have := hx.1; positivity)]
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le htpos.le]
      have hcalc : (∫ x in (0 : ℝ)..t, x ^ (n - 1) * Real.exp (-t) / (Nat.factorial (n - 1) : ℝ)) =
          gammaDensity (n + 1) t := by
        simp only [div_eq_mul_inv, mul_assoc, intervalIntegral.integral_mul_const]
        rw [integral_pow]
        have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
        have hn1R : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hn1
        rw [hn1, zero_pow (by omega), sub_zero]
        simp only [gammaDensity, htpos, ↓reduceIte, Nat.add_sub_cancel]
        have hfact : (Nat.factorial n : ℝ) = (n : ℝ) * (Nat.factorial (n - 1) : ℝ) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
          simp [Nat.factorial_succ]
        rw [hfact, hn1R]
        field_simp
      rw [hcalc]
    · have hzero : ∀ x : ℝ,
          ENNReal.ofReal (gammaDensity n x) * ENNReal.ofReal (expPDF (t - x)) = 0 := by
        intro x
        by_cases hx0 : 0 < x
        · have htx : ¬ (0 < t - x) := by linarith
          simp [expPDF, htx]
        · simp [gammaDensity, hx0]
      simp_rw [hzero]
      simp [gammaDensity, htpos]
  · simp [Set.indicator_of_notMem ht]

/-- The sum of `n` i.i.d. `Exp(1)` random variables has law `gammaMeas n` (for `n ≥ 1`). -/
lemma map_sum_exp1_eq_gammaMeas :
    ∀ n : ℕ, 1 ≤ n →
      Measure.map (fun x : Fin n → ℝ => ∑ i, x i) (Measure.pi fun _ : Fin n => exp1) = gammaMeas n
  | 0, h => by omega
  | 1, _ => by
    have h1 : Measure.map (fun x : Fin 1 → ℝ => x 0) (Measure.pi fun _ : Fin 1 => exp1) = exp1 :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin 1 => exp1) 0).map_eq
    simpa [Fin.sum_univ_one, gammaMeas_one] using h1
  | n + 2, _ => by
    have ih := map_sum_exp1_eq_gammaMeas (n + 1) (by omega)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) (0 : Fin (n + 2))
    have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (n + 2) => exp1)
        (exp1.prod (Measure.pi fun _ : Fin (n + 1) => exp1)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => exp1) 0
    have hsum : (fun x : Fin (n + 2) → ℝ => ∑ i, x i) =
        (fun p : ℝ × ℝ => p.1 + p.2) ∘
        (Prod.map (fun y : Fin (n + 1) → ℝ => ∑ i, y i) id) ∘
        Prod.swap ∘ e := by
      ext x
      have he : e x = (x 0, fun j : Fin (n + 1) => x j.succ) := by
        ext <;> simp [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.tail]
      simp only [Function.comp_apply, he, Prod.swap_prod_mk, Prod.map_apply, id_eq,
        Fin.sum_univ_succ, add_comm]
    rw [hsum]
    have hm1 : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := by fun_prop
    have hm2 : Measurable (Prod.map (fun y : Fin (n + 1) → ℝ => ∑ i, y i) (id : ℝ → ℝ)) := by
      fun_prop
    rw [← Measure.map_map hm1 (hm2.comp (measurable_swap.comp e.measurable)),
      ← Measure.map_map hm2 (measurable_swap.comp e.measurable),
      ← Measure.map_map measurable_swap e.measurable,
      hmp.map_eq, Measure.prod_swap,
      ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      ih, Measure.map_id, map_add_gammaMeas_exp1 (n + 1) (by omega)]

/-- Centered and scaled `Gamma(n, 1)` density `g_n(y) = √n * gammaDensity n (n + √n * y)`. -/
noncomputable def gDens (n : ℕ) (y : ℝ) : ℝ :=
  Real.sqrt (n : ℝ) * gammaDensity n ((n : ℝ) + Real.sqrt (n : ℝ) * y)

lemma gDens_nonneg (n : ℕ) (y : ℝ) : 0 ≤ gDens n y :=
  mul_nonneg (Real.sqrt_nonneg _) (gammaDensity_nonneg n _)

lemma measurable_gDens (n : ℕ) : Measurable (gDens n) :=
  measurable_const.mul ((measurable_gammaDensity n).comp
    (measurable_const.add (measurable_const.mul measurable_id)))

/-- 1D normalized sum law `(∑_{i=1}^n (E_i - 1)) / √n`. -/
noncomputable def μ1n (n : ℕ) : Measure ℝ :=
  volume.withDensity (fun y => ENNReal.ofReal (gDens n y))

lemma map_center_scale_gammaMeas (n : ℕ) (hn : 1 ≤ n) :
    Measure.map (fun s : ℝ => (Real.sqrt (n : ℝ))⁻¹ * (s - (n : ℝ))) (gammaMeas n) = μ1n n := by
  have hsn : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hcs_meas : Measurable (fun s : ℝ => (Real.sqrt (n : ℝ))⁻¹ * (s - (n : ℝ))) := by fun_prop
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply hcs_meas hS,
    gammaMeas, withDensity_apply _ (hS.preimage hcs_meas),
    μ1n, withDensity_apply _ hS]
  rw [← lintegral_indicator (hS.preimage hcs_meas), ← lintegral_indicator hS]
  have h1 := lintegral_add_left_eq_self (μ := volume)
    (fun s : ℝ => Set.indicator ((fun s => (Real.sqrt (n : ℝ))⁻¹ * (s - (n : ℝ))) ⁻¹' S)
      (fun s => ENNReal.ofReal (gammaDensity n s)) s) (n : ℝ)
  rw [← h1]
  have hmul_meas : Measurable (fun y : ℝ => Real.sqrt (n : ℝ) * y) := by fun_prop
  have hmap_mul : Measure.map (fun y : ℝ => Real.sqrt (n : ℝ) * y) volume =
      ENNReal.ofReal (Real.sqrt (n : ℝ))⁻¹ • (volume : Measure ℝ) := by
    refine Measure.ext fun t ht => ?_
    rw [Measure.map_apply hmul_meas ht, Measure.smul_apply, smul_eq_mul]
    have hpre : (fun y : ℝ => Real.sqrt (n : ℝ) * y) ⁻¹' t = (Real.sqrt (n : ℝ))⁻¹ • t := by
      ext y
      simp only [Set.mem_preimage, Set.mem_smul_set, smul_eq_mul]
      constructor
      · intro hy; exact ⟨Real.sqrt (n : ℝ) * y, hy, by field_simp [ne_of_gt hsn]⟩
      · rintro ⟨z, hz, rfl⟩; simpa [mul_inv_cancel_left₀ (ne_of_gt hsn)] using hz
    rw [hpre, Measure.addHaar_smul, Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr hsn)]
  have h3 : (∫⁻ y : ℝ, Set.indicator ((fun s => (Real.sqrt (n : ℝ))⁻¹ * (s - (n : ℝ))) ⁻¹' S)
      (fun s => ENNReal.ofReal (gammaDensity n s)) ((n : ℝ) + Real.sqrt (n : ℝ) * y)) =
      ENNReal.ofReal (Real.sqrt (n : ℝ))⁻¹ *
        ∫⁻ u : ℝ, Set.indicator ((fun s => (Real.sqrt (n : ℝ))⁻¹ * (s - (n : ℝ))) ⁻¹' S)
          (fun s => ENNReal.ofReal (gammaDensity n s)) ((n : ℝ) + u) := by
    have hmeas_f : Measurable (fun u : ℝ =>
        Set.indicator ((fun s => (Real.sqrt (n : ℝ))⁻¹ * (s - (n : ℝ))) ⁻¹' S)
          (fun s => ENNReal.ofReal (gammaDensity n s)) ((n : ℝ) + u)) :=
      ((measurable_gammaDensity n).ennreal_ofReal.indicator (hS.preimage hcs_meas)).comp
        (by fun_prop : Measurable (fun u : ℝ => (n : ℝ) + u))
    rw [← lintegral_map hmeas_f hmul_meas, hmap_mul,
      lintegral_smul_measure, smul_eq_mul]
  have h4 : (∫⁻ u : ℝ, Set.indicator ((fun s => (Real.sqrt (n : ℝ))⁻¹ * (s - (n : ℝ))) ⁻¹' S)
      (fun s => ENNReal.ofReal (gammaDensity n s)) ((n : ℝ) + u)) =
      ENNReal.ofReal (Real.sqrt (n : ℝ)) *
        ∫⁻ y : ℝ, Set.indicator ((fun s => (Real.sqrt (n : ℝ))⁻¹ * (s - (n : ℝ))) ⁻¹' S)
          (fun s => ENNReal.ofReal (gammaDensity n s)) ((n : ℝ) + Real.sqrt (n : ℝ) * y) := by
    rw [h3, ← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt hsn), mul_inv_cancel₀ (ne_of_gt hsn),
      ENNReal.ofReal_one, one_mul]
  rw [h4, ← lintegral_const_mul _ (by
    exact ((measurable_gammaDensity n).comp (by fun_prop)).ennreal_ofReal.indicator
      ((hS.preimage hcs_meas).preimage (by fun_prop)))]
  congr 1; ext y
  by_cases hy : y ∈ S <;>
    simp [add_sub_cancel_left, inv_mul_cancel_left₀ (ne_of_gt hsn),
      hy, gDens, ENNReal.ofReal_mul (le_of_lt hsn)]

lemma normalizedSum_μ₁_eq_μ1n (n : ℕ) (hn : 1 ≤ n) :
    Measure.map (fun x : Fin n → ℝ => (Real.sqrt (n : ℝ))⁻¹ * (∑ i, x i))
      (Measure.pi fun _ : Fin n => μ₁) = μ1n n := by
  have hpi : (Measure.pi fun _ : Fin n => μ₁) =
      Measure.map (fun x : Fin n → ℝ => fun i => x i - 1) (Measure.pi fun _ : Fin n => exp1) := by
    symm
    exact Measure.pi_map_pi (fun _ => (by fun_prop : Measurable (fun x : ℝ => x - 1)).aemeasurable)
  rw [hpi, Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : ((fun x : Fin n → ℝ => (Real.sqrt (n : ℝ))⁻¹ * ∑ i, x i) ∘
      fun x : Fin n → ℝ => fun i => x i - 1) =
      (fun s : ℝ => (Real.sqrt (n : ℝ))⁻¹ * (s - (n : ℝ))) ∘
      (fun x : Fin n → ℝ => ∑ i, x i) := by
    ext x
    simp [Finset.sum_sub_distrib]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_sum_exp1_eq_gammaMeas n hn, map_center_scale_gammaMeas n hn]

/-- Shuffling `(A × B) × (C × D) ≃ᵐ (A × C) × (B × D)` preserves product measures. -/
lemma measurePreserving_shuffle {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μA : Measure A) (μB : Measure B) (μC : Measure C) (μD : Measure D)
    [SFinite μA] [SFinite μB] [SFinite μC] [SFinite μD] :
    MeasurePreserving (fun p : (A × B) × (C × D) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μA.prod μB).prod (μC.prod μD)) ((μA.prod μC).prod (μB.prod μD)) := by
  have h1 := measurePreserving_prodAssoc μA μB (μC.prod μD)
  have h2 := (MeasurePreserving.id μA).prod (measurePreserving_prodAssoc μB μC μD).symm
  have h3 := (MeasurePreserving.id μA).prod
    ((Measure.measurePreserving_swap (μ := μB) (ν := μC)).prod (MeasurePreserving.id μD))
  have h4 := (MeasurePreserving.id μA).prod (measurePreserving_prodAssoc μC μB μD)
  have h5 := (measurePreserving_prodAssoc μA μC (μB.prod μD)).symm
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

/-- Helper: product of two `Measure.pi` equals `Measure.pi` of product measures. -/
lemma map_zip_pi_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν₁ : Measure α) (ν₂ : Measure β) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    ∀ n : ℕ,
      Measure.map (fun p : (Fin n → α) × (Fin n → β) => fun i : Fin n => (p.1 i, p.2 i))
        ((Measure.pi fun _ : Fin n => ν₁).prod (Measure.pi fun _ : Fin n => ν₂)) =
      Measure.pi fun _ : Fin n => ν₁.prod ν₂
  | 0 => by
    refine Measure.ext fun s _ => ?_
    have hsub : Subsingleton (Fin 0 → α × β) := inferInstance
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · simp
    · have hs : s = Set.univ := Set.eq_univ_of_forall fun y => (Subsingleton.elim y x) ▸ hx
      subst hs
      rw [Measure.map_apply (by measurability) MeasurableSet.univ, Set.preimage_univ,
        measure_univ, measure_univ]
  | n + 1 => by
    have ih := map_zip_pi_prod ν₁ ν₂ n
    let eA := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) (0 : Fin (n + 1))
    let eB := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => β) (0 : Fin (n + 1))
    let eAB := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α × β) (0 : Fin (n + 1))
    have hA : MeasurePreserving eA (Measure.pi fun _ : Fin (n + 1) => ν₁)
        (ν₁.prod (Measure.pi fun _ : Fin n => ν₁)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν₁) 0
    have hB : MeasurePreserving eB (Measure.pi fun _ : Fin (n + 1) => ν₂)
        (ν₂.prod (Measure.pi fun _ : Fin n => ν₂)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν₂) 0
    have hAB : MeasurePreserving eAB.symm
        ((ν₁.prod ν₂).prod (Measure.pi fun _ : Fin n => ν₁.prod ν₂))
        (Measure.pi fun _ : Fin (n + 1) => ν₁.prod ν₂) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν₁.prod ν₂) 0).symm
    have hshuf := measurePreserving_shuffle ν₁ (Measure.pi fun _ : Fin n => ν₁)
      ν₂ (Measure.pi fun _ : Fin n => ν₂)
    let zipN : (Fin n → α) × (Fin n → β) → (Fin n → α × β) := fun p i => (p.1 i, p.2 i)
    have hzipN_meas : Measurable zipN :=
      measurable_pi_lambda _ fun i =>
        ((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd)
    have hzipN : MeasurePreserving (Prod.map (id : α × β → α × β) zipN)
        ((ν₁.prod ν₂).prod ((Measure.pi fun _ : Fin n => ν₁).prod (Measure.pi fun _ : Fin n => ν₂)))
        ((ν₁.prod ν₂).prod (Measure.pi fun _ : Fin n => ν₁.prod ν₂)) :=
      (MeasurePreserving.id (ν₁.prod ν₂)).prod ⟨hzipN_meas, ih⟩
    have htot := hAB.comp (hzipN.comp (hshuf.comp (hA.prod hB)))
    have hfun : (fun p : (Fin (n + 1) → α) × (Fin (n + 1) → β) => fun i : Fin (n + 1) => (p.1 i, p.2 i)) =
        (eAB.symm ∘ Prod.map id zipN ∘
          (fun p : (α × (Fin n → α)) × (β × (Fin n → β)) => ((p.1.1, p.2.1), (p.1.2, p.2.2))) ∘
          Prod.map eA eB) := by
      ext p i
      · refine Fin.cases ?_ (fun j => ?_) i <;>
          simp [eA, eB, eAB, zipN, MeasurableEquiv.piFinSuccAbove_apply,
            MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.tail]
      · refine Fin.cases ?_ (fun j => ?_) i <;>
          simp [eA, eB, eAB, zipN, MeasurableEquiv.piFinSuccAbove_apply,
            MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.tail]
    rw [hfun]
    exact htot.map_eq

/-- Exact law of `normalizedSum μ2 n`: product of two independent `μ1n n` pushed to `Vec 2`. -/
lemma normalizedSum_μ2_eq (n : ℕ) (hn : 1 ≤ n) :
    normalizedSum μ2 n = Measure.map toVec2 ((μ1n n).prod (μ1n n)) := by
  unfold normalizedSum
  let split : ((Fin n → ℝ) × (Fin n → ℝ)) → (Fin n → Vec 2) :=
    fun p i => toVec2 (p.1 i, p.2 i)
  have hsplit_meas : Measurable split := by fun_prop
  have hpi_eq : Measure.map split ((Measure.pi fun _ : Fin n => μ₁).prod (Measure.pi fun _ : Fin n => μ₁)) =
      Measure.pi fun _ : Fin n => μ2 := by
    have h1 : split = (fun f : Fin n → ℝ × ℝ => fun i => toVec2 (f i)) ∘
        (fun p : (Fin n → ℝ) × (Fin n → ℝ) => fun i => (p.1 i, p.2 i)) := rfl
    rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), map_zip_pi_prod μ₁ μ₁ n]
    exact Measure.pi_map_pi (fun _ : Fin n => toVec2.measurable.aemeasurable)
  rw [← hpi_eq, Measure.map_map (by fun_prop) hsplit_meas]
  have hcomp : ((fun x : Fin n → Vec 2 => (Real.sqrt (n : ℝ))⁻¹ • ∑ i : Fin n, x i) ∘ split) =
      toVec2 ∘ Prod.map
        (fun x : Fin n → ℝ => (Real.sqrt (n : ℝ))⁻¹ * ∑ i, x i)
        (fun x : Fin n → ℝ => (Real.sqrt (n : ℝ))⁻¹ * ∑ i, x i) := by
    ext p i
    fin_cases i <;> dsimp only
    · simp [split, toVec2_apply_zero, smul_eq_mul]
    · simp [split, toVec2_apply_one, smul_eq_mul]
  rw [hcomp, ← Measure.map_map toVec2.measurable (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    normalizedSum_μ₁_eq_μ1n n hn]

/-! ## Section 3: 1D Gaussian & Gamma CDFs and the Quantile Map `Tn` -/

/-- Standard 1D Gaussian density `φ(z) = (2π)^{-1/2} exp(-z² / 2)`. -/
noncomputable def φ (z : ℝ) : ℝ := gaussianPDFReal 0 1 z

lemma φ_eq (z : ℝ) : φ z = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) := by
  simp [φ, gaussianPDFReal]

lemma φ_pos (z : ℝ) : 0 < φ z := gaussianPDFReal_pos 0 1 z one_ne_zero

lemma φ_nonneg (z : ℝ) : 0 ≤ φ z := (φ_pos z).le

lemma continuous_φ : Continuous φ := by
  have : φ = fun z => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) := funext φ_eq
  rw [this]; fun_prop

lemma integrable_φ : Integrable φ := integrable_gaussianPDFReal 0 1

lemma integral_φ : ∫ t, φ t = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero

lemma hasDerivAt_φ (z : ℝ) : HasDerivAt φ (-z * φ z) z := by
  have h1 : φ = fun t => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := funext φ_eq
  rw [h1]
  have hd : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-z) z :=
    (((hasDerivAt_pow 2 z).neg.div_const 2).congr_deriv (by ring))
  have he := hd.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  refine he.congr_deriv ?_
  dsimp only; ring

/-- Polynomial times Gaussian tail `|t|^k * exp(-c * t^2)` is integrable on `ℝ` for `c > 0`. -/
lemma integrable_abs_pow_mul_exp_neg_sq (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => |t| ^ k * Real.exp (-c * t ^ 2)) := by
  have hdom : ∀ t : ℝ, ‖|t| ^ k * Real.exp (-c * t ^ 2)‖ ≤
      Real.exp (1 / (4 * c)) * (|t| ^ k * Real.exp (-|t|)) := by
    intro t
    rw [Real.norm_of_nonneg (by positivity)]
    have hsq : -c * t ^ 2 ≤ 1 / (4 * c) - |t| := by
      have h1 : 0 ≤ c * (|t| - 1 / (2 * c)) ^ 2 := by positivity
      have h2 : |t| ^ 2 = t ^ 2 := sq_abs t
      have hne : (4 * c) ≠ 0 := by positivity
      have h3 : c * (|t| - 1 / (2 * c)) ^ 2 = c * t ^ 2 - |t| + 1 / (4 * c) := by
        rw [← h2]; field_simp; ring
      linarith
    calc |t| ^ k * Real.exp (-c * t ^ 2)
        ≤ |t| ^ k * Real.exp (1 / (4 * c) - |t|) := by gcongr
      _ = |t| ^ k * (Real.exp (1 / (4 * c)) * Real.exp (-|t|)) := by
          rw [sub_eq_add_neg, Real.exp_add]
      _ = Real.exp (1 / (4 * c)) * (|t| ^ k * Real.exp (-|t|)) := by ring
  have hint_pos : IntegrableOn (fun t : ℝ => |t| ^ k * Real.exp (-|t|)) (Set.Ioi 0) := by
    refine (integrableOn_pow_mul_exp_neg k).congr_fun (fun t ht => ?_) measurableSet_Ioi
    rw [abs_of_pos (Set.mem_Ioi.mp ht)]
  have hint_nonpos : IntegrableOn (fun t : ℝ => |t| ^ k * Real.exp (-|t|)) (Set.Iic 0) := by
    have hind_pos : Integrable (Set.indicator (Set.Ioi (0 : ℝ))
        (fun t : ℝ => |t| ^ k * Real.exp (-|t|))) :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hint_pos
    have hind_neg : Integrable (fun t : ℝ => Set.indicator (Set.Ioi (0 : ℝ))
        (fun u : ℝ => |u| ^ k * Real.exp (-|u|)) (-t)) := hind_pos.comp_neg
    have h0 : IntegrableOn (fun t : ℝ => |t| ^ k * Real.exp (-|t|)) (Set.Iio 0) := by
      rw [← integrable_indicator_iff measurableSet_Iio]
      refine hind_neg.congr (ae_of_all _ fun t => ?_)
      by_cases ht : t < 0
      · have ht' : 0 < -t := by linarith
        simp [Set.indicator_of_mem (Set.mem_Iio.mpr ht), Set.indicator_of_mem (Set.mem_Ioi.mpr ht'), abs_neg]
      · have ht' : ¬ (0 < -t) := by linarith
        simp [Set.indicator_of_notMem (show t ∉ Set.Iio (0 : ℝ) from ht),
          Set.indicator_of_notMem (show -t ∉ Set.Ioi (0 : ℝ) from ht')]
    have hIic : Set.Iic (0 : ℝ) = Set.Iio 0 ∪ {0} := Set.Iio_union_right.symm
    rw [hIic]
    exact h0.union (integrableOn_singleton (hx := by simp))
  have hint_abs : Integrable (fun t : ℝ => |t| ^ k * Real.exp (-|t|)) := by
    rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 from
      Set.Iic_union_Ioi.symm]
    exact hint_nonpos.union hint_pos
  exact (hint_abs.const_mul (Real.exp (1 / (4 * c)))).mono' (by fun_prop) (ae_of_all _ hdom)

lemma integrable_abs_pow_mul_φ (k : ℕ) : Integrable (fun t : ℝ => |t| ^ k * φ t) := by
  have h : (fun t : ℝ => |t| ^ k * φ t) =
      fun t => (Real.sqrt (2 * Real.pi))⁻¹ * (|t| ^ k * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by
    ext t; rw [φ_eq]; ring_nf
  rw [h]
  exact (integrable_abs_pow_mul_exp_neg_sq k (by norm_num)).const_mul _

/-- Standard 1D Gaussian CDF `Φ(z) = ∫_{-∞}^z φ(t) dt`. -/
noncomputable def Φ (z : ℝ) : ℝ := ∫ t in Set.Iic z, φ t

lemma gaussianReal_Iic_eq_ofReal_Φ (z : ℝ) :
    gaussianReal 0 1 (Set.Iic z) = ENNReal.ofReal (Φ z) :=
  gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Iic z)

lemma Φ_sub_Φ {a b : ℝ} (hab : a ≤ b) :
    Φ b - Φ a = ∫ t in a..b, φ t := by
  have hsplit : Set.Iic b = Set.Iic a ∪ Set.Ioc a b := (Set.Iic_union_Ioc_eq_Iic hab).symm
  have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) :=
    Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1 h2.1
  have hadd : ∫ t in Set.Iic b, φ t = (∫ t in Set.Iic a, φ t) + ∫ t in Set.Ioc a b, φ t := by
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc integrable_φ.integrableOn
      integrable_φ.integrableOn]
  rw [Φ, Φ, hadd, intervalIntegral.integral_of_le hab]
  ring

lemma hasDerivAt_Φ (z : ℝ) : HasDerivAt Φ (φ z) z := by
  have h1 : HasDerivAt (fun x : ℝ => Φ (z - 1) + ∫ t in (z - 1)..x, φ t) (φ z) z := by
    have hi := intervalIntegral.integral_hasDerivAt_right
      (continuous_φ.intervalIntegrable (z - 1) z)
      (continuous_φ.stronglyMeasurableAtFilter _ _) continuous_φ.continuousAt
    simpa using hi.const_add (Φ (z - 1))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ge_nhds (by linarith : z - 1 < z)] with x hx
  linarith [Φ_sub_Φ hx]

lemma continuous_Φ : Continuous Φ := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_Φ z).continuousAt

lemma strictMono_Φ : StrictMono Φ :=
  strictMono_of_deriv_pos fun z => by rw [(hasDerivAt_Φ z).deriv]; exact φ_pos z

lemma tendsto_Φ_atBot : Tendsto Φ atBot (nhds 0) := by
  have h0 : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) := by simp
  rw [h0]
  have hrew : Φ = fun z => ∫ t, (Set.Iic z).indicator φ t := by
    ext z; rw [Φ, integral_indicator measurableSet_Iic]
  rw [hrew]
  refine tendsto_integral_filter_of_dominated_convergence φ
    (Eventually.of_forall fun z => (continuous_φ.aestronglyMeasurable.indicator measurableSet_Iic))
    (Eventually.of_forall fun z => ae_of_all _ fun t => by
      simp only [Set.indicator_apply, Set.mem_Iic]
      split_ifs
      · rw [Real.norm_of_nonneg (φ_nonneg t)]
      · simp [φ_nonneg t])
    integrable_φ (ae_of_all _ fun t => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_lt_atBot t] with z hz
  exact (Set.indicator_of_notMem (show t ∉ Set.Iic z from not_le.mpr hz) φ).symm

lemma tendsto_Φ_atTop : Tendsto Φ atTop (nhds 1) := by
  rw [← integral_φ]
  have hrew : Φ = fun z => ∫ t, (Set.Iic z).indicator φ t := by
    ext z; rw [Φ, integral_indicator measurableSet_Iic]
  rw [hrew]
  refine tendsto_integral_filter_of_dominated_convergence φ
    (Eventually.of_forall fun z => (continuous_φ.aestronglyMeasurable.indicator measurableSet_Iic))
    (Eventually.of_forall fun z => ae_of_all _ fun t => by
      simp only [Set.indicator_apply, Set.mem_Iic]
      split_ifs
      · rw [Real.norm_of_nonneg (φ_nonneg t)]
      · simp [φ_nonneg t])
    integrable_φ (ae_of_all _ fun t => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop t] with z hz
  simp [Set.indicator_of_mem (Set.mem_Iic.mpr hz)]

lemma Φ_pos (z : ℝ) : 0 < Φ z := by
  have hle : ∀ y ≤ z, 0 ≤ Φ y := fun y _ =>
    setIntegral_nonneg measurableSet_Iic fun t _ => φ_nonneg t
  have hlt : Φ (z - 1) < Φ z := strictMono_Φ (by linarith)
  linarith [hle (z - 1) (by linarith)]

lemma Φ_lt_one (z : ℝ) : Φ z < 1 := by
  have hle : ∀ y, Φ y ≤ 1 := fun y => by
    rw [← integral_φ, Φ]
    exact setIntegral_le_integral integrable_φ (ae_of_all _ φ_nonneg)
  have hlt : Φ z < Φ (z + 1) := strictMono_Φ (by linarith)
  linarith [hle (z + 1)]

lemma Φ_mem_Ioo (z : ℝ) : Φ z ∈ Set.Ioo (0 : ℝ) 1 := ⟨Φ_pos z, Φ_lt_one z⟩

lemma Φ_exists_unique {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) : ∃! z : ℝ, Φ z = u := by
  obtain ⟨a, ha⟩ := (tendsto_Φ_atBot.eventually (gt_mem_nhds hu.1)).exists
  obtain ⟨b, hb⟩ := (tendsto_Φ_atTop.eventually (lt_mem_nhds hu.2)).exists
  have hab : a ≤ b := by
    by_contra h
    push Not at h
    linarith [strictMono_Φ h]
  have hmem : u ∈ Set.Icc (Φ a) (Φ b) := ⟨ha.le, hb.le⟩
  obtain ⟨z, _, hz⟩ := intermediate_value_Icc hab continuous_Φ.continuousOn hmem
  exact ⟨z, hz, fun z' hz' => strictMono_Φ.injective (hz'.trans hz.symm)⟩

/-- Inverse Gaussian CDF `Φ⁻¹ : (0, 1) → ℝ` (extended by `0` outside `(0, 1)`). -/
noncomputable def Φ_inv (u : ℝ) : ℝ :=
  if h : u ∈ Set.Ioo (0 : ℝ) 1 then (Φ_exists_unique h).choose else 0

lemma Φ_Φ_inv {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) : Φ (Φ_inv u) = u := by
  simp only [Φ_inv, dif_pos hu]
  exact (Φ_exists_unique hu).choose_spec.1

lemma Φ_inv_Φ (z : ℝ) : Φ_inv (Φ z) = z :=
  strictMono_Φ.injective (Φ_Φ_inv (Φ_mem_Ioo z))

lemma strictMonoOn_Φ_inv : StrictMonoOn Φ_inv (Set.Ioo (0 : ℝ) 1) := by
  intro u hu v hv huv
  by_contra h
  push Not at h
  have := strictMono_Φ.monotone h
  rw [Φ_Φ_inv hu, Φ_Φ_inv hv] at this
  linarith

lemma continuousAt_Φ_inv {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) : ContinuousAt Φ_inv u := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set z := Φ_inv u
  have hz : Φ z = u := Φ_Φ_inv hu
  have h1 : Φ (z - ε / 2) < u := hz ▸ strictMono_Φ (by linarith)
  have h2 : u < Φ (z + ε / 2) := hz ▸ strictMono_Φ (by linarith)
  set δ := min (min (u - Φ (z - ε / 2)) (Φ (z + ε / 2) - u)) (min u (1 - u))
  have hδ : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (lt_min hu.1 (by linarith [hu.2]))
  refine ⟨δ, hδ, fun v hv => ?_⟩
  rw [Real.dist_eq] at hv ⊢
  have hv_mem : v ∈ Set.Ioo (0 : ℝ) 1 := by
    have hδ1 : δ ≤ u := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ2 : δ ≤ 1 - u := le_trans (min_le_right _ _) (min_le_right _ _)
    constructor <;> linarith [(abs_lt.mp hv).1, (abs_lt.mp hv).2]
  have hδ3 : δ ≤ u - Φ (z - ε / 2) := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ4 : δ ≤ Φ (z + ε / 2) - u := le_trans (min_le_left _ _) (min_le_right _ _)
  have hlo : Φ (z - ε / 2) < Φ (Φ_inv v) := by
    rw [Φ_Φ_inv hv_mem]; linarith [(abs_lt.mp hv).1]
  have hhi : Φ (Φ_inv v) < Φ (z + ε / 2) := by
    rw [Φ_Φ_inv hv_mem]; linarith [(abs_lt.mp hv).2]
  have hlo' : z - ε / 2 < Φ_inv v := strictMono_Φ.lt_iff_lt.mp hlo
  have hhi' : Φ_inv v < z + ε / 2 := strictMono_Φ.lt_iff_lt.mp hhi
  rw [abs_lt]
  constructor <;> linarith

lemma hasDerivAt_Φ_inv {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt Φ_inv (φ (Φ_inv u))⁻¹ u := by
  have hfg : ∀ᶠ v in nhds u, Φ (Φ_inv v) = v := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    exact Φ_Φ_inv hv
  have hderiv := hasDerivAt_Φ (Φ_inv u)
  exact HasDerivAt.of_local_left_inverse (continuousAt_Φ_inv hu)
    (by simpa [Φ_Φ_inv hu] using hderiv) (ne_of_gt (φ_pos _)) hfg

lemma measurable_Φ_inv : Measurable Φ_inv := by
  classical
  have hcont : ContinuousOn Φ_inv (Set.Ioo (0 : ℝ) 1) :=
    fun u hu => (continuousAt_Φ_inv hu).continuousWithinAt
  refine measurable_of_isOpen fun U hU => ?_
  have hpre : Φ_inv ⁻¹' U = (Set.Ioo (0 : ℝ) 1 ∩ Φ_inv ⁻¹' U) ∪
      ((Set.Ioo (0 : ℝ) 1)ᶜ ∩ if (0 : ℝ) ∈ U then Set.univ else ∅) := by
    ext u
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
    · simp [hu]
    · have h0 : Φ_inv u = 0 := dif_neg hu
      by_cases h0U : (0 : ℝ) ∈ U <;> simp [hu, h0, h0U]
  rw [hpre]
  refine (hcont.isOpen_inter_preimage isOpen_Ioo hU).measurableSet.union ?_
  refine measurableSet_Ioo.compl.inter ?_
  split_ifs
  · exact MeasurableSet.univ
  · exact MeasurableSet.empty

/-- Probability measure and integrability of `gDens n` for `n ≥ 1`. -/
lemma isProbabilityMeasure_μ1n (n : ℕ) (hn : 1 ≤ n) : IsProbabilityMeasure (μ1n n) := by
  rw [← normalizedSum_μ₁_eq_μ1n n hn]
  exact Measure.isProbabilityMeasure_map (by fun_prop)

lemma lintegral_gDens (n : ℕ) (hn : 1 ≤ n) :
    ∫⁻ t, ENNReal.ofReal (gDens n t) = 1 := by
  have := isProbabilityMeasure_μ1n n hn
  have h := measure_univ (μ := μ1n n)
  rw [μ1n, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  exact h

lemma integrable_gDens (n : ℕ) (hn : 1 ≤ n) : Integrable (gDens n) := by
  refine ⟨(measurable_gDens n).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun t => ‖gDens n t‖ₑ) = fun t => ENNReal.ofReal (gDens n t) := by
    ext t; rw [← ofReal_norm, Real.norm_of_nonneg (gDens_nonneg n t)]
  rw [heq, lintegral_gDens n hn]
  exact ENNReal.one_lt_top

lemma integral_gDens (n : ℕ) (hn : 1 ≤ n) : ∫ t, gDens n t = 1 := by
  have h := ofReal_integral_eq_lintegral_ofReal (integrable_gDens n hn)
    (ae_of_all _ (gDens_nonneg n))
  rw [lintegral_gDens n hn] at h
  have hnn : 0 ≤ ∫ t, gDens n t := integral_nonneg (gDens_nonneg n)
  exact (ENNReal.ofReal_eq_one.mp h)

lemma gDens_pos (n : ℕ) (hn : 1 ≤ n) {y : ℝ} (hy : -Real.sqrt (n : ℝ) < y) :
    0 < gDens n y := by
  have hsn : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have harg : 0 < (n : ℝ) + Real.sqrt (n : ℝ) * y := by
    have h1 : Real.sqrt (n : ℝ) * (-Real.sqrt (n : ℝ)) < Real.sqrt (n : ℝ) * y :=
      mul_lt_mul_of_pos_left hy hsn
    have h2 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg n)
    linarith
  simp only [gDens, gammaDensity, harg, ↓reduceIte]
  positivity

lemma gDens_eq_zero_of_le (n : ℕ) {y : ℝ} (hy : y ≤ -Real.sqrt (n : ℝ)) :
    gDens n y = 0 := by
  have harg : ¬ (0 < (n : ℝ) + Real.sqrt (n : ℝ) * y) := by
    have h1 : Real.sqrt (n : ℝ) * y ≤ Real.sqrt (n : ℝ) * (-Real.sqrt (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hy (Real.sqrt_nonneg _)
    have h2 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg n)
    linarith
  simp [gDens, gammaDensity, harg]

lemma continuousOn_gDens (n : ℕ) (hn : 1 ≤ n) :
    ContinuousOn (gDens n) (Set.Ioi (-Real.sqrt (n : ℝ))) := by
  have hsn : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have heq : Set.EqOn (gDens n)
      (fun y => Real.sqrt (n : ℝ) *
        (((n : ℝ) + Real.sqrt (n : ℝ) * y) ^ (n - 1) *
          Real.exp (-((n : ℝ) + Real.sqrt (n : ℝ) * y)) / (Nat.factorial (n - 1) : ℝ)))
      (Set.Ioi (-Real.sqrt (n : ℝ))) := by
    intro y hy
    have harg : 0 < (n : ℝ) + Real.sqrt (n : ℝ) * y := by
      have h1 := mul_lt_mul_of_pos_left (Set.mem_Ioi.mp hy) hsn
      have h2 := Real.mul_self_sqrt (Nat.cast_nonneg n)
      linarith
    simp [gDens, gammaDensity, harg]
  exact ContinuousOn.congr (by fun_prop) heq

/-- CDF of the normalized 1D Gamma sum: `Fn n y = ∫_{-∞}^y gDens n t dt`. -/
noncomputable def Fn (n : ℕ) (y : ℝ) : ℝ := ∫ t in Set.Iic y, gDens n t

lemma μ1n_Iic_eq_ofReal_Fn (n : ℕ) (hn : 1 ≤ n) (y : ℝ) :
    μ1n n (Set.Iic y) = ENNReal.ofReal (Fn n y) := by
  rw [μ1n, withDensity_apply _ measurableSet_Iic, Fn,
    ofReal_integral_eq_lintegral_ofReal (integrable_gDens n hn).integrableOn
      (ae_of_all _ (gDens_nonneg n))]

lemma Fn_eq_zero_of_le (n : ℕ) {y : ℝ} (hy : y ≤ -Real.sqrt (n : ℝ)) : Fn n y = 0 := by
  rw [Fn]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  exact gDens_eq_zero_of_le n (le_trans (Set.mem_Iic.mp ht) hy)

lemma Fn_sub_Fn (n : ℕ) (hn : 1 ≤ n) {a b : ℝ} (hab : a ≤ b) :
    Fn n b - Fn n a = ∫ t in a..b, gDens n t := by
  have hsplit : Set.Iic b = Set.Iic a ∪ Set.Ioc a b := (Set.Iic_union_Ioc_eq_Iic hab).symm
  have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) :=
    Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1 h2.1
  have hadd : ∫ t in Set.Iic b, gDens n t =
      (∫ t in Set.Iic a, gDens n t) + ∫ t in Set.Ioc a b, gDens n t := by
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc
      (integrable_gDens n hn).integrableOn (integrable_gDens n hn).integrableOn]
  rw [Fn, Fn, hadd, intervalIntegral.integral_of_le hab]
  ring

lemma mono_Fn (n : ℕ) (hn : 1 ≤ n) : Monotone (Fn n) := by
  intro a b hab
  have h := Fn_sub_Fn n hn hab
  have hnn : 0 ≤ ∫ t in a..b, gDens n t :=
    intervalIntegral.integral_nonneg hab fun t _ => gDens_nonneg n t
  linarith

lemma strictMonoOn_Fn (n : ℕ) (hn : 1 ≤ n) :
    StrictMonoOn (Fn n) (Set.Ici (-Real.sqrt (n : ℝ))) := by
  intro a ha b hb hab
  have hsub := Fn_sub_Fn n hn hab.le
  let m := (a + b) / 2
  have hm1 : a < m := by simp only [m]; linarith
  have hm2 : m < b := by simp only [m]; linarith
  have hm_gt : -Real.sqrt (n : ℝ) < m := lt_of_le_of_lt (Set.mem_Ici.mp ha) hm1
  have hpos_m : 0 < gDens n m := gDens_pos n hn hm_gt
  have hcont_m : ContinuousAt (gDens n) m :=
    (continuousOn_gDens n hn).continuousAt (isOpen_Ioi.mem_nhds hm_gt)
  have hsub_int : ∫ t in m..b, gDens n t ≤ ∫ t in a..b, gDens n t := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((integrable_gDens n hn).intervalIntegrable (a := a) (b := m))
      ((integrable_gDens n hn).intervalIntegrable (a := m) (b := b))
    have hnn : 0 ≤ ∫ t in a..m, gDens n t :=
      intervalIntegral.integral_nonneg hm1.le fun t _ => gDens_nonneg n t
    linarith
  have hpos_int : 0 < ∫ t in m..b, gDens n t := by
    refine intervalIntegral.integral_pos hm2 ?_ (fun t _ => gDens_nonneg n t)
      ⟨m, Set.left_mem_Icc.mpr hm2.le, hpos_m⟩
    exact (continuousOn_gDens n hn).mono fun t ht => lt_of_lt_of_le hm_gt ht.1
  linarith

lemma continuous_Fn (n : ℕ) (hn : 1 ≤ n) : Continuous (Fn n) := by
  rw [continuous_iff_continuousAt]
  intro y
  have hrew : Fn n = fun x => ∫ t, (Set.Iic x).indicator (gDens n) t := by
    ext x; rw [Fn, integral_indicator measurableSet_Iic]
  rw [hrew]
  refine continuousAt_of_dominated
    (bound := gDens n)
    (Eventually.of_forall fun x =>
      ((measurable_gDens n).aestronglyMeasurable.indicator measurableSet_Iic))
    (Eventually.of_forall fun x => ae_of_all _ fun t => by
      simp only [Set.indicator_apply, Set.mem_Iic]
      split_ifs
      · rw [Real.norm_of_nonneg (gDens_nonneg n t)]
      · simp [gDens_nonneg n t])
    (integrable_gDens n hn) ?_
  have hae : ∀ᵐ t : ℝ, t ≠ y := by
    rw [ae_iff]; simp
  filter_upwards [hae] with t ht
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · rw [ContinuousAt, Set.indicator_of_mem (Set.mem_Iic.mpr hlt.le)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_nhds hlt] with x hx
    exact (Set.indicator_of_mem (Set.mem_Iic.mpr hx.le) (gDens n)).symm
  · rw [ContinuousAt, Set.indicator_of_notMem (show t ∉ Set.Iic y from not_le.mpr hgt)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_nhds hgt] with x hx
    exact (Set.indicator_of_notMem (show t ∉ Set.Iic x from not_le.mpr hx) (gDens n)).symm

lemma tendsto_Fn_atTop (n : ℕ) (hn : 1 ≤ n) : Tendsto (Fn n) atTop (nhds 1) := by
  rw [← integral_gDens n hn]
  have hrew : Fn n = fun y => ∫ t, (Set.Iic y).indicator (gDens n) t := by
    ext y; rw [Fn, integral_indicator measurableSet_Iic]
  rw [hrew]
  refine tendsto_integral_filter_of_dominated_convergence (gDens n)
    (Eventually.of_forall fun y =>
      ((measurable_gDens n).aestronglyMeasurable.indicator measurableSet_Iic))
    (Eventually.of_forall fun y => ae_of_all _ fun t => by
      simp only [Set.indicator_apply, Set.mem_Iic]
      split_ifs
      · rw [Real.norm_of_nonneg (gDens_nonneg n t)]
      · simp [gDens_nonneg n t])
    (integrable_gDens n hn) (ae_of_all _ fun t => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop t] with y hy
  simp [Set.indicator_of_mem (Set.mem_Iic.mpr hy)]

lemma Fn_mem_Ioo (n : ℕ) (hn : 1 ≤ n) {y : ℝ} (hy : -Real.sqrt (n : ℝ) < y) :
    Fn n y ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor
  · have h0 := Fn_eq_zero_of_le n (le_refl (-Real.sqrt (n : ℝ)))
    rw [← h0]
    exact strictMonoOn_Fn n hn Set.self_mem_Ici hy.le hy
  · have hle : ∀ x, Fn n x ≤ 1 := fun x => by
      rw [← integral_gDens n hn, Fn]
      exact setIntegral_le_integral (integrable_gDens n hn) (ae_of_all _ (gDens_nonneg n))
    have hlt := strictMonoOn_Fn n hn hy.le (by linarith : -Real.sqrt (n : ℝ) ≤ y + 1) (by linarith)
    linarith [hle (y + 1)]

lemma Fn_exists_unique (n : ℕ) (hn : 1 ≤ n) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! y : ℝ, -Real.sqrt (n : ℝ) < y ∧ Fn n y = u := by
  obtain ⟨b, hb⟩ := (tendsto_Fn_atTop n hn |>.eventually (lt_mem_nhds hu.2)).exists
  set B := max b (-Real.sqrt (n : ℝ))
  have hB_ge : -Real.sqrt (n : ℝ) ≤ B := le_max_right _ _
  have hFB : u < Fn n B := lt_of_lt_of_le hb (mono_Fn n hn (le_max_left _ _))
  have hF0 : Fn n (-Real.sqrt (n : ℝ)) = 0 := Fn_eq_zero_of_le n le_rfl
  have hmem : u ∈ Set.Icc (Fn n (-Real.sqrt (n : ℝ))) (Fn n B) := ⟨by linarith [hu.1], hFB.le⟩
  obtain ⟨y, hyIcc, hy⟩ := intermediate_value_Icc hB_ge (continuous_Fn n hn).continuousOn hmem
  have hy_gt : -Real.sqrt (n : ℝ) < y := by
    rcases eq_or_lt_of_le hyIcc.1 with rfl | hlt
    · linarith [hu.1, hF0]
    · exact hlt
  refine ⟨y, ⟨hy_gt, hy⟩, ?_⟩
  rintro y' ⟨hy'_gt, hy'⟩
  exact (strictMonoOn_Fn n hn).injOn hy'_gt.le hy_gt.le (hy'.trans hy.symm)

/-- 1D quantile transport map `Tn n = (Fn n)⁻¹ ∘ Φ`, mapping `gaussianReal 0 1` to `μ1n n`. -/
noncomputable def Tn (n : ℕ) (z : ℝ) : ℝ :=
  if h : 1 ≤ n then (Fn_exists_unique n h (Φ_mem_Ioo z)).choose else 0

lemma Tn_gt (n : ℕ) (hn : 1 ≤ n) (z : ℝ) : -Real.sqrt (n : ℝ) < Tn n z := by
  simp only [Tn, dif_pos hn]
  exact (Fn_exists_unique n hn (Φ_mem_Ioo z)).choose_spec.1.1

lemma Fn_Tn (n : ℕ) (hn : 1 ≤ n) (z : ℝ) : Fn n (Tn n z) = Φ z := by
  simp only [Tn, dif_pos hn]
  exact (Fn_exists_unique n hn (Φ_mem_Ioo z)).choose_spec.1.2

lemma Tn_le_iff (n : ℕ) (hn : 1 ≤ n) (z y : ℝ) : Tn n z ≤ y ↔ Φ z ≤ Fn n y := by
  by_cases hy : y ≤ -Real.sqrt (n : ℝ)
  · constructor
    · intro hle; linarith [Tn_gt n hn z]
    · intro hle; rw [Fn_eq_zero_of_le n hy] at hle; linarith [Φ_pos z]
  · push Not at hy
    rw [← Fn_Tn n hn z]
    exact ((strictMonoOn_Fn n hn).le_iff_le (Tn_gt n hn z).le hy.le).symm

lemma le_Tn_iff (n : ℕ) (hn : 1 ≤ n) (z y : ℝ) : y ≤ Tn n z ↔ Fn n y ≤ Φ z := by
  by_cases hy : y ≤ -Real.sqrt (n : ℝ)
  · constructor
    · intro _; rw [Fn_eq_zero_of_le n hy]; exact (Φ_pos z).le
    · intro _; exact le_of_lt (lt_of_le_of_lt hy (Tn_gt n hn z))
  · push Not at hy
    rw [← Fn_Tn n hn z]
    exact ((strictMonoOn_Fn n hn).le_iff_le hy.le (Tn_gt n hn z).le).symm

lemma strictMono_Tn (n : ℕ) (hn : 1 ≤ n) : StrictMono (Tn n) := by
  intro z₁ z₂ hz
  have hΦ : Φ z₁ < Φ z₂ := strictMono_Φ hz
  rw [← Fn_Tn n hn z₁, ← Fn_Tn n hn z₂] at hΦ
  exact (strictMonoOn_Fn n hn).lt_iff_lt (Tn_gt n hn z₁).le (Tn_gt n hn z₂).le |>.mp hΦ

lemma measurable_Tn (n : ℕ) (hn : 1 ≤ n) : Measurable (Tn n) :=
  (strictMono_Tn n hn).monotone.measurable

/-- `Tn n` pushes forward `gaussianReal 0 1` to `μ1n n`. -/
lemma map_Tn_gaussianReal (n : ℕ) (hn : 1 ≤ n) :
    Measure.map (Tn n) (gaussianReal 0 1) = μ1n n := by
  have := isProbabilityMeasure_μ1n n hn
  have : IsProbabilityMeasure (Measure.map (Tn n) (gaussianReal 0 1)) :=
    Measure.isProbabilityMeasure_map (measurable_Tn n hn).aemeasurable
  refine Measure.ext_of_Iic _ _ fun y => ?_
  rw [Measure.map_apply (measurable_Tn n hn) measurableSet_Iic, μ1n_Iic_eq_ofReal_Fn n hn y]
  by_cases hy : y ≤ -Real.sqrt (n : ℝ)
  · have hemp : Tn n ⁻¹' Set.Iic y = ∅ := by
      ext z; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
      linarith [Tn_gt n hn z]
    rw [hemp, measure_empty, Fn_eq_zero_of_le n hy, ENNReal.ofReal_zero]
  · push Not at hy
    have hmem := Fn_mem_Ioo n hn hy
    set z₀ := Φ_inv (Fn n y)
    have hpre : Tn n ⁻¹' Set.Iic y = Set.Iic z₀ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Iic]
      rw [Tn_le_iff n hn z y, ← Φ_Φ_inv hmem, strictMono_Φ.le_iff_le]
    rw [hpre, gaussianReal_Iic_eq_ofReal_Φ z₀, Φ_Φ_inv hmem]

/-! ## Section 4: Asymptotic Expansion & Global Tail Bound for `Tn n` -/

/-- Effective Stirling normalizing constant `cNorm n = (√2 · stirlingSeq n)⁻¹`. -/
noncomputable def cNorm (n : ℕ) : ℝ := (Real.sqrt 2 * Stirling.stirlingSeq n)⁻¹

lemma cNorm_pos (n : ℕ) (hn : 1 ≤ n) : 0 < cNorm n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hs := Stirling.stirlingSeq'_pos m
  unfold cNorm; positivity

lemma cNorm_le (n : ℕ) (hn : 1 ≤ n) : cNorm n ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  have hpi : Real.sqrt Real.pi ≤ Stirling.stirlingSeq n :=
    Stirling.sqrt_pi_le_stirlingSeq (by omega)
  have h2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) Real.pi
  rw [cNorm, h2pi]
  exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hpi (Real.sqrt_nonneg 2))

lemma cNorm_ge_exp_neg_one (n : ℕ) (hn : 1 ≤ n) : Real.exp (-1) ≤ cNorm n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hant : Stirling.stirlingSeq (m + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  rw [Stirling.stirlingSeq_one] at hant
  have hs := Stirling.stirlingSeq'_pos m
  have h1 : Real.sqrt 2 * Stirling.stirlingSeq (m + 1) ≤ Real.exp 1 := by
    calc Real.sqrt 2 * Stirling.stirlingSeq (m + 1)
        ≤ Real.sqrt 2 * (Real.exp 1 / Real.sqrt 2) :=
          mul_le_mul_of_nonneg_left hant (Real.sqrt_nonneg 2)
      _ = Real.exp 1 := mul_div_cancel₀ _ (by positivity)
  rw [cNorm, Real.exp_neg]
  exact inv_anti₀ (by positivity) h1

lemma log_stirlingSeq_sub_log_sqrt_pi_le (n : ℕ) (hn : 1 ≤ n) :
    Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) ≤ 1 / (12 * (n : ℝ)) := by
  have htele : ∀ m : ℕ,
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + m)) ≤
        1 / (12 * (n : ℝ)) - 1 / (12 * ((n + m : ℕ) : ℝ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := Stirling.log_stirlingSeq_sdiff_le (n + m)
      have hpos1 : (0 : ℝ) < (n + m : ℕ) := by exact_mod_cast (by omega : 0 < n + m)
      have hpos2 : (0 : ℝ) < ((n + m : ℕ) : ℝ) + 1 := by positivity
      have halg : (1 : ℝ) / (12 * ((n + m : ℕ) : ℝ) * (((n + m : ℕ) : ℝ) + 1)) =
          1 / (12 * ((n + m : ℕ) : ℝ)) - 1 / (12 * (((n + m : ℕ) : ℝ) + 1)) := by
        field_simp; ring
      have hcast : ((n + (m + 1) : ℕ) : ℝ) = ((n + m : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      rw [halg] at hstep
      have heq : n + (m + 1) = n + m + 1 := by omega
      rw [heq]
      linarith
  have hlim_lhs : Tendsto (fun m : ℕ =>
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + m)))
      atTop (nhds (Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi))) := by
    have hadd : Tendsto (fun m : ℕ => n + m) atTop atTop :=
      (tendsto_add_atTop_nat n).congr fun m => add_comm m n
    have hs : Tendsto (fun m : ℕ => Stirling.stirlingSeq (n + m)) atTop (nhds (Real.sqrt Real.pi)) :=
      Stirling.tendsto_stirlingSeq_sqrt_pi.comp hadd
    exact tendsto_const_nhds.sub (hs.log (by positivity))
  have hle_const : ∀ m : ℕ,
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + m)) ≤
        1 / (12 * (n : ℝ)) := by
    intro m
    have hnn : 0 ≤ 1 / (12 * ((n + m : ℕ) : ℝ)) := by positivity
    linarith [htele m]
  exact le_of_tendsto hlim_lhs (Eventually.of_forall hle_const)

lemma log_cNorm_mul_sqrt_two_pi_ge (n : ℕ) (hn : 1 ≤ n) :
    -(1 : ℝ) / (12 * (n : ℝ)) ≤ Real.log (cNorm n * Real.sqrt (2 * Real.pi)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hs := Stirling.stirlingSeq'_pos m
  have h2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) Real.pi
  have hsimp : cNorm (m + 1) * Real.sqrt (2 * Real.pi) =
      Real.sqrt Real.pi / Stirling.stirlingSeq (m + 1) := by
    rw [cNorm, h2pi]
    field_simp
  rw [Nat.succ_eq_add_one, hsimp, Real.log_div (by positivity) (ne_of_gt hs)]
  have hst := log_stirlingSeq_sub_log_sqrt_pi_le (m + 1) (by omega)
  have hnd : -(1 : ℝ) / (12 * ((m + 1 : ℕ) : ℝ)) = -(1 / (12 * ((m + 1 : ℕ) : ℝ))) := neg_div _ _
  linarith

lemma one_sub_cNorm_mul_le (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ 1 - cNorm n * Real.sqrt (2 * Real.pi) ∧
      1 - cNorm n * Real.sqrt (2 * Real.pi) ≤ 1 / (12 * (n : ℝ)) := by
  have hcpos := cNorm_pos n hn
  have hle : cNorm n * Real.sqrt (2 * Real.pi) ≤ 1 := by
    calc cNorm n * Real.sqrt (2 * Real.pi)
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * Real.pi) :=
          mul_le_mul_of_nonneg_right (cNorm_le n hn) (Real.sqrt_nonneg _)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  refine ⟨by linarith, ?_⟩
  have hlog := log_cNorm_mul_sqrt_two_pi_ge n hn
  have hexp : Real.exp (-(1 : ℝ) / (12 * (n : ℝ))) ≤ cNorm n * Real.sqrt (2 * Real.pi) := by
    calc Real.exp (-(1 : ℝ) / (12 * (n : ℝ)))
        ≤ Real.exp (Real.log (cNorm n * Real.sqrt (2 * Real.pi))) := Real.exp_le_exp.mpr hlog
      _ = cNorm n * Real.sqrt (2 * Real.pi) := Real.exp_log (by positivity)
  have hlin := Real.add_one_le_exp (-(1 : ℝ) / (12 * (n : ℝ)))
  have hnd : -(1 : ℝ) / (12 * (n : ℝ)) = -(1 / (12 * (n : ℝ))) := neg_div _ _
  linarith

/-- Exact Stirling representation of `gDens n y` for `y > -√n`. -/
lemma gDens_eq_cNorm_exp (n : ℕ) (hn : 1 ≤ n) {y : ℝ} (hy : -Real.sqrt (n : ℝ) < y) :
    gDens n y = cNorm n *
      Real.exp (((n : ℝ) - 1) * Real.log (1 + y / Real.sqrt (n : ℝ)) - Real.sqrt (n : ℝ) * y) := by
  have hsn : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hs1 : 0 < 1 + y / Real.sqrt (n : ℝ) := by
    rw [← div_self (ne_of_gt hsn), ← add_div]
    exact div_pos (by linarith) hsn
  have harg : (n : ℝ) + Real.sqrt (n : ℝ) * y = (n : ℝ) * (1 + y / Real.sqrt (n : ℝ)) := by
    field_simp [ne_of_gt hsn]; nlinarith [hsq]
  have harg_pos : 0 < (n : ℝ) + Real.sqrt (n : ℝ) * y := by rw [harg]; positivity
  simp only [gDens, gammaDensity, harg_pos, ↓reduceIte]
  have hfact : (Nat.factorial n : ℝ) = (n : ℝ) * (Nat.factorial (n - 1) : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [Nat.factorial_succ]
  have hn1R : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub hn
  have hpow_log : (1 + y / Real.sqrt (n : ℝ)) ^ (n - 1) =
      Real.exp (((n : ℝ) - 1) * Real.log (1 + y / Real.sqrt (n : ℝ))) := by
    rw [← hn1R, ← Real.rpow_natCast, Real.rpow_def_of_pos hs1, mul_comm]
  have hc : cNorm n = Real.sqrt (n : ℝ) * (n : ℝ) ^ n * Real.exp (-(n : ℝ)) / (Nat.factorial n : ℝ) := by
    unfold cNorm Stirling.stirlingSeq
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), div_pow, Real.exp_neg, ← Real.exp_nat_mul]
    have hne : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hmul : (n : ℝ) * 1 = (n : ℝ) := mul_one _
    rw [hmul]
    field_simp [ne_of_gt hsn, hne, ne_of_gt (Real.exp_pos (n : ℝ))]
  rw [harg, mul_pow, hpow_log, Real.exp_sub, hc]
  have hexp_split : Real.exp (-((n : ℝ) * (1 + y / Real.sqrt (n : ℝ)))) =
      Real.exp (-(n : ℝ)) * Real.exp (-(Real.sqrt (n : ℝ) * y)) := by
    rw [← Real.exp_add]; congr 1
    field_simp [ne_of_gt hsn]; nlinarith [hsq]
  rw [hexp_split, hfact]
  have hnpow : (n : ℝ) ^ n = (n : ℝ) * (n : ℝ) ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [pow_succ']
  rw [hnpow, Real.exp_neg]
  have hfn1 : (Nat.factorial (n - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [ne_of_gt hn_pos, hfn1, ne_of_gt (Real.exp_pos (Real.sqrt (n : ℝ) * y))]
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-! ### Elementary `log` and `exp` Taylor Inequalities -/

lemma log_one_add_le_cube {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 := by
  let f : ℝ → ℝ := fun x => x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x)
  have hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt f (x ^ 3 / (1 + x)) x := by
    intro x hx0
    have hx1 : 0 < 1 + x := by linarith
    have h1 : HasDerivAt (fun t : ℝ => t - t ^ 2 / 2 + t ^ 3 / 3) (1 - x + x ^ 2) x :=
      ((((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 3 x).div_const 3)).congr_deriv (by ring))
    have h2 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x :=
      (((hasDerivAt_id x).const_add 1).log (ne_of_gt hx1)).congr_deriv (by simp)
    exact (h1.sub h2).congr_deriv (by field_simp [ne_of_gt hx1]; ring)
  have hf_mono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx => (hd x (Set.mem_Ici.mp hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (le_of_lt (Set.mem_Ioi.mp (interior_Ici.subset hx)))).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx0 : 0 ≤ x := le_of_lt (Set.mem_Ioi.mp (interior_Ici.subset hx))
        rw [(hd x hx0).deriv]; positivity)
  have h0 : f 0 ≤ f u := hf_mono Set.self_mem_Ici hu hu
  simp only [f, add_zero, Real.log_one, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_div, sub_zero] at h0
  linarith

lemma log_one_add_ge_quartic {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4 ≤ Real.log (1 + u) := by
  let f : ℝ → ℝ := fun x => Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4)
  have hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt f (x ^ 4 / (1 + x)) x := by
    intro x hx0
    have hx1 : 0 < 1 + x := by linarith
    have h1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x :=
      (((hasDerivAt_id x).const_add 1).log (ne_of_gt hx1)).congr_deriv (by simp)
    have h2 : HasDerivAt (fun t : ℝ => t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4)
        (1 - x + x ^ 2 - x ^ 3) x :=
      (((((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 3 x).div_const 3)).sub ((hasDerivAt_pow 4 x).div_const 4)).congr_deriv (by ring))
    exact (h1.sub h2).congr_deriv (by field_simp [ne_of_gt hx1]; ring)
  have hf_mono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx => (hd x (Set.mem_Ici.mp hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (le_of_lt (Set.mem_Ioi.mp (interior_Ici.subset hx)))).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx0 : 0 ≤ x := le_of_lt (Set.mem_Ioi.mp (interior_Ici.subset hx))
        rw [(hd x hx0).deriv]; positivity)
  have h0 : f 0 ≤ f u := hf_mono Set.self_mem_Ici hu hu
  simp only [f, add_zero, Real.log_one, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_div, sub_zero] at h0
  linarith

lemma log_one_sub_le_cube {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Real.log (1 - s) ≤ -s - s ^ 2 / 2 - s ^ 3 / 3 := by
  let f : ℝ → ℝ := fun x => -x - x ^ 2 / 2 - x ^ 3 / 3 - Real.log (1 - x)
  have hd : ∀ x : ℝ, x < 1 → HasDerivAt f (x ^ 3 / (1 - x)) x := by
    intro x hx1
    have hpos : 0 < 1 - x := by linarith
    have h1 : HasDerivAt (fun t : ℝ => -t - t ^ 2 / 2 - t ^ 3 / 3) (-1 - x - x ^ 2) x :=
      (((((hasDerivAt_id x).neg).sub ((hasDerivAt_pow 2 x).div_const 2)).sub
        ((hasDerivAt_pow 3 x).div_const 3)).congr_deriv (by ring))
    have h2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - x)) x :=
      (((hasDerivAt_id x).const_sub 1).log (ne_of_gt hpos)).congr_deriv (by simp)
    exact (h1.sub h2).congr_deriv (by field_simp [ne_of_gt hpos]; ring)
  have hf_mono : MonotoneOn f (Set.Ico 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun x hx => (hd x (Set.mem_Ico.mp hx).2).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (Set.mem_Ioo.mp (interior_Ico.subset hx)).2).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx0 : 0 ≤ x := le_of_lt (Set.mem_Ioo.mp (interior_Ico.subset hx)).1
        have hx1 : x < 1 := (Set.mem_Ioo.mp (interior_Ico.subset hx)).2
        rw [(hd x hx1).deriv]; exact div_nonneg (by positivity) (by linarith))
  have h0 : f 0 ≤ f s := hf_mono ⟨le_rfl, by norm_num⟩ ⟨hs0, hs1⟩ hs0
  simp only [f, sub_zero, Real.log_one, neg_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_div] at h0
  linarith

lemma log_one_sub_ge_quartic {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    -s - s ^ 2 / 2 - s ^ 3 / 3 - s ^ 4 / 2 ≤ Real.log (1 - s) := by
  let f : ℝ → ℝ := fun x => Real.log (1 - x) - (-x - x ^ 2 / 2 - x ^ 3 / 3 - x ^ 4 / 2)
  have hd : ∀ x : ℝ, x < 1 → HasDerivAt f (x ^ 3 * (1 - 2 * x) / (1 - x)) x := by
    intro x hx1
    have hpos : 0 < 1 - x := by linarith
    have h1 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - x)) x :=
      (((hasDerivAt_id x).const_sub 1).log (ne_of_gt hpos)).congr_deriv (by simp)
    have h2 : HasDerivAt (fun t : ℝ => -t - t ^ 2 / 2 - t ^ 3 / 3 - t ^ 4 / 2)
        (-1 - x - x ^ 2 - 2 * x ^ 3) x :=
      ((((((hasDerivAt_id x).neg).sub ((hasDerivAt_pow 2 x).div_const 2)).sub
        ((hasDerivAt_pow 3 x).div_const 3)).sub ((hasDerivAt_pow 4 x).div_const 2)).congr_deriv (by ring))
    exact (h1.sub h2).congr_deriv (by field_simp [ne_of_gt hpos]; ring)
  have hf_mono : MonotoneOn f (Set.Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun x hx => (hd x (by linarith [(Set.mem_Icc.mp hx).2])).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (by linarith [(Set.mem_Ioo.mp (interior_Icc.subset hx)).2])).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx0 : 0 ≤ x := le_of_lt (Set.mem_Ioo.mp (interior_Icc.subset hx)).1
        have hx2 : x ≤ 1 / 2 := le_of_lt (Set.mem_Ioo.mp (interior_Icc.subset hx)).2
        rw [(hd x (by linarith)).deriv]
        exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
  have h0 : f 0 ≤ f s := hf_mono ⟨le_rfl, by norm_num⟩ ⟨hs0, hs1⟩ hs0
  simp only [f, sub_zero, Real.log_one, neg_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_div] at h0
  linarith

lemma log_one_sub_ge_sq {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    -s - s ^ 2 ≤ Real.log (1 - s) := by
  have h := log_one_sub_ge_quartic hs0 hs1
  have h3 : s ^ 3 ≤ s ^ 2 / 2 := by nlinarith [sq_nonneg s]
  have h4 : s ^ 4 ≤ s ^ 2 / 4 := by nlinarith [sq_nonneg s]
  linarith [sq_nonneg s]

lemma abs_log_one_add_sub_cubic_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3)| ≤ u ^ 4 / 2 := by
  rcases le_or_gt 0 u with h0 | h0
  · have h1 := log_one_add_le_cube h0
    have h2 := log_one_add_ge_quartic h0
    rw [abs_le]
    constructor <;> nlinarith [pow_nonneg h0 4]
  · set s := -u
    have hs0 : 0 ≤ s := by linarith
    have hs1 : s ≤ 1 / 2 := by linarith [(abs_le.mp hu).1]
    have h1 := log_one_sub_le_cube hs0 (by linarith)
    have h2 := log_one_sub_ge_quartic hs0 hs1
    have h1u : 1 + u = 1 - s := by ring
    rw [h1u, abs_le]
    have halg : u - u ^ 2 / 2 + u ^ 3 / 3 = -s - s ^ 2 / 2 - s ^ 3 / 3 := by
      simp only [s]; ring
    have h4 : u ^ 4 = s ^ 4 := by simp only [s]; ring
    rw [halg, h4]
    constructor <;> linarith

lemma abs_exp_sub_one_le_mul_exp_max (x : ℝ) :
    |Real.exp x - 1| ≤ |x| * Real.exp (max x 0) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg (by linarith [Real.one_le_exp hx]), abs_of_nonneg hx, max_eq_left hx]
    have h1 : -x + 1 ≤ Real.exp (-x) := Real.add_one_le_exp (-x)
    have h2 : Real.exp x * (-x + 1) ≤ Real.exp x * Real.exp (-x) :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
    linarith
  · rw [abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr hx.le]), abs_of_neg hx,
      max_eq_right hx.le, Real.exp_zero, mul_one]
    linarith [Real.add_one_le_exp x]

lemma exp_sub_one_sub_le (x : ℝ) :
    0 ≤ Real.exp x - 1 - x ∧ Real.exp x - 1 - x ≤ (x ^ 2 / 2) * Real.exp |x| := by
  refine ⟨by linarith [Real.add_one_le_exp x], ?_⟩
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    let f : ℝ → ℝ := fun t => (t ^ 2 / 2) * Real.exp t - (Real.exp t - 1 - t)
    have hd : ∀ t : ℝ, HasDerivAt f ((t ^ 2 / 2) * Real.exp t + (t - 1) * Real.exp t + 1) t := by
      intro t
      have h1 : HasDerivAt (fun u : ℝ => (u ^ 2 / 2) * Real.exp u)
          (t * Real.exp t + (t ^ 2 / 2) * Real.exp t) t :=
        ((((hasDerivAt_pow 2 t).div_const 2).mul (Real.hasDerivAt_exp t)).congr_deriv (by ring))
      have h2 : HasDerivAt (fun u : ℝ => Real.exp u - 1 - u) (Real.exp t - 1) t :=
        ((((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id t)).congr_deriv (by ring))
      exact (h1.sub h2).congr_deriv (by ring)
    have hf_mono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
        (fun t _ => by
          rw [(hd t).deriv]
          have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
          have h2 : (1 - t) * Real.exp t ≤ Real.exp (-t) * Real.exp t :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
          nlinarith [Real.exp_pos t, sq_nonneg t])
    have h0 : f 0 ≤ f x := hf_mono Set.self_mem_Ici hx hx
    simp only [f, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_div, zero_mul,
      Real.exp_zero, sub_self] at h0
    linarith
  · set t := -x
    have ht : 0 ≤ t := by linarith
    have hle : Real.exp (-t) - 1 + t ≤ t ^ 2 / 2 := by
      let f : ℝ → ℝ := fun u => u ^ 2 / 2 - (Real.exp (-u) - 1 + u)
      have hd : ∀ u : ℝ, HasDerivAt f (u + Real.exp (-u) - 1) u := by
        intro u
        have h1 : HasDerivAt (fun v : ℝ => v ^ 2 / 2) u u :=
          ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by ring)
        have h2 : HasDerivAt (fun v : ℝ => Real.exp (-v) - 1 + v) (-Real.exp (-u) + 1) u :=
          ((((hasDerivAt_neg u).exp.sub_const 1).add (hasDerivAt_id u)).congr_deriv (by ring))
        exact (h1.sub h2).congr_deriv (by ring)
      have hf_mono : MonotoneOn f (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun u _ => (hd u).continuousAt.continuousWithinAt)
          (fun u _ => (hd u).differentiableAt.differentiableWithinAt)
          (fun u _ => by rw [(hd u).deriv]; linarith [Real.add_one_le_exp (-u)])
      have h0 : f 0 ≤ f t := hf_mono Set.self_mem_Ici ht ht
      simp only [f, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_div, neg_zero,
        Real.exp_zero, sub_self, add_zero] at h0
      linarith
    have h1 : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
    have hsq : t ^ 2 = x ^ 2 := by simp only [t]; ring
    have hneg : -t = x := by simp only [t]; ring
    rw [hneg, hsq] at hle
    nlinarith [sq_nonneg x]

/-! ### Lemma 1D-A: Uniform Convergence of `√n (Fn n y - Φ y)` and `√n (Tn n z - z)` on `[-M, M]` -/

lemma norm_edgeworth_density_le (t : ℝ) :
    ‖((t ^ 3 - 3 * t) / 3) * φ t‖ ≤ |t| ^ 3 * φ t + |t| * φ t := by
  rw [norm_mul, Real.norm_of_nonneg (φ_nonneg t), Real.norm_eq_abs]
  have h1 : |t ^ 3 - 3 * t| ≤ |t| ^ 3 + 3 * |t| := by
    calc |t ^ 3 - 3 * t| = |t ^ 3 + (-(3 * t))| := by ring_nf
      _ ≤ |t ^ 3| + |-(3 * t)| := abs_add_le _ _
      _ = |t| ^ 3 + 3 * |t| := by rw [abs_pow, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h2 : |(t ^ 3 - 3 * t) / 3| ≤ |t| ^ 3 + |t| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith [pow_nonneg (abs_nonneg t) 3]
  nlinarith [φ_nonneg t]

lemma integrable_edgeworth_density :
    Integrable (fun t : ℝ => ((t ^ 3 - 3 * t) / 3) * φ t) := by
  have h1 := integrable_abs_pow_mul_φ 3
  have h2 : Integrable (fun t : ℝ => |t| * φ t) := by simpa using integrable_abs_pow_mul_φ 1
  have hcont : Continuous (fun t : ℝ => ((t ^ 3 - 3 * t) / 3) * φ t) :=
    (((continuous_pow 3).sub (continuous_const.mul continuous_id)).div_const 3).mul continuous_φ
  exact (h1.add h2).mono' hcont.aestronglyMeasurable (ae_of_all _ norm_edgeworth_density_le)

/-- Exact antiderivative of the 1D Edgeworth density `((t³ - 3t)/3) φ(t)`. -/
lemma integral_Iic_edgeworth_density (y : ℝ) :
    ∫ t in Set.Iic y, ((t ^ 3 - 3 * t) / 3) * φ t = ((1 - y ^ 2) / 3) * φ y := by
  let F : ℝ → ℝ := fun t => ((1 - t ^ 2) / 3) * φ t
  have hderiv : ∀ t : ℝ, HasDerivAt F (((t ^ 3 - 3 * t) / 3) * φ t) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => (1 - u ^ 2) / 3) (-2 * t / 3) t :=
      (((hasDerivAt_pow 2 t).const_sub 1).div_const 3).congr_deriv (by ring)
    exact (h1.mul (hasDerivAt_φ t)).congr_deriv (by ring)
  have hint := integrable_edgeworth_density
  have hbot : Tendsto F atBot (nhds 0) := by
    have h1 : Tendsto (fun u : ℝ => u ^ 2 * Real.exp (-u)) atTop (nhds 0) :=
      tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have h2 : Tendsto (fun u : ℝ => Real.exp (-u)) atTop (nhds 0) :=
      tendsto_exp_neg_atTop_nhds_zero
    have hdom : ∀ t : ℝ, t ≤ -2 →
        ‖F t‖ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ((-t) ^ 2 * Real.exp (-(-t)) + Real.exp (-(-t))) := by
      intro t ht
      simp only [F, φ_eq, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹),
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
      have hsq : -t ^ 2 / 2 ≤ -(-t) := by nlinarith
      have hexp : Real.exp (-t ^ 2 / 2) ≤ Real.exp (-(-t)) := Real.exp_le_exp.mpr hsq
      have habs : |(1 - t ^ 2) / 3| ≤ (-t) ^ 2 + 1 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        have : |1 - t ^ 2| ≤ 1 + t ^ 2 := by
          calc |1 - t ^ 2| = |1 + (-t ^ 2)| := by ring_nf
            _ ≤ |1| + |-t ^ 2| := abs_add_le _ _
            _ = 1 + t ^ 2 := by rw [abs_one, abs_neg, abs_of_nonneg (sq_nonneg t)]
        nlinarith [sq_nonneg t]
      have hmul : |(1 - t ^ 2) / 3| * Real.exp (-t ^ 2 / 2) ≤ ((-t) ^ 2 + 1) * Real.exp (-(-t)) :=
        mul_le_mul habs hexp (Real.exp_pos _).le (by positivity)
      have hc : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
      calc |(1 - t ^ 2) / 3| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2))
          = (Real.sqrt (2 * Real.pi))⁻¹ * (|(1 - t ^ 2) / 3| * Real.exp (-t ^ 2 / 2)) := by ring
        _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (((-t) ^ 2 + 1) * Real.exp (-(-t))) :=
            mul_le_mul_of_nonneg_left hmul hc
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * ((-t) ^ 2 * Real.exp (-(-t)) + Real.exp (-(-t))) := by ring
    have hlim : Tendsto (fun t : ℝ =>
        (Real.sqrt (2 * Real.pi))⁻¹ * ((-t) ^ 2 * Real.exp (-(-t)) + Real.exp (-(-t))))
        atBot (nhds 0) := by
      have hneg : Tendsto (fun t : ℝ => -t) atBot atTop := tendsto_neg_atBot_atTop
      have := ((h1.comp hneg).add (h2.comp hneg)).const_mul (Real.sqrt (2 * Real.pi))⁻¹
      simpa using this
    exact squeeze_zero_norm' (by
      filter_upwards [eventually_le_atBot (-2 : ℝ)] with t ht
      exact hdom t ht) hlim
  have hlim1 : Tendsto (fun a : ℝ => ∫ t in a..y, ((t ^ 3 - 3 * t) / 3) * φ t)
      atBot (nhds (F y)) := by
    have hsub : Tendsto (fun a : ℝ => F y - F a) atBot (nhds (F y)) := by
      simpa using tendsto_const_nhds.sub hbot
    refine hsub.congr fun a => ?_
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (hint.intervalIntegrable)).symm
  have hlim2 : Tendsto (fun a : ℝ => ∫ t in a..y, ((t ^ 3 - 3 * t) / 3) * φ t)
      atBot (nhds (∫ t in Set.Iic y, ((t ^ 3 - 3 * t) / 3) * φ t)) := by
    rw [← integral_indicator measurableSet_Iic]
    have hrew : ∀ᶠ a : ℝ in atBot,
        (∫ t in a..y, ((t ^ 3 - 3 * t) / 3) * φ t) =
          ∫ t, (Set.Ioc a y).indicator (fun t => ((t ^ 3 - 3 * t) / 3) * φ t) t := by
      filter_upwards [eventually_le_atBot y] with a hay
      rw [intervalIntegral.integral_of_le hay, integral_indicator measurableSet_Ioc]
    refine (tendsto_integral_filter_of_dominated_convergence
      (fun t => ‖((t ^ 3 - 3 * t) / 3) * φ t‖)
      (Eventually.of_forall fun a => hint.aestronglyMeasurable.indicator measurableSet_Ioc)
      (Eventually.of_forall fun a => ae_of_all _ fun t => by
        by_cases ht : t ∈ Set.Ioc a y
        · simp [Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem ht, norm_zero]; exact norm_nonneg _)
      hint.norm (ae_of_all _ fun t => ?_)).congr' (hrew.mono fun _ h => h.symm)
    by_cases hty : t ≤ y
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hty)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_lt_atBot t] with a hat
      exact (Set.indicator_of_mem (show t ∈ Set.Ioc a y from ⟨hat, hty⟩)
        (fun t => ((t ^ 3 - 3 * t) / 3) * φ t)).symm
    · rw [Set.indicator_of_notMem (show t ∉ Set.Iic y from hty)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards with a
      exact (Set.indicator_of_notMem (fun h => hty h.2)
        (fun t => ((t ^ 3 - 3 * t) / 3) * φ t)).symm
  exact tendsto_nhds_unique hlim2 hlim1

/-- Pointwise convergence `√n (gDens n t - φ t) → ((t³ - 3t)/3) φ(t)` for every `t ∈ ℝ`. -/
lemma tendsto_sqrt_mul_gDens_sub_φ (t : ℝ) :
    Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * (gDens n t - φ t))
      atTop (nhds (((t ^ 3 - 3 * t) / 3) * φ t)) := by
  let Δ : ℕ → ℝ := fun n =>
    ((n : ℝ) - 1) * Real.log (1 + t / Real.sqrt (n : ℝ)) -
      Real.sqrt (n : ℝ) * t + t ^ 2 / 2
  have hΔ_lim : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * Δ n)
      atTop (nhds ((t ^ 3 - 3 * t) / 3)) := by
    have hdiff_lim : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * Δ n - (t ^ 3 - 3 * t) / 3)
        atTop (nhds 0) := by
      have hdom : ∀ᶠ n : ℕ in atTop,
          ‖Real.sqrt (n : ℝ) * Δ n - (t ^ 3 - 3 * t) / 3‖ ≤
            (t ^ 2 / 2 + |t| ^ 3 / 3 + t ^ 4 / 2) / Real.sqrt (n : ℝ) := by
        have hN : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
        filter_upwards [hN.eventually_ge_atTop (max (2 * |t|) 1), eventually_ge_atTop 1] with n hsn hn
        have hsn_pos : 0 < Real.sqrt (n : ℝ) := lt_of_lt_of_le (by positivity) (le_trans (le_max_right _ _) hsn)
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
        set s := t / Real.sqrt (n : ℝ)
        have hs_le : |s| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos hsn_pos, div_le_iff₀ hsn_pos]
          linarith [le_trans (le_max_left _ _) hsn]
        have hlog := abs_log_one_add_sub_cubic_le hs_le
        set r := Real.log (1 + s) - (s - s ^ 2 / 2 + s ^ 3 / 3)
        have hr : |r| ≤ s ^ 4 / 2 := hlog
        have hΔ_eq : Real.sqrt (n : ℝ) * Δ n - (t ^ 3 - 3 * t) / 3 =
            t ^ 2 / (2 * Real.sqrt (n : ℝ)) - t ^ 3 / (3 * (n : ℝ)) +
              Real.sqrt (n : ℝ) * ((n : ℝ) - 1) * r := by
          have hlog_eq : Real.log (1 + s) = s - s ^ 2 / 2 + s ^ 3 / 3 + r := by simp [r]
          simp only [Δ, s] at hlog_eq ⊢
          rw [hlog_eq]
          set a := Real.sqrt (n : ℝ)
          have hna : (n : ℝ) = a ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg n)).symm
          rw [hna]
          field_simp [ne_of_gt hsn_pos]
          ring
        rw [hΔ_eq, Real.norm_eq_abs]
        have htri : |t ^ 2 / (2 * Real.sqrt (n : ℝ)) - t ^ 3 / (3 * (n : ℝ)) +
            Real.sqrt (n : ℝ) * ((n : ℝ) - 1) * r| ≤
            |t ^ 2 / (2 * Real.sqrt (n : ℝ))| + |t ^ 3 / (3 * (n : ℝ))| +
              |Real.sqrt (n : ℝ) * ((n : ℝ) - 1) * r| := by
          calc _ ≤ |t ^ 2 / (2 * Real.sqrt (n : ℝ)) - t ^ 3 / (3 * (n : ℝ))| +
                |Real.sqrt (n : ℝ) * ((n : ℝ) - 1) * r| := abs_add_le _ _
            _ ≤ |t ^ 2 / (2 * Real.sqrt (n : ℝ))| + |t ^ 3 / (3 * (n : ℝ))| +
                |Real.sqrt (n : ℝ) * ((n : ℝ) - 1) * r| := by
                gcongr; exact abs_sub _ _
        have hn1_nn : 0 ≤ (n : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have hsn_ge1 : 1 ≤ Real.sqrt (n : ℝ) := le_trans (le_max_right _ _) hsn
        have hterm1 : |t ^ 2 / (2 * Real.sqrt (n : ℝ))| = (t ^ 2 / 2) / Real.sqrt (n : ℝ) := by
          rw [abs_of_nonneg (by positivity)]; ring
        have hterm2 : |t ^ 3 / (3 * (n : ℝ))| ≤ (|t| ^ 3 / 3) / Real.sqrt (n : ℝ) := by
          rw [abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < 3 * (n : ℝ))]
          have hge : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by nlinarith [hsq]
          calc |t| ^ 3 / (3 * (n : ℝ))
              ≤ |t| ^ 3 / (3 * Real.sqrt (n : ℝ)) := by gcongr
            _ = (|t| ^ 3 / 3) / Real.sqrt (n : ℝ) := by ring
        have hterm3 : |Real.sqrt (n : ℝ) * ((n : ℝ) - 1) * r| ≤ (t ^ 4 / 2) / Real.sqrt (n : ℝ) := by
          rw [abs_mul, abs_mul, abs_of_pos hsn_pos, abs_of_nonneg hn1_nn]
          have h4 : s ^ 4 = t ^ 4 / (n : ℝ) ^ 2 := by
            simp only [s, div_pow]
            congr 1
            calc (Real.sqrt (n : ℝ)) ^ 4 = ((Real.sqrt (n : ℝ)) ^ 2) ^ 2 := by ring
              _ = (n : ℝ) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
          calc Real.sqrt (n : ℝ) * ((n : ℝ) - 1) * |r|
              ≤ Real.sqrt (n : ℝ) * (n : ℝ) * (s ^ 4 / 2) := by
                gcongr; linarith
            _ = Real.sqrt (n : ℝ) * (n : ℝ) * (t ^ 4 / (n : ℝ) ^ 2 / 2) := by rw [h4]
            _ = (t ^ 4 / 2) / Real.sqrt (n : ℝ) := by
                have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
                field_simp [ne_of_gt hsn_pos, ne_of_gt hn_pos]
                rw [Real.sq_sqrt (Nat.cast_nonneg n)]
        have hsum_div : (t ^ 2 / 2 + |t| ^ 3 / 3 + t ^ 4 / 2) / Real.sqrt (n : ℝ) =
            (t ^ 2 / 2) / Real.sqrt (n : ℝ) + (|t| ^ 3 / 3) / Real.sqrt (n : ℝ) +
              (t ^ 4 / 2) / Real.sqrt (n : ℝ) := by ring
        linarith [htri, hterm1, hterm2, hterm3, hsum_div]
      have hzero : Tendsto (fun n : ℕ => (t ^ 2 / 2 + |t| ^ 3 / 3 + t ^ 4 / 2) / Real.sqrt (n : ℝ))
          atTop (nhds 0) := by
        exact tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      exact squeeze_zero_norm' hdom hzero
    have hadd := hdiff_lim.add (tendsto_const_nhds (x := (t ^ 3 - 3 * t) / 3))
    rw [zero_add] at hadd
    exact hadd.congr fun n => by ring
  have hΔ_zero : Tendsto Δ atTop (nhds 0) := by
    have hinv : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hmul := hinv.mul hΔ_lim
    simp only [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    field_simp [ne_of_gt hsn]
  have hexp_lim : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * (Real.exp (Δ n) - 1))
      atTop (nhds ((t ^ 3 - 3 * t) / 3)) := by
    have hrem : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * (Real.exp (Δ n) - 1 - Δ n))
        atTop (nhds 0) := by
      have hdom : ∀ n : ℕ, ‖Real.sqrt (n : ℝ) * (Real.exp (Δ n) - 1 - Δ n)‖ ≤
          |(Real.sqrt (n : ℝ) * Δ n) * Δ n / 2 * Real.exp (|Δ n|)| := by
        intro n
        have h := exp_sub_one_sub_le (Δ n)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) h.1)]
        calc Real.sqrt (n : ℝ) * (Real.exp (Δ n) - 1 - Δ n)
            ≤ Real.sqrt (n : ℝ) * ((Δ n) ^ 2 / 2 * Real.exp (|Δ n|)) :=
              mul_le_mul_of_nonneg_left h.2 (Real.sqrt_nonneg _)
          _ = (Real.sqrt (n : ℝ) * Δ n) * Δ n / 2 * Real.exp (|Δ n|) := by ring
          _ ≤ |(Real.sqrt (n : ℝ) * Δ n) * Δ n / 2 * Real.exp (|Δ n|)| := le_abs_self _
      have hlim : Tendsto (fun n : ℕ =>
          |(Real.sqrt (n : ℝ) * Δ n) * Δ n / 2 * Real.exp (|Δ n|)|) atTop (nhds 0) := by
        have hexp_abs : Tendsto (fun n : ℕ => Real.exp (|Δ n|)) atTop (nhds (Real.exp 0)) :=
          (Real.continuous_exp.tendsto 0).comp (by simpa using hΔ_zero.abs)
        have h1 := ((hΔ_lim.mul hΔ_zero).div_const 2).mul hexp_abs
        simpa using h1.abs
      exact squeeze_zero_norm hdom hlim
    have hsum := hrem.add hΔ_lim
    simpa [mul_sub, sub_add_cancel] using hsum
  have hc_lim : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * (cNorm n * Real.sqrt (2 * Real.pi) - 1))
      atTop (nhds 0) := by
    have hdom : ∀ᶠ n : ℕ in atTop,
        ‖Real.sqrt (n : ℝ) * (cNorm n * Real.sqrt (2 * Real.pi) - 1)‖ ≤
          1 / (12 * Real.sqrt (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
      have hc := one_sub_cNorm_mul_le n hn
      rw [norm_mul, Real.norm_of_nonneg hsn.le, Real.norm_eq_abs, abs_sub_comm,
        abs_of_nonneg hc.1]
      calc Real.sqrt (n : ℝ) * (1 - cNorm n * Real.sqrt (2 * Real.pi))
          ≤ Real.sqrt (n : ℝ) * (1 / (12 * (n : ℝ))) := mul_le_mul_of_nonneg_left hc.2 hsn.le
        _ = 1 / (12 * Real.sqrt (n : ℝ)) := by
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
            field_simp [ne_of_gt hsn, ne_of_gt hn_pos]
            nlinarith [hsq]
    have hzero : Tendsto (fun n : ℕ => 1 / (12 * Real.sqrt (n : ℝ))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num))
    exact squeeze_zero_norm' hdom hzero
  have hprod : Tendsto (fun n : ℕ =>
      φ t * ((Real.sqrt (n : ℝ) * (cNorm n * Real.sqrt (2 * Real.pi) - 1)) * Real.exp (Δ n) +
        Real.sqrt (n : ℝ) * (Real.exp (Δ n) - 1)))
      atTop (nhds (((t ^ 3 - 3 * t) / 3) * φ t)) := by
    have hexp_Δ : Tendsto (fun n : ℕ => Real.exp (Δ n)) atTop (nhds (Real.exp 0)) :=
      (Real.continuous_exp.tendsto 0).comp hΔ_zero
    have h1 := ((hc_lim.mul hexp_Δ).add hexp_lim).const_mul (φ t)
    simpa [mul_comm] using h1
  refine hprod.congr' ?_
  have hN : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hN.eventually_gt_atTop (-t), eventually_ge_atTop 1] with n hsn hn
  have hy : -Real.sqrt (n : ℝ) < t := by linarith
  rw [gDens_eq_cNorm_exp n hn hy, φ_eq]
  have hexp_eq : Real.exp (((n : ℝ) - 1) * Real.log (1 + t / Real.sqrt (n : ℝ)) - Real.sqrt (n : ℝ) * t) =
      Real.exp (-t ^ 2 / 2) * Real.exp (Δ n) := by
    rw [← Real.exp_add]; congr 1; simp only [Δ]; ring
  rw [hexp_eq]
  have h2pi : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  field_simp [h2pi]
  ring

/-- Far-left-tail piece of the dominating bound (`t ≤ -√n / 2`). -/
lemma sqrt_mul_abs_gDens_sub_φ_le_tail (M : ℝ) (n : ℕ) (hn : 16 ≤ n)
    {t : ℝ} (htl : t ≤ -Real.sqrt (n : ℝ) / 2) :
    ‖Real.sqrt (n : ℝ) * (gDens n t - φ t)‖ ≤
      Real.exp (1 + M ^ 2 + M ^ 3 + M ^ 4) *
        (1 + |t| + t ^ 2 + |t| ^ 3 + t ^ 4) * φ t +
      4 * |t| * Real.exp (-t ^ 2 / 4) := by
  have hsn : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hsn_le : Real.sqrt (n : ℝ) ≤ 2 * |t| := by
    have : |t| = -t := abs_of_nonpos (by linarith)
    linarith
  have hg_le : gDens n t ≤ Real.exp (-t ^ 2 / 4) := by
    by_cases htl2 : t ≤ -Real.sqrt (n : ℝ)
    · rw [gDens_eq_zero_of_le n htl2]; positivity
    · push Not at htl2
      rw [gDens_eq_cNorm_exp n (by omega) htl2]
      set s := -t / Real.sqrt (n : ℝ)
      have hs_ge : 1 / 2 ≤ s := by rw [le_div_iff₀ hsn]; linarith
      have hs_lt : s < 1 := by rw [div_lt_one hsn]; linarith
      have h1s : 1 + t / Real.sqrt (n : ℝ) = 1 - s := by simp only [s]; ring
      have hlog : Real.log (1 - s) ≤ -s - s ^ 2 / 2 := by
        have := log_one_sub_le_cube (by linarith) hs_lt
        have h3 : 0 ≤ s ^ 3 := pow_nonneg (by linarith) 3
        linarith only [this, h3]
      have hn1_nn : 0 ≤ (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        linarith
      have hexp_le : ((n : ℝ) - 1) * Real.log (1 + t / Real.sqrt (n : ℝ)) - Real.sqrt (n : ℝ) * t ≤
          -t ^ 2 / 4 := by
        rw [h1s]
        have h1 : ((n : ℝ) - 1) * Real.log (1 - s) ≤ ((n : ℝ) - 1) * (-s - s ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hlog hn1_nn
        have h2 : -Real.sqrt (n : ℝ) * t = (n : ℝ) * s := by
          calc -Real.sqrt (n : ℝ) * t = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (-t / Real.sqrt (n : ℝ)) := by
                field_simp [ne_of_gt hsn]
            _ = (n : ℝ) * s := by rw [hsq]
        have h3 : (n : ℝ) * s ^ 2 = t ^ 2 := by
          simp only [s, div_pow, neg_sq, Real.sq_sqrt (Nat.cast_nonneg n)]
          field_simp [ne_of_gt (by exact_mod_cast (by omega : 0 < n) : (0 : ℝ) < n)]
        have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hs2 : s ≤ 2 * s ^ 2 := by nlinarith only [hs_ge]
        have hquad : s - ((n : ℝ) - 1) * s ^ 2 / 2 ≤ -((n : ℝ) * s ^ 2) / 4 := by
          have : (2 - ((n : ℝ) - 1) / 2 + (n : ℝ) / 4) * s ^ 2 ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith only [hn16]) (sq_nonneg s)
          linarith only [hs2, this]
        have halg : ((n : ℝ) - 1) * (-s - s ^ 2 / 2) - Real.sqrt (n : ℝ) * t =
            s - ((n : ℝ) - 1) * s ^ 2 / 2 := by linarith only [h2]
        linarith only [h1, halg, hquad, h3]
      have hc1 : cNorm n ≤ 1 := by
        have hle := cNorm_le n (by omega)
        have h1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
        calc cNorm n ≤ (Real.sqrt (2 * Real.pi))⁻¹ := hle
          _ ≤ 1⁻¹ := inv_anti₀ (by norm_num) h1
          _ = 1 := by norm_num
      calc cNorm n * Real.exp (((n : ℝ) - 1) * Real.log (1 + t / Real.sqrt (n : ℝ)) - Real.sqrt (n : ℝ) * t)
          ≤ 1 * Real.exp (-t ^ 2 / 4) := mul_le_mul hc1 (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (by norm_num)
        _ = Real.exp (-t ^ 2 / 4) := one_mul _
  have hφ_le : φ t ≤ Real.exp (-t ^ 2 / 4) := by
    rw [φ_eq]
    have h1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
      have : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
      simpa using inv_anti₀ (by norm_num) this
    have h2 : Real.exp (-t ^ 2 / 2) ≤ Real.exp (-t ^ 2 / 4) :=
      Real.exp_le_exp.mpr (by linarith only [sq_nonneg t])
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)
        ≤ 1 * Real.exp (-t ^ 2 / 4) := mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)
      _ = Real.exp (-t ^ 2 / 4) := one_mul _
  have hnn1 : 0 ≤ Real.exp (1 + M ^ 2 + M ^ 3 + M ^ 4) * (1 + |t| + t ^ 2 + |t| ^ 3 + t ^ 4) * φ t := by
    have := φ_nonneg t; positivity
  rw [norm_mul, Real.norm_of_nonneg hsn.le, Real.norm_eq_abs]
  have habs : |gDens n t - φ t| ≤ gDens n t + φ t := by
    calc |gDens n t - φ t| ≤ |gDens n t| + |φ t| := abs_sub _ _
      _ = gDens n t + φ t := by rw [abs_of_nonneg (gDens_nonneg n t), abs_of_nonneg (φ_nonneg t)]
  have htot : Real.sqrt (n : ℝ) * |gDens n t - φ t| ≤ 4 * |t| * Real.exp (-t ^ 2 / 4) := by
    calc Real.sqrt (n : ℝ) * |gDens n t - φ t|
        ≤ (2 * |t|) * (2 * Real.exp (-t ^ 2 / 4)) :=
          mul_le_mul hsn_le (by linarith only [habs, hg_le, hφ_le]) (abs_nonneg _) (by positivity)
      _ = 4 * |t| * Real.exp (-t ^ 2 / 4) := by ring
  linarith only [htot, hnn1]

/-- Middle piece of the dominating bound (`-√n / 2 < t ≤ M`). -/
lemma sqrt_mul_abs_gDens_sub_φ_le_mid (M : ℝ) (hM : 1 ≤ M) (n : ℕ) (hn : 16 ≤ n)
    (hsn_M : 2 * M ≤ Real.sqrt (n : ℝ)) {t : ℝ} (htl : -Real.sqrt (n : ℝ) / 2 < t) (htM : t ≤ M) :
    ‖Real.sqrt (n : ℝ) * (gDens n t - φ t)‖ ≤
      Real.exp (1 + M ^ 2 + M ^ 3 + M ^ 4) *
        (1 + |t| + t ^ 2 + |t| ^ 3 + t ^ 4) * φ t +
      4 * |t| * Real.exp (-t ^ 2 / 4) := by
  have hsn : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hsn_ge4 : 4 ≤ Real.sqrt (n : ℝ) := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_nn : 0 ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    linarith only [this]
  have hy : -Real.sqrt (n : ℝ) < t := by linarith only [htl, hsn]
  set s := t / Real.sqrt (n : ℝ) with hs_def
  have hs_le : |s| ≤ 1 / 2 := by
    rw [hs_def, abs_div, abs_of_pos hsn, div_le_iff₀ hsn, abs_le]
    constructor <;> linarith only [htl, htM, hsn_M]
  have hns : (n : ℝ) * s = Real.sqrt (n : ℝ) * t := by
    calc (n : ℝ) * s = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (t / Real.sqrt (n : ℝ)) := by
          rw [hsq, hs_def]
      _ = Real.sqrt (n : ℝ) * t := by field_simp [ne_of_gt hsn]
  have hns2 : (n : ℝ) * s ^ 2 = t ^ 2 := by
    rw [hs_def, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    field_simp [ne_of_gt hn_pos]
  set Δ := ((n : ℝ) - 1) * Real.log (1 + s) - Real.sqrt (n : ℝ) * t + t ^ 2 / 2 with hΔ_def
  set r := Real.log (1 + s) - (s - s ^ 2 / 2 + s ^ 3 / 3) with hr_def
  have hr : |r| ≤ s ^ 4 / 2 := abs_log_one_add_sub_cubic_le hs_le
  have hΔ_eq : Δ = -s + s ^ 2 / 2 + ((n : ℝ) - 1) * s ^ 3 / 3 + ((n : ℝ) - 1) * r := by
    have hlog_eq : Real.log (1 + s) = s - s ^ 2 / 2 + s ^ 3 / 3 + r := by linarith only [hr_def]
    calc Δ = ((n : ℝ) - 1) * (s - s ^ 2 / 2 + s ^ 3 / 3 + r) - Real.sqrt (n : ℝ) * t + t ^ 2 / 2 := by
          rw [hΔ_def, hlog_eq]
      _ = ((n : ℝ) * s - Real.sqrt (n : ℝ) * t) - ((n : ℝ) * s ^ 2 - t ^ 2) / 2 -
            s + s ^ 2 / 2 + ((n : ℝ) - 1) * s ^ 3 / 3 + ((n : ℝ) - 1) * r := by ring
      _ = -s + s ^ 2 / 2 + ((n : ℝ) - 1) * s ^ 3 / 3 + ((n : ℝ) - 1) * r := by rw [hns, hns2]; ring
  have hΔ_abs : |Δ| ≤ (|t| + t ^ 2 + |t| ^ 3 + t ^ 4) / Real.sqrt (n : ℝ) := by
    have htri : |Δ| ≤ |s| + s ^ 2 / 2 + ((n : ℝ) - 1) * |s| ^ 3 / 3 + ((n : ℝ) - 1) * (s ^ 4 / 2) := by
      rw [hΔ_eq]
      have h1 : |-s + s ^ 2 / 2 + ((n : ℝ) - 1) * s ^ 3 / 3 + ((n : ℝ) - 1) * r| ≤
          |-s| + |s ^ 2 / 2| + |((n : ℝ) - 1) * s ^ 3 / 3| + |((n : ℝ) - 1) * r| := by
        calc _ ≤ |-s + s ^ 2 / 2 + ((n : ℝ) - 1) * s ^ 3 / 3| + |((n : ℝ) - 1) * r| := abs_add_le _ _
          _ ≤ |-s + s ^ 2 / 2| + |((n : ℝ) - 1) * s ^ 3 / 3| + |((n : ℝ) - 1) * r| := by
              gcongr; exact abs_add_le _ _
          _ ≤ |-s| + |s ^ 2 / 2| + |((n : ℝ) - 1) * s ^ 3 / 3| + |((n : ℝ) - 1) * r| := by
              gcongr; exact abs_add_le _ _
      have ha1 : |-s| = |s| := abs_neg s
      have ha2 : |s ^ 2 / 2| = s ^ 2 / 2 := abs_of_nonneg (by positivity)
      have ha3 : |((n : ℝ) - 1) * s ^ 3 / 3| = ((n : ℝ) - 1) * |s| ^ 3 / 3 := by
        rw [abs_div, abs_mul, abs_pow, abs_of_nonneg hn1_nn, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have ha4 : |((n : ℝ) - 1) * r| ≤ ((n : ℝ) - 1) * (s ^ 4 / 2) := by
        rw [abs_mul, abs_of_nonneg hn1_nn]
        exact mul_le_mul_of_nonneg_left hr hn1_nn
      linarith only [h1, ha1, ha2, ha3, ha4]
    have hge : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by nlinarith only [hsq, hsn_ge4]
    have hs1 : |s| = |t| / Real.sqrt (n : ℝ) := by rw [hs_def, abs_div, abs_of_pos hsn]
    have hs2 : s ^ 2 / 2 ≤ t ^ 2 / Real.sqrt (n : ℝ) := by
      have : s ^ 2 = t ^ 2 / (n : ℝ) := by rw [hs_def, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      rw [this]
      calc t ^ 2 / (n : ℝ) / 2 ≤ t ^ 2 / (n : ℝ) := by
            have hnn : 0 ≤ t ^ 2 / (n : ℝ) := by positivity
            linarith only [hnn]
        _ ≤ t ^ 2 / Real.sqrt (n : ℝ) := by gcongr
    have hs3 : ((n : ℝ) - 1) * |s| ^ 3 / 3 ≤ |t| ^ 3 / Real.sqrt (n : ℝ) := by
      rw [hs1, div_pow]
      have h3 : (Real.sqrt (n : ℝ)) ^ 3 = (n : ℝ) * Real.sqrt (n : ℝ) := by
        calc (Real.sqrt (n : ℝ)) ^ 3 = (Real.sqrt (n : ℝ)) ^ 2 * Real.sqrt (n : ℝ) := by ring
          _ = (n : ℝ) * Real.sqrt (n : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
      rw [h3]
      have hnn : 0 ≤ |t| ^ 3 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by positivity
      calc ((n : ℝ) - 1) * (|t| ^ 3 / ((n : ℝ) * Real.sqrt (n : ℝ))) / 3
          ≤ (n : ℝ) * (|t| ^ 3 / ((n : ℝ) * Real.sqrt (n : ℝ))) := by nlinarith only [hn1_nn, hnn]
        _ = |t| ^ 3 / Real.sqrt (n : ℝ) := by field_simp [ne_of_gt hn_pos, ne_of_gt hsn]
    have hs4 : ((n : ℝ) - 1) * (s ^ 4 / 2) ≤ t ^ 4 / Real.sqrt (n : ℝ) := by
      have h4 : s ^ 4 = t ^ 4 / (n : ℝ) ^ 2 := by
        rw [hs_def, div_pow]
        congr 1
        calc (Real.sqrt (n : ℝ)) ^ 4 = ((Real.sqrt (n : ℝ)) ^ 2) ^ 2 := by ring
          _ = (n : ℝ) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
      rw [h4]
      have hnn : 0 ≤ t ^ 4 / (n : ℝ) ^ 2 := by positivity
      calc ((n : ℝ) - 1) * (t ^ 4 / (n : ℝ) ^ 2 / 2)
          ≤ (n : ℝ) * (t ^ 4 / (n : ℝ) ^ 2) := by nlinarith only [hn1_nn, hnn]
        _ = t ^ 4 / (n : ℝ) := by field_simp [ne_of_gt hn_pos]
        _ ≤ t ^ 4 / Real.sqrt (n : ℝ) := by gcongr
    calc |Δ| ≤ |s| + s ^ 2 / 2 + ((n : ℝ) - 1) * |s| ^ 3 / 3 + ((n : ℝ) - 1) * (s ^ 4 / 2) := htri
      _ ≤ |t| / Real.sqrt (n : ℝ) + t ^ 2 / Real.sqrt (n : ℝ) +
          |t| ^ 3 / Real.sqrt (n : ℝ) + t ^ 4 / Real.sqrt (n : ℝ) := by
          linarith only [hs1, hs2, hs3, hs4]
      _ = (|t| + t ^ 2 + |t| ^ 3 + t ^ 4) / Real.sqrt (n : ℝ) := by ring
  set BM := 1 + M ^ 2 + M ^ 3 + M ^ 4 with hBM_def
  have hΔ_upper : Δ ≤ BM := by
    rcases le_or_gt t 0 with ht0 | ht0
    · have hs_nonpos : s ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht0 hsn.le
      have hu0 : 0 ≤ -s := neg_nonneg.mpr hs_nonpos
      have hu1 : -s ≤ 1 / 2 := by linarith only [(abs_le.mp hs_le).1]
      have hlog' : Real.log (1 - (-s)) ≤ -(-s) - (-s) ^ 2 / 2 := by
        have h1 := log_one_sub_le_cube hu0 (by linarith only [hu1])
        have h3 : 0 ≤ (-s) ^ 3 := pow_nonneg hu0 3
        linarith only [h1, h3]
      have hlog_s : Real.log (1 + s) ≤ s - s ^ 2 / 2 := by
        rw [show (1 : ℝ) + s = 1 - (-s) by ring]
        linarith only [hlog', show (-s) ^ 2 = s ^ 2 by ring]
      have h1 : ((n : ℝ) - 1) * Real.log (1 + s) ≤ ((n : ℝ) - 1) * (s - s ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hlog_s hn1_nn
      have halg : ((n : ℝ) - 1) * (s - s ^ 2 / 2) - Real.sqrt (n : ℝ) * t + t ^ 2 / 2 =
          -s + s ^ 2 / 2 := by
        calc ((n : ℝ) - 1) * (s - s ^ 2 / 2) - Real.sqrt (n : ℝ) * t + t ^ 2 / 2
            = ((n : ℝ) * s - Real.sqrt (n : ℝ) * t) - ((n : ℝ) * s ^ 2 - t ^ 2) / 2 - s + s ^ 2 / 2 := by ring
          _ = -s + s ^ 2 / 2 := by rw [hns, hns2]; ring
      have hs2 : s ^ 2 ≤ 1 / 4 := by
        have hmul : |s| * |s| ≤ (1 / 2) * (1 / 2) := mul_self_le_mul_self (abs_nonneg s) hs_le
        rw [← sq, sq_abs] at hmul; linarith only [hmul]
      have hΔ_le1 : Δ ≤ 1 := by
        calc Δ = ((n : ℝ) - 1) * Real.log (1 + s) - Real.sqrt (n : ℝ) * t + t ^ 2 / 2 := hΔ_def
          _ ≤ ((n : ℝ) - 1) * (s - s ^ 2 / 2) - Real.sqrt (n : ℝ) * t + t ^ 2 / 2 := by linarith only [h1]
          _ = -s + s ^ 2 / 2 := halg
          _ ≤ 1 := by linarith only [hu1, hs2]
      have hM_nn : 0 ≤ M ^ 2 + M ^ 3 + M ^ 4 := by positivity
      linarith only [hΔ_le1, hM_nn, hBM_def]
    · have habs_t : |t| = t := abs_of_pos ht0
      have hMdiv : M / Real.sqrt (n : ℝ) ≤ 1 := by
        rw [div_le_one hsn]; linarith only [hsn_M, hM]
      have h2 := pow_le_pow_left₀ ht0.le htM 2
      have h3 := pow_le_pow_left₀ ht0.le htM 3
      have h4 := pow_le_pow_left₀ ht0.le htM 4
      have hdiv1 : t / Real.sqrt (n : ℝ) ≤ M / Real.sqrt (n : ℝ) := by gcongr
      have hdiv2 : (t ^ 2 + t ^ 3 + t ^ 4) / Real.sqrt (n : ℝ) ≤ M ^ 2 + M ^ 3 + M ^ 4 := by
        calc (t ^ 2 + t ^ 3 + t ^ 4) / Real.sqrt (n : ℝ)
            ≤ (M ^ 2 + M ^ 3 + M ^ 4) / Real.sqrt (n : ℝ) := by gcongr
          _ ≤ (M ^ 2 + M ^ 3 + M ^ 4) / 1 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hsn_ge4])
          _ = M ^ 2 + M ^ 3 + M ^ 4 := div_one _
      have hsplit : (t + t ^ 2 + t ^ 3 + t ^ 4) / Real.sqrt (n : ℝ) =
          t / Real.sqrt (n : ℝ) + (t ^ 2 + t ^ 3 + t ^ 4) / Real.sqrt (n : ℝ) := by ring
      rw [habs_t] at hΔ_abs
      linarith only [le_abs_self Δ, hΔ_abs, hsplit, hdiv1, hMdiv, hdiv2, hBM_def]
  have hrewrite : gDens n t - φ t =
      φ t * ((cNorm n * Real.sqrt (2 * Real.pi) - 1) * Real.exp Δ + (Real.exp Δ - 1)) := by
    rw [gDens_eq_cNorm_exp n (by omega) hy, φ_eq]
    have hexp_eq : Real.exp (((n : ℝ) - 1) * Real.log (1 + s) - Real.sqrt (n : ℝ) * t) =
        Real.exp (-t ^ 2 / 2) * Real.exp Δ := by
      rw [← Real.exp_add]; congr 1; rw [hΔ_def]; ring
    rw [hexp_eq]
    have h2pi : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    field_simp [h2pi]; ring
  have hBM_pos : 0 ≤ BM := by rw [hBM_def]; positivity
  have hexpΔ_le : Real.exp Δ ≤ Real.exp BM := Real.exp_le_exp.mpr hΔ_upper
  have hexp_max_le : Real.exp (max Δ 0) ≤ Real.exp BM :=
    Real.exp_le_exp.mpr (max_le hΔ_upper hBM_pos)
  have hc := one_sub_cNorm_mul_le n (by omega)
  have htermA : Real.sqrt (n : ℝ) * |(cNorm n * Real.sqrt (2 * Real.pi) - 1) * Real.exp Δ| ≤
      Real.exp BM := by
    rw [abs_mul, abs_sub_comm, abs_of_nonneg hc.1, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.sqrt (n : ℝ) * (1 - cNorm n * Real.sqrt (2 * Real.pi)) ≤ 1 := by
      calc Real.sqrt (n : ℝ) * (1 - cNorm n * Real.sqrt (2 * Real.pi))
          ≤ Real.sqrt (n : ℝ) * (1 / (12 * (n : ℝ))) := mul_le_mul_of_nonneg_left hc.2 hsn.le
        _ = 1 / (12 * Real.sqrt (n : ℝ)) := by
            calc Real.sqrt (n : ℝ) * (1 / (12 * (n : ℝ)))
                = Real.sqrt (n : ℝ) / (12 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))) := by rw [hsq]; ring
              _ = 1 / (12 * Real.sqrt (n : ℝ)) := by field_simp [ne_of_gt hsn]
        _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hsn_ge4]
    calc Real.sqrt (n : ℝ) * ((1 - cNorm n * Real.sqrt (2 * Real.pi)) * Real.exp Δ)
        = (Real.sqrt (n : ℝ) * (1 - cNorm n * Real.sqrt (2 * Real.pi))) * Real.exp Δ := by ring
      _ ≤ 1 * Real.exp BM := mul_le_mul h1 hexpΔ_le (Real.exp_pos _).le (by norm_num)
      _ = Real.exp BM := one_mul _
  have htermB : Real.sqrt (n : ℝ) * |Real.exp Δ - 1| ≤
      Real.exp BM * (|t| + t ^ 2 + |t| ^ 3 + t ^ 4) := by
    have h1 := abs_exp_sub_one_le_mul_exp_max Δ
    have h2 : Real.sqrt (n : ℝ) * |Δ| ≤ |t| + t ^ 2 + |t| ^ 3 + t ^ 4 := by
      calc Real.sqrt (n : ℝ) * |Δ|
          ≤ Real.sqrt (n : ℝ) * ((|t| + t ^ 2 + |t| ^ 3 + t ^ 4) / Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hΔ_abs hsn.le
        _ = |t| + t ^ 2 + |t| ^ 3 + t ^ 4 := mul_div_cancel₀ _ (ne_of_gt hsn)
    calc Real.sqrt (n : ℝ) * |Real.exp Δ - 1|
        ≤ Real.sqrt (n : ℝ) * (|Δ| * Real.exp (max Δ 0)) :=
          mul_le_mul_of_nonneg_left h1 hsn.le
      _ = (Real.sqrt (n : ℝ) * |Δ|) * Real.exp (max Δ 0) := by ring
      _ ≤ (|t| + t ^ 2 + |t| ^ 3 + t ^ 4) * Real.exp BM :=
          mul_le_mul h2 hexp_max_le (Real.exp_pos _).le (by positivity)
      _ = Real.exp BM * (|t| + t ^ 2 + |t| ^ 3 + t ^ 4) := by ring
  have hnn2 : 0 ≤ 4 * |t| * Real.exp (-t ^ 2 / 4) := by positivity
  rw [hrewrite, norm_mul, norm_mul, Real.norm_of_nonneg hsn.le,
    Real.norm_of_nonneg (φ_nonneg t), Real.norm_eq_abs]
  have htri : |(cNorm n * Real.sqrt (2 * Real.pi) - 1) * Real.exp Δ + (Real.exp Δ - 1)| ≤
      |(cNorm n * Real.sqrt (2 * Real.pi) - 1) * Real.exp Δ| + |Real.exp Δ - 1| := abs_add_le _ _
  have hcomb : Real.sqrt (n : ℝ) *
      |(cNorm n * Real.sqrt (2 * Real.pi) - 1) * Real.exp Δ + (Real.exp Δ - 1)| ≤
      Real.exp BM * (1 + |t| + t ^ 2 + |t| ^ 3 + t ^ 4) := by
    have := mul_le_mul_of_nonneg_left htri hsn.le
    linarith only [this, htermA, htermB]
  have hmul := mul_le_mul_of_nonneg_right hcomb (φ_nonneg t)
  calc Real.sqrt (n : ℝ) * (φ t * |(cNorm n * Real.sqrt (2 * Real.pi) - 1) * Real.exp Δ + (Real.exp Δ - 1)|)
      = (Real.sqrt (n : ℝ) * |(cNorm n * Real.sqrt (2 * Real.pi) - 1) * Real.exp Δ + (Real.exp Δ - 1)|) * φ t := by ring
    _ ≤ Real.exp BM * (1 + |t| + t ^ 2 + |t| ^ 3 + t ^ 4) * φ t := hmul
    _ ≤ Real.exp BM * (1 + |t| + t ^ 2 + |t| ^ 3 + t ^ 4) * φ t + 4 * |t| * Real.exp (-t ^ 2 / 4) := by
        linarith only [hnn2]

/-- Dominating bound on `√n |gDens n t - φ t|` for all `t ≤ M` and large `n`. -/
lemma sqrt_mul_abs_gDens_sub_φ_le (M : ℝ) (hM : 1 ≤ M) :
    ∀ᶠ n : ℕ in atTop, ∀ t ≤ M,
      ‖Real.sqrt (n : ℝ) * (gDens n t - φ t)‖ ≤
        Real.exp (1 + M ^ 2 + M ^ 3 + M ^ 4) *
          (1 + |t| + t ^ 2 + |t| ^ 3 + t ^ 4) * φ t +
        4 * |t| * Real.exp (-t ^ 2 / 4) := by
  have hN : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hN.eventually_ge_atTop (2 * M), eventually_ge_atTop 16] with n hsn_M hn
  intro t htM
  by_cases htl : t ≤ -Real.sqrt (n : ℝ) / 2
  · exact sqrt_mul_abs_gDens_sub_φ_le_tail M n hn htl
  · push Not at htl
    exact sqrt_mul_abs_gDens_sub_φ_le_mid M hM n hn hsn_M htl htM

/-- Uniform convergence of `√n (Fn n y - Φ y)` to `((1 - y²) / 3) φ(y)` on `(-∞, M]`. -/
lemma uniform_tendsto_Fn_sub_Φ (M : ℝ) (hM : 1 ≤ M) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ y ≤ M,
      |Real.sqrt (n : ℝ) * (Fn n y - Φ y) - ((1 - y ^ 2) / 3) * φ y| ≤ ε := by
  intro ε hε
  let g : ℕ → ℝ → ℝ := fun n t =>
    ‖Real.sqrt (n : ℝ) * (gDens n t - φ t) - ((t ^ 3 - 3 * t) / 3) * φ t‖
  let B : ℝ → ℝ := fun t =>
    (Real.exp (1 + M ^ 2 + M ^ 3 + M ^ 4) * (1 + |t| + t ^ 2 + |t| ^ 3 + t ^ 4) * φ t +
      4 * |t| * Real.exp (-t ^ 2 / 4)) + (|t| ^ 3 * φ t + |t| * φ t)
  have hB_int : Integrable B := by
    have h0 : Integrable (fun t : ℝ => φ t) := integrable_φ
    have h1 : Integrable (fun t : ℝ => |t| * φ t) := by simpa using integrable_abs_pow_mul_φ 1
    have h2 : Integrable (fun t : ℝ => t ^ 2 * φ t) := by simpa [sq_abs] using integrable_abs_pow_mul_φ 2
    have h3 : Integrable (fun t : ℝ => |t| ^ 3 * φ t) := integrable_abs_pow_mul_φ 3
    have h4 : Integrable (fun t : ℝ => t ^ 4 * φ t) := by
      have : (fun t : ℝ => t ^ 4 * φ t) = fun t => |t| ^ 4 * φ t := by
        ext t
        have ht4 : t ^ 4 = |t| ^ 4 := by
          calc t ^ 4 = (t ^ 2) ^ 2 := by ring
            _ = (|t| ^ 2) ^ 2 := by rw [sq_abs]
            _ = |t| ^ 4 := by ring
        rw [ht4]
      rw [this]; exact integrable_abs_pow_mul_φ 4
    have hexp4 : Integrable (fun t : ℝ => 4 * |t| * Real.exp (-t ^ 2 / 4)) := by
      have : (fun t : ℝ => 4 * |t| * Real.exp (-t ^ 2 / 4)) =
          fun t => 4 * (|t| ^ 1 * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) := by
        ext t; simp only [pow_one]; ring_nf
      rw [this]
      exact (integrable_abs_pow_mul_exp_neg_sq 1 (by norm_num)).const_mul 4
    have hpoly : Integrable (fun t : ℝ =>
        Real.exp (1 + M ^ 2 + M ^ 3 + M ^ 4) * (1 + |t| + t ^ 2 + |t| ^ 3 + t ^ 4) * φ t) := by
      have : (fun t : ℝ => Real.exp (1 + M ^ 2 + M ^ 3 + M ^ 4) * (1 + |t| + t ^ 2 + |t| ^ 3 + t ^ 4) * φ t) =
          fun t => Real.exp (1 + M ^ 2 + M ^ 3 + M ^ 4) *
            ((((φ t + |t| * φ t) + t ^ 2 * φ t) + |t| ^ 3 * φ t) + t ^ 4 * φ t) := by ext t; ring
      rw [this]
      exact ((((h0.add h1).add h2).add h3).add h4).const_mul _
    exact (hpoly.add hexp4).add (h3.add h1)
  have hL1_zero : Tendsto (fun n : ℕ => ∫ t in Set.Iic M, g n t) atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∫ _ in Set.Iic M, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence B
      (Eventually.of_forall fun n => by
        have hm1 : Measurable (gDens n) := measurable_gDens n
        have hm2 : Measurable φ := continuous_φ.measurable
        exact (by fun_prop : Measurable (g n)).aestronglyMeasurable)
      ?_ hB_int.integrableOn ?_
    · filter_upwards [sqrt_mul_abs_gDens_sub_φ_le M hM] with n hn
      filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have h1 := hn t (Set.mem_Iic.mp ht)
      have h2 := norm_edgeworth_density_le t
      calc ‖Real.sqrt (n : ℝ) * (gDens n t - φ t) - ((t ^ 3 - 3 * t) / 3) * φ t‖
          ≤ ‖Real.sqrt (n : ℝ) * (gDens n t - φ t)‖ + ‖((t ^ 3 - 3 * t) / 3) * φ t‖ := norm_sub_le _ _
        _ ≤ B t := by simp only [B]; linarith
    · refine ae_of_all _ fun t => ?_
      have ht := tendsto_sqrt_mul_gDens_sub_φ t
      have hsub := (ht.sub (tendsto_const_nhds (x := ((t ^ 3 - 3 * t) / 3) * φ t))).norm
      rw [sub_self, norm_zero] at hsub
      exact hsub
  filter_upwards [hL1_zero.eventually (gt_mem_nhds hε), eventually_ge_atTop 1,
    sqrt_mul_abs_gDens_sub_φ_le M hM] with n hL1 hn hbound
  intro y hyM
  have hint_gφ : Integrable (fun t : ℝ => Real.sqrt (n : ℝ) * (gDens n t - φ t)) :=
    ((integrable_gDens n hn).sub integrable_φ).const_mul (Real.sqrt (n : ℝ))
  have heq : Real.sqrt (n : ℝ) * (Fn n y - Φ y) - ((1 - y ^ 2) / 3) * φ y =
      ∫ t in Set.Iic y, (Real.sqrt (n : ℝ) * (gDens n t - φ t) - ((t ^ 3 - 3 * t) / 3) * φ t) := by
    rw [Fn, Φ, ← integral_Iic_edgeworth_density y,
      ← integral_sub (integrable_gDens n hn).integrableOn integrable_φ.integrableOn,
      ← integral_const_mul,
      integral_sub hint_gφ.integrableOn integrable_edgeworth_density.integrableOn]
  have hg_intM : IntegrableOn (g n) (Set.Iic M) := by
    refine hB_int.integrableOn.mono' (by
      have hm1 : Measurable (gDens n) := measurable_gDens n
      have hm2 : Measurable φ := continuous_φ.measurable
      exact (by fun_prop : Measurable (g n)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have h1 := hbound t (Set.mem_Iic.mp ht)
    have h2 := norm_edgeworth_density_le t
    calc ‖Real.sqrt (n : ℝ) * (gDens n t - φ t) - ((t ^ 3 - 3 * t) / 3) * φ t‖
        ≤ ‖Real.sqrt (n : ℝ) * (gDens n t - φ t)‖ + ‖((t ^ 3 - 3 * t) / 3) * φ t‖ := norm_sub_le _ _
      _ ≤ B t := by simp only [B]; linarith
  calc |Real.sqrt (n : ℝ) * (Fn n y - Φ y) - ((1 - y ^ 2) / 3) * φ y|
      = ‖∫ t in Set.Iic y, (Real.sqrt (n : ℝ) * (gDens n t - φ t) - ((t ^ 3 - 3 * t) / 3) * φ t)‖ := by
        rw [heq, Real.norm_eq_abs]
    _ ≤ ∫ t in Set.Iic y, g n t := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Iic M, g n t :=
        setIntegral_mono_set hg_intM (ae_of_all _ fun _ => norm_nonneg _)
          (Eventually.of_forall (Set.Iic_subset_Iic.mpr hyM))
    _ ≤ ε := hL1.le

/-- Uniform convergence `√n (Tn n z - z) → (z² - 1) / 3` on `[-M, M]`. -/
lemma uniform_tendsto_Tn_sub_id (M : ℝ) (hM : 1 ≤ M) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ z ∈ Set.Icc (-M) M,
      |Real.sqrt (n : ℝ) * (Tn n z - z) - (z ^ 2 - 1) / 3| ≤ ε := by
  intro ε hε
  set M' := M + M ^ 2 + ε + 1 with hM'_def
  have hM' : 1 ≤ M' := by nlinarith [hM'_def]
  have hφ_min : 0 < φ M := φ_pos M
  have hφ_ge : ∀ z ∈ Set.Icc (-M) M, φ M ≤ φ z := by
    intro z hz
    rw [φ_eq, φ_eq]
    have hsq : z ^ 2 ≤ M ^ 2 := by nlinarith [hz.1, hz.2]
    gcongr
  set δ := ε * φ M / 4 with hδ_def
  have hδ : 0 < δ := by rw [hδ_def]; positivity
  -- Uniform continuity of `φ` and `ψ(y) = ((1 - y²)/3) φ(y)` on `[-M', M']`.
  let ψ : ℝ → ℝ := fun y => ((1 - y ^ 2) / 3) * φ y
  have hcont_ψ : Continuous ψ :=
    ((continuous_const.sub (continuous_pow 2)).div_const 3).mul continuous_φ
  have huc_φ : UniformContinuousOn φ (Set.Icc (-M') M') :=
    isCompact_Icc.uniformContinuousOn_of_continuous continuous_φ.continuousOn
  have huc_ψ : UniformContinuousOn ψ (Set.Icc (-M') M') :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcont_ψ.continuousOn
  set C := M ^ 2 / 3 + 1 + ε with hC_def
  have hC : 0 < C := by rw [hC_def]; positivity
  obtain ⟨η₁, hη₁, hφ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc_φ (δ / C) (by positivity)
  obtain ⟨η₂, hη₂, hψ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc_ψ δ hδ
  have hN : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [uniform_tendsto_Fn_sub_Φ M' hM' δ hδ,
    hN.eventually_ge_atTop (max 1 (max (C / η₁ + 1) (C / η₂ + 1))),
    eventually_ge_atTop 1] with n hFn hsn_big hn
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hsn_ge1 : 1 ≤ Real.sqrt (n : ℝ) := le_trans (le_max_left _ _) hsn_big
  have hsn_η₁ : C / Real.sqrt (n : ℝ) < η₁ := by
    have h1 : C / η₁ + 1 ≤ Real.sqrt (n : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hsn_big
    rw [div_lt_iff₀ hsn]
    have h2 : C / η₁ < Real.sqrt (n : ℝ) := by linarith
    rwa [div_lt_iff₀ hη₁, mul_comm] at h2
  have hsn_η₂ : C / Real.sqrt (n : ℝ) < η₂ := by
    have h1 : C / η₂ + 1 ≤ Real.sqrt (n : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hsn_big
    rw [div_lt_iff₀ hsn]
    have h2 : C / η₂ < Real.sqrt (n : ℝ) := by linarith
    rwa [div_lt_iff₀ hη₂, mul_comm] at h2
  intro z hz
  have hz2 : z ^ 2 ≤ M ^ 2 := by nlinarith [hz.1, hz.2]
  have hz_mem' : z ∈ Set.Icc (-M') M' := by
    have h0 : 0 ≤ M ^ 2 + ε + 1 := by positivity
    constructor <;> linarith [hz.1, hz.2, hM'_def]
  have hΦ_lin : ∀ c : ℝ, |c| ≤ C →
      |Real.sqrt (n : ℝ) * (Φ (z + c / Real.sqrt (n : ℝ)) - Φ z) - c * φ z| ≤ δ := by
    intro c hc
    have hstep : |c / Real.sqrt (n : ℝ)| < η₁ := by
      rw [abs_div, abs_of_pos hsn]
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right hc hsn.le) hsn_η₁
    have hstep_le : |c / Real.sqrt (n : ℝ)| ≤ M ^ 2 + ε + 1 := by
      rw [abs_div, abs_of_pos hsn]
      calc |c| / Real.sqrt (n : ℝ) ≤ C / 1 := div_le_div₀ hC.le hc (by norm_num) hsn_ge1
        _ ≤ M ^ 2 + ε + 1 := by rw [div_one, hC_def]; nlinarith
    have hdiff_int : Φ (z + c / Real.sqrt (n : ℝ)) - Φ z - (c / Real.sqrt (n : ℝ)) * φ z =
        ∫ t in z..(z + c / Real.sqrt (n : ℝ)), (φ t - φ z) := by
      have h1 : Φ (z + c / Real.sqrt (n : ℝ)) - Φ z = ∫ t in z..(z + c / Real.sqrt (n : ℝ)), φ t := by
        rcases le_or_gt 0 c with hc0 | hc0
        · exact Φ_sub_Φ (by linarith [div_nonneg hc0 hsn.le])
        · rw [intervalIntegral.integral_symm]
          have := Φ_sub_Φ (a := z + c / Real.sqrt (n : ℝ)) (b := z)
            (by linarith [div_neg_of_neg_of_pos hc0 hsn])
          linarith
      rw [h1, intervalIntegral.integral_sub (continuous_φ.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const]
      simp [smul_eq_mul]
    have hbound : ∀ t ∈ Set.uIcc z (z + c / Real.sqrt (n : ℝ)),
        ‖φ t - φ z‖ ≤ δ / C := by
      intro t ht
      have htz_le : |t - z| ≤ |c / Real.sqrt (n : ℝ)| := by
        rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      have hdist : dist t z < η₁ := by rw [Real.dist_eq]; exact lt_of_le_of_lt htz_le hstep
      have ht_mem : t ∈ Set.Icc (-M') M' := by
        have htz : |t - z| ≤ M ^ 2 + ε + 1 := le_trans htz_le hstep_le
        constructor <;> linarith [hz.1, hz.2, (abs_le.mp htz).1, (abs_le.mp htz).2, hM'_def]
      have huc := hφ_uc t ht_mem z hz_mem' hdist
      rw [Real.dist_eq] at huc
      exact le_of_lt huc
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t ht => hbound t (Set.uIoc_subset_uIcc ht))
    rw [← Real.norm_eq_abs]
    have heq : Real.sqrt (n : ℝ) * (Φ (z + c / Real.sqrt (n : ℝ)) - Φ z) - c * φ z =
        Real.sqrt (n : ℝ) * (Φ (z + c / Real.sqrt (n : ℝ)) - Φ z - (c / Real.sqrt (n : ℝ)) * φ z) := by
      field_simp [ne_of_gt hsn]
    rw [heq, hdiff_int, norm_mul, Real.norm_of_nonneg hsn.le]
    calc Real.sqrt (n : ℝ) * ‖∫ t in z..(z + c / Real.sqrt (n : ℝ)), (φ t - φ z)‖
        ≤ Real.sqrt (n : ℝ) * (δ / C * |(z + c / Real.sqrt (n : ℝ)) - z|) :=
          mul_le_mul_of_nonneg_left hint_le hsn.le
      _ = δ / C * |c| := by
          rw [add_sub_cancel_left, abs_div, abs_of_pos hsn]
          field_simp [ne_of_gt hsn]
      _ ≤ δ / C * C := by gcongr
      _ = δ := div_mul_cancel₀ _ (ne_of_gt hC)
  have h4δ : 4 * δ ≤ ε * φ z := by
    rw [hδ_def]; have := hφ_ge z hz; nlinarith
  -- Upper bound: `Tn n z ≤ z + ((z² - 1)/3 + ε) / √n`
  set c_hi := (z ^ 2 - 1) / 3 + ε with hc_hi_def
  have hc_hi : |c_hi| ≤ C := by
    rw [hc_hi_def, hC_def, abs_le]; constructor <;> linarith [sq_nonneg z]
  set y_hi := z + c_hi / Real.sqrt (n : ℝ) with hy_hi_def
  have hy_hi_mem : y_hi ∈ Set.Icc (-M') M' := by
    have hstep : |c_hi / Real.sqrt (n : ℝ)| ≤ M ^ 2 + ε + 1 := by
      rw [abs_div, abs_of_pos hsn]
      calc |c_hi| / Real.sqrt (n : ℝ) ≤ C / 1 := div_le_div₀ hC.le hc_hi (by norm_num) hsn_ge1
        _ ≤ M ^ 2 + ε + 1 := by rw [div_one, hC_def]; nlinarith
    constructor <;> linarith [hz.1, hz.2, (abs_le.mp hstep).1, (abs_le.mp hstep).2, hy_hi_def, hM'_def]
  have hψ_hi : |ψ y_hi - ψ z| < δ := by
    have hdist : dist y_hi z < η₂ := by
      rw [Real.dist_eq, show y_hi - z = c_hi / Real.sqrt (n : ℝ) by linarith [hy_hi_def],
        abs_div, abs_of_pos hsn]
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right hc_hi hsn.le) hsn_η₂
    simpa [Real.dist_eq] using hψ_uc y_hi hy_hi_mem z hz_mem' hdist
  have hFn_hi : |Real.sqrt (n : ℝ) * (Fn n y_hi - Φ y_hi) - ψ y_hi| ≤ δ := hFn y_hi hy_hi_mem.2
  have hΦ_hi : |Real.sqrt (n : ℝ) * (Φ y_hi - Φ z) - c_hi * φ z| ≤ δ := by
    rw [hy_hi_def]; exact hΦ_lin c_hi hc_hi
  have hupper : Tn n z ≤ y_hi := by
    rw [Tn_le_iff n hn z y_hi]
    have hpos : 0 < Real.sqrt (n : ℝ) * (Fn n y_hi - Φ z) := by
      have hdecomp : Real.sqrt (n : ℝ) * (Fn n y_hi - Φ z) =
          (Real.sqrt (n : ℝ) * (Fn n y_hi - Φ y_hi) - ψ y_hi) +
          (ψ y_hi - ψ z) +
          (Real.sqrt (n : ℝ) * (Φ y_hi - Φ z) - c_hi * φ z) +
          ε * φ z := by
        have : ψ z + c_hi * φ z = ε * φ z := by
          simp only [ψ]; rw [hc_hi_def]; ring
        linarith
      linarith [(abs_le.mp hFn_hi).1, (abs_lt.mp hψ_hi).1, (abs_le.mp hΦ_hi).1, h4δ]
    have := pos_of_mul_pos_right hpos hsn.le
    linarith
  -- Lower bound: `z + ((z² - 1)/3 - ε) / √n ≤ Tn n z`
  set c_lo := (z ^ 2 - 1) / 3 - ε with hc_lo_def
  have hc_lo : |c_lo| ≤ C := by
    rw [hc_lo_def, hC_def, abs_le]; constructor <;> linarith [sq_nonneg z]
  set y_lo := z + c_lo / Real.sqrt (n : ℝ) with hy_lo_def
  have hy_lo_mem : y_lo ∈ Set.Icc (-M') M' := by
    have hstep : |c_lo / Real.sqrt (n : ℝ)| ≤ M ^ 2 + ε + 1 := by
      rw [abs_div, abs_of_pos hsn]
      calc |c_lo| / Real.sqrt (n : ℝ) ≤ C / 1 := div_le_div₀ hC.le hc_lo (by norm_num) hsn_ge1
        _ ≤ M ^ 2 + ε + 1 := by rw [div_one, hC_def]; nlinarith
    constructor <;> linarith [hz.1, hz.2, (abs_le.mp hstep).1, (abs_le.mp hstep).2, hy_lo_def, hM'_def]
  have hψ_lo : |ψ y_lo - ψ z| < δ := by
    have hdist : dist y_lo z < η₂ := by
      rw [Real.dist_eq, show y_lo - z = c_lo / Real.sqrt (n : ℝ) by linarith [hy_lo_def],
        abs_div, abs_of_pos hsn]
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right hc_lo hsn.le) hsn_η₂
    simpa [Real.dist_eq] using hψ_uc y_lo hy_lo_mem z hz_mem' hdist
  have hFn_lo : |Real.sqrt (n : ℝ) * (Fn n y_lo - Φ y_lo) - ψ y_lo| ≤ δ := hFn y_lo hy_lo_mem.2
  have hΦ_lo : |Real.sqrt (n : ℝ) * (Φ y_lo - Φ z) - c_lo * φ z| ≤ δ := by
    rw [hy_lo_def]; exact hΦ_lin c_lo hc_lo
  have hlower : y_lo ≤ Tn n z := by
    rw [le_Tn_iff n hn z y_lo]
    have hneg : Real.sqrt (n : ℝ) * (Fn n y_lo - Φ z) < 0 := by
      have hdecomp : Real.sqrt (n : ℝ) * (Fn n y_lo - Φ z) =
          (Real.sqrt (n : ℝ) * (Fn n y_lo - Φ y_lo) - ψ y_lo) +
          (ψ y_lo - ψ z) +
          (Real.sqrt (n : ℝ) * (Φ y_lo - Φ z) - c_lo * φ z) -
          ε * φ z := by
        have : ψ z + c_lo * φ z = -ε * φ z := by
          simp only [ψ]; rw [hc_lo_def]; ring
        linarith
      linarith [(abs_le.mp hFn_lo).2, (abs_lt.mp hψ_lo).2, (abs_le.mp hΦ_lo).2, h4δ]
    have : Fn n y_lo - Φ z < 0 := by
      by_contra h
      push Not at h
      have := mul_nonneg hsn.le h
      linarith
    linarith
  rw [abs_le]
  have hu' : Real.sqrt (n : ℝ) * (Tn n z - z) ≤ c_hi := by
    have := mul_le_mul_of_nonneg_left (show Tn n z - z ≤ c_hi / Real.sqrt (n : ℝ) by linarith [hy_hi_def]) hsn.le
    rwa [mul_div_cancel₀ _ (ne_of_gt hsn)] at this
  have hl' : c_lo ≤ Real.sqrt (n : ℝ) * (Tn n z - z) := by
    have := mul_le_mul_of_nonneg_left (show c_lo / Real.sqrt (n : ℝ) ≤ Tn n z - z by linarith [hy_lo_def]) hsn.le
    rwa [mul_div_cancel₀ _ (ne_of_gt hsn)] at this
  constructor <;> linarith [hc_hi_def, hc_lo_def]

/-! ### Lemma 1D-B: Global Tail Bound `|√n (Tn n z - z)| ≤ 8 (1 + z²)` and `L^m` Convergence -/

/-- Case 1 (right-tail upper): `gDens n (t + t²/√n) * (1 + 2t/√n) ≤ φ t` for `t ≥ 2, n ≥ 100`. -/
lemma gDens_comp_h1_le_φ (n : ℕ) (hn : 100 ≤ n) {t : ℝ} (ht : 2 ≤ t) :
    gDens n (t + t ^ 2 / Real.sqrt (n : ℝ)) * (1 + 2 * t / Real.sqrt (n : ℝ)) ≤ φ t := by
  have hsn : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hsn10 : 10 ≤ Real.sqrt (n : ℝ) := by
    rw [show (10 : ℝ) = Real.sqrt 100 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
  set s₀ := 2 / Real.sqrt (n : ℝ) with hs₀_def
  set s := t / Real.sqrt (n : ℝ) with hs_def
  have hs₀_pos : 0 < s₀ := by rw [hs₀_def]; positivity
  have hs₀_le : s₀ ≤ 1 / 5 := by
    rw [hs₀_def, div_le_iff₀ hsn]; linarith only [hsn10]
  have hs_ge : s₀ ≤ s := by rw [hs₀_def, hs_def]; exact div_le_div_of_nonneg_right ht hsn.le
  have hns₀2 : (n : ℝ) * s₀ ^ 2 = 4 := by
    rw [hs₀_def, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    field_simp [ne_of_gt hn_pos]; norm_num
  let f₁ : ℝ → ℝ := fun x =>
    ((n : ℝ) - 1) * Real.log (1 + x + x ^ 2) - (n : ℝ) * (x + x ^ 2 / 2) + Real.log (1 + 2 * x)
  have hf₁_deriv : ∀ x : ℝ, s₀ ≤ x →
      HasDerivAt f₁
        ((1 - 2 * x - 2 * x ^ 2 - (n : ℝ) * x ^ 2 * (2 + 5 * x + 2 * x ^ 2)) /
          ((1 + x + x ^ 2) * (1 + 2 * x))) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hs₀_pos hx
    have hq_pos : 0 < 1 + x + x ^ 2 := by positivity
    have hl_pos : 0 < 1 + 2 * x := by positivity
    have h1 : HasDerivAt (fun u : ℝ => 1 + u + u ^ 2) (1 + 2 * x) x :=
      (((hasDerivAt_id x).const_add 1).add (hasDerivAt_pow 2 x)).congr_deriv (by ring)
    have hlog1 : HasDerivAt (fun u : ℝ => ((n : ℝ) - 1) * Real.log (1 + u + u ^ 2))
        (((n : ℝ) - 1) * ((1 + 2 * x) / (1 + x + x ^ 2))) x :=
      (h1.log (ne_of_gt hq_pos)).const_mul _
    have hpoly : HasDerivAt (fun u : ℝ => (n : ℝ) * (u + u ^ 2 / 2)) ((n : ℝ) * (1 + x)) x :=
      (((hasDerivAt_id x).add ((hasDerivAt_pow 2 x).div_const 2)).const_mul _).congr_deriv (by ring)
    have h2 : HasDerivAt (fun u : ℝ => 1 + 2 * u) 2 x :=
      (((hasDerivAt_id x).const_mul 2).const_add 1).congr_deriv (by ring)
    have hlog2 : HasDerivAt (fun u : ℝ => Real.log (1 + 2 * u)) (2 / (1 + 2 * x)) x :=
      h2.log (ne_of_gt hl_pos)
    exact ((hlog1.sub hpoly).add hlog2).congr_deriv (by
      field_simp [ne_of_gt hq_pos, ne_of_gt hl_pos]; ring)
  have hf₁_anti : AntitoneOn f₁ (Set.Ici s₀) :=
    antitoneOn_of_deriv_nonpos (convex_Ici s₀)
      (fun x hx => (hf₁_deriv x (Set.mem_Ici.mp hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hf₁_deriv x (le_of_lt (Set.mem_Ioi.mp (interior_Ici.subset hx)))).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hxge : s₀ ≤ x := le_of_lt (Set.mem_Ioi.mp (interior_Ici.subset hx))
        have hxpos : 0 < x := lt_of_lt_of_le hs₀_pos hxge
        rw [(hf₁_deriv x hxge).deriv]
        apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
        have hnx2 : 4 ≤ (n : ℝ) * x ^ 2 := by
          have : s₀ ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hs₀_pos.le hxge 2
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          calc (4 : ℝ) = (n : ℝ) * s₀ ^ 2 := hns₀2.symm
            _ ≤ (n : ℝ) * x ^ 2 := mul_le_mul_of_nonneg_left this hn_nn
        have hfac : 2 ≤ 2 + 5 * x + 2 * x ^ 2 := by linarith only [hxpos, sq_nonneg x]
        have hprod : 8 ≤ (n : ℝ) * x ^ 2 * (2 + 5 * x + 2 * x ^ 2) := by
          calc (8 : ℝ) = 4 * 2 := by norm_num
            _ ≤ (n : ℝ) * x ^ 2 * (2 + 5 * x + 2 * x ^ 2) :=
                mul_le_mul hnx2 hfac (by norm_num) (by positivity)
        linarith only [hprod, hxpos, sq_nonneg x])
  have hf₁_s₀ : f₁ s₀ ≤ 0 := by
    set u := s₀ + s₀ ^ 2 with hu_def
    have hu_nn : 0 ≤ u := by rw [hu_def]; positivity
    have hlog1 : Real.log (1 + s₀ + s₀ ^ 2) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 := by
      rw [show 1 + s₀ + s₀ ^ 2 = 1 + u by rw [hu_def]; ring]
      exact log_one_add_le_cube hu_nn
    have hlog2 : Real.log (1 + 2 * s₀) ≤ 2 * s₀ := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 * s₀)
      linarith only [this]
    have hn1_nn : 0 ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      linarith only [this]
    have hpoly_eq : ((n : ℝ) - 1) * (u - u ^ 2 / 2 + u ^ 3 / 3) - (n : ℝ) * (s₀ + s₀ ^ 2 / 2) + 2 * s₀ =
        (-(5 / 3) * s₀ + (3 / 2) * s₀ ^ 2 + (14 / 3) * s₀ ^ 3 + (5 / 6) * s₀ ^ 4 - s₀ ^ 5 - s₀ ^ 6 / 3) := by
      have hn_eq : (n : ℝ) = 4 / s₀ ^ 2 := by
        have : s₀ ^ 2 ≠ 0 := by positivity
        field_simp [this]; linarith only [hns₀2]
      rw [hu_def, hn_eq]
      field_simp [ne_of_gt hs₀_pos]
      ring
    have h2 : s₀ ^ 2 ≤ s₀ / 5 := by nlinarith only [hs₀_pos, hs₀_le]
    have h3 : s₀ ^ 3 ≤ s₀ / 25 := by nlinarith only [hs₀_pos, hs₀_le, h2]
    have h4 : s₀ ^ 4 ≤ s₀ / 125 := by nlinarith only [hs₀_pos, hs₀_le, h3]
    have h56 : 0 ≤ s₀ ^ 5 + s₀ ^ 6 / 3 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hlog1 hn1_nn
    simp only [f₁]
    linarith only [h1, hlog2, hpoly_eq, h2, h3, h4, h56, hs₀_pos]
  have hf₁_s : f₁ s ≤ 0 := le_trans (hf₁_anti Set.self_mem_Ici hs_ge hs_ge) hf₁_s₀
  have hy_gt : -Real.sqrt (n : ℝ) < t + t ^ 2 / Real.sqrt (n : ℝ) := by
    have hnn : 0 ≤ t ^ 2 / Real.sqrt (n : ℝ) := by positivity
    linarith only [ht, hsn, hnn]
  rw [gDens_eq_cNorm_exp n (by omega) hy_gt, φ_eq]
  have h1s : 1 + (t + t ^ 2 / Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ) = 1 + s + s ^ 2 := by
    rw [hs_def]; field_simp [ne_of_gt hsn]; ring
  have h12s : 1 + 2 * t / Real.sqrt (n : ℝ) = Real.exp (Real.log (1 + 2 * s)) := by
    rw [Real.exp_log (by positivity), hs_def]; ring
  have hexp_eq : ((n : ℝ) - 1) * Real.log (1 + s + s ^ 2) -
      Real.sqrt (n : ℝ) * (t + t ^ 2 / Real.sqrt (n : ℝ)) + Real.log (1 + 2 * s) =
      -t ^ 2 / 2 + f₁ s := by
    have hns : (n : ℝ) * s = Real.sqrt (n : ℝ) * t := by
      calc (n : ℝ) * s = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (t / Real.sqrt (n : ℝ)) := by
            rw [hsq, hs_def]
        _ = Real.sqrt (n : ℝ) * t := by field_simp [ne_of_gt hsn]
    have hns2 : (n : ℝ) * s ^ 2 = t ^ 2 := by
      rw [hs_def, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      field_simp [ne_of_gt hn_pos]
    have hrt : Real.sqrt (n : ℝ) * (t + t ^ 2 / Real.sqrt (n : ℝ)) = Real.sqrt (n : ℝ) * t + t ^ 2 := by
      field_simp [ne_of_gt hsn]
    simp only [f₁]
    linarith only [hns, hns2, hrt]
  rw [h1s, h12s, mul_assoc, ← Real.exp_add, hexp_eq, Real.exp_add]
  have hexp_f1 : Real.exp (f₁ s) ≤ 1 := Real.exp_le_one_iff.mpr hf₁_s
  have hc := cNorm_le n (by omega)
  calc cNorm n * (Real.exp (-t ^ 2 / 2) * Real.exp (f₁ s))
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-t ^ 2 / 2) * 1) :=
        mul_le_mul hc (mul_le_mul_of_nonneg_left hexp_f1 (Real.exp_pos _).le) (by positivity) (by positivity)
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by ring

lemma Tn_right_upper (n : ℕ) (hn : 100 ≤ n) {z : ℝ} (hz : 2 ≤ z) :
    Tn n z ≤ z + z ^ 2 / Real.sqrt (n : ℝ) := by
  have hsn : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  let h₁ : ℝ → ℝ := fun t => t + t ^ 2 / Real.sqrt (n : ℝ)
  have hstep : ∀ B : ℝ, z ≤ B → Fn n (h₁ B) - Fn n (h₁ z) ≤ Φ B - Φ z := by
    intro B hB
    have hle : h₁ z ≤ h₁ B := by
      simp only [h₁]
      have hsq : z ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (by linarith only [hz]) hB 2
      have : z ^ 2 / Real.sqrt (n : ℝ) ≤ B ^ 2 / Real.sqrt (n : ℝ) := by gcongr
      linarith only [hB, this]
    rw [Fn_sub_Fn n (by omega) hle, Φ_sub_Φ hB]
    have hderiv : ∀ t ∈ Set.uIcc z B, HasDerivAt h₁ (1 + 2 * t / Real.sqrt (n : ℝ)) t := by
      intro t _
      exact ((hasDerivAt_id t).add ((hasDerivAt_pow 2 t).div_const (Real.sqrt (n : ℝ)))).congr_deriv (by ring)
    have hcont_g : ContinuousOn (gDens n) (h₁ '' Set.uIcc z B) := by
      refine (continuousOn_gDens n (by omega)).mono ?_
      rintro _ ⟨t, ht, rfl⟩
      rw [Set.uIcc_of_le hB] at ht
      have ht0 : 0 ≤ t := by linarith only [hz, ht.1]
      have hnn : 0 ≤ t ^ 2 / Real.sqrt (n : ℝ) := by positivity
      exact Set.mem_Ioi.mpr (by simp only [h₁]; linarith only [ht0, hsn, hnn])
    have hcomp := intervalIntegral.integral_comp_mul_deriv' hderiv
      (by fun_prop : Continuous (fun t : ℝ => 1 + 2 * t / Real.sqrt (n : ℝ))).continuousOn hcont_g
    rw [← hcomp]
    refine intervalIntegral.integral_mono_on hB ?_ (continuous_φ.intervalIntegrable z B) ?_
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hB]
      have hg_c : ContinuousOn (fun t => gDens n (h₁ t)) (Set.Icc z B) :=
        (continuousOn_gDens n (by omega)).comp (by fun_prop : Continuous h₁).continuousOn
          fun t ht => Set.mem_Ioi.mpr (by
            have ht0 : 0 ≤ t := by linarith only [hz, ht.1]
            have hnn : 0 ≤ t ^ 2 / Real.sqrt (n : ℝ) := by positivity
            simp only [h₁]; linarith only [ht0, hsn, hnn])
      exact hg_c.mul (by fun_prop : Continuous (fun t : ℝ => 1 + 2 * t / Real.sqrt (n : ℝ))).continuousOn
    · intro t ht
      exact gDens_comp_h1_le_φ n hn (le_trans hz ht.1)
  have hh1_top : Tendsto h₁ atTop atTop := by
    refine tendsto_atTop_mono (fun t => ?_) tendsto_id
    simp only [h₁, id_eq]; linarith [div_nonneg (sq_nonneg t) hsn.le]
  have hlim_lhs : Tendsto (fun B : ℝ => Fn n (h₁ B) - Fn n (h₁ z)) atTop (nhds (1 - Fn n (h₁ z))) :=
    ((tendsto_Fn_atTop n (by omega)).comp hh1_top).sub tendsto_const_nhds
  have hlim_rhs : Tendsto (fun B : ℝ => Φ B - Φ z) atTop (nhds (1 - Φ z)) :=
    tendsto_Φ_atTop.sub tendsto_const_nhds
  have hle_lim : 1 - Fn n (h₁ z) ≤ 1 - Φ z :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (by filter_upwards [eventually_ge_atTop z] with B hB; exact hstep B hB)
  exact (Tn_le_iff n (by omega) z (h₁ z)).mpr (by linarith only [hle_lim])

/-- Case 2 (right-tail lower): `φ t ≤ gDens n t` for `t ≥ 2, n ≥ 100`. -/
lemma φ_le_gDens_right (n : ℕ) (hn : 100 ≤ n) {t : ℝ} (ht : 2 ≤ t) : φ t ≤ gDens n t := by
  have hsn : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hsn10 : 10 ≤ Real.sqrt (n : ℝ) := by
    rw [show (10 : ℝ) = Real.sqrt 100 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
  set s₀ := 2 / Real.sqrt (n : ℝ) with hs₀_def
  set s := t / Real.sqrt (n : ℝ) with hs_def
  have hs₀_pos : 0 < s₀ := by rw [hs₀_def]; positivity
  have hs₀_le : s₀ ≤ 1 / 5 := by rw [hs₀_def, div_le_iff₀ hsn]; linarith only [hsn10]
  have hs_ge : s₀ ≤ s := by rw [hs₀_def, hs_def]; exact div_le_div_of_nonneg_right ht hsn.le
  have hns₀2 : (n : ℝ) * s₀ ^ 2 = 4 := by
    rw [hs₀_def, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    field_simp [ne_of_gt hn_pos]; norm_num
  let f₂ : ℝ → ℝ := fun x =>
    ((n : ℝ) - 1) * Real.log (1 + x) - (n : ℝ) * x + (n : ℝ) * x ^ 2 / 2
  have hf₂_deriv : ∀ x : ℝ, s₀ ≤ x →
      HasDerivAt f₂ (((n : ℝ) * x ^ 2 - 1) / (1 + x)) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hs₀_pos hx
    have h1 : HasDerivAt (fun u : ℝ => ((n : ℝ) - 1) * Real.log (1 + u))
        (((n : ℝ) - 1) / (1 + x)) x :=
      ((((hasDerivAt_id x).const_add 1).log (by simp; linarith only [hx_pos])).const_mul _).congr_deriv (by
        simp; ring)
    have h2 : HasDerivAt (fun u : ℝ => (n : ℝ) * u) (n : ℝ) x :=
      ((hasDerivAt_id x).const_mul _).congr_deriv (by ring)
    have h3 : HasDerivAt (fun u : ℝ => (n : ℝ) * u ^ 2 / 2) ((n : ℝ) * x) x :=
      (((hasDerivAt_pow 2 x).const_mul _).div_const 2).congr_deriv (by ring)
    exact ((h1.sub h2).add h3).congr_deriv (by field_simp [show 1 + x ≠ 0 by linarith only [hx_pos]]; ring)
  have hf₂_mono : MonotoneOn f₂ (Set.Ici s₀) :=
    monotoneOn_of_deriv_nonneg (convex_Ici s₀)
      (fun x hx => (hf₂_deriv x (Set.mem_Ici.mp hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hf₂_deriv x (le_of_lt (Set.mem_Ioi.mp (interior_Ici.subset hx)))).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hxge : s₀ ≤ x := le_of_lt (Set.mem_Ioi.mp (interior_Ici.subset hx))
        have hxpos : 0 < x := lt_of_lt_of_le hs₀_pos hxge
        rw [(hf₂_deriv x hxge).deriv]
        have hnx2 : 4 ≤ (n : ℝ) * x ^ 2 := by
          calc (4 : ℝ) = (n : ℝ) * s₀ ^ 2 := hns₀2.symm
            _ ≤ (n : ℝ) * x ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₀_pos.le hxge 2) (Nat.cast_nonneg n)
        exact div_nonneg (by linarith only [hnx2]) (by linarith only [hxpos]))
  have hf₂_s₀ : 1 / (12 * (n : ℝ)) ≤ f₂ s₀ := by
    have hlog := log_one_add_ge_quartic hs₀_pos.le
    have hn1_nn : 0 ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      linarith only [this]
    have h1 := mul_le_mul_of_nonneg_left hlog hn1_nn
    have hn_eq : (n : ℝ) = 4 / s₀ ^ 2 := by
      have : s₀ ^ 2 ≠ 0 := by positivity
      field_simp [this]; linarith only [hns₀2]
    have halg : ((n : ℝ) - 1) * (s₀ - s₀ ^ 2 / 2 + s₀ ^ 3 / 3 - s₀ ^ 4 / 4) -
        (n : ℝ) * s₀ + (n : ℝ) * s₀ ^ 2 / 2 - 1 / (12 * (n : ℝ)) =
        (1 / 3) * s₀ - (25 / 48) * s₀ ^ 2 - (1 / 3) * s₀ ^ 3 + (1 / 4) * s₀ ^ 4 := by
      rw [hn_eq]; field_simp [ne_of_gt hs₀_pos]; ring
    have h2 : s₀ ^ 2 ≤ s₀ / 5 := by nlinarith only [hs₀_pos, hs₀_le]
    have h3 : s₀ ^ 3 ≤ s₀ / 25 := by nlinarith only [hs₀_pos, hs₀_le, h2]
    have h4 : 0 ≤ s₀ ^ 4 := pow_nonneg hs₀_pos.le 4
    simp only [f₂]
    linarith only [h1, halg, h2, h3, h4, hs₀_pos]
  have hf₂_s : 1 / (12 * (n : ℝ)) ≤ f₂ s := le_trans hf₂_s₀ (hf₂_mono Set.self_mem_Ici hs_ge hs_ge)
  have hy_gt : -Real.sqrt (n : ℝ) < t := by linarith only [ht, hsn]
  rw [gDens_eq_cNorm_exp n (by omega) hy_gt, φ_eq]
  have hlogc := log_cNorm_mul_sqrt_two_pi_ge n (by omega)
  have hnd : -(1 : ℝ) / (12 * (n : ℝ)) = -(1 / (12 * (n : ℝ))) := neg_div _ _
  have htot : 0 ≤ Real.log (cNorm n * Real.sqrt (2 * Real.pi)) + f₂ s := by linarith only [hlogc, hnd, hf₂_s]
  have hexp_ge : 1 ≤ Real.exp (Real.log (cNorm n * Real.sqrt (2 * Real.pi)) + f₂ s) :=
    Real.one_le_exp htot
  rw [Real.exp_add, Real.exp_log (by have := cNorm_pos n (by omega); positivity)] at hexp_ge
  have hexp_eq : ((n : ℝ) - 1) * Real.log (1 + t / Real.sqrt (n : ℝ)) - Real.sqrt (n : ℝ) * t =
      -t ^ 2 / 2 + f₂ s := by
    have hns : (n : ℝ) * s = Real.sqrt (n : ℝ) * t := by
      calc (n : ℝ) * s = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (t / Real.sqrt (n : ℝ)) := by
            rw [hsq, hs_def]
        _ = Real.sqrt (n : ℝ) * t := by field_simp [ne_of_gt hsn]
    have hns2 : (n : ℝ) * s ^ 2 = t ^ 2 := by
      rw [hs_def, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      field_simp [ne_of_gt hn_pos]
    simp only [f₂, hs_def]; linarith only [hns, hns2]
  rw [hexp_eq, Real.exp_add]
  have hmul := mul_le_mul_of_nonneg_left hexp_ge (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2))
  have hcancel : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) *
      (cNorm n * Real.sqrt (2 * Real.pi) * Real.exp (f₂ s)) =
      cNorm n * (Real.exp (-t ^ 2 / 2) * Real.exp (f₂ s)) := by
    have h2pi : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    field_simp [h2pi]
  linarith only [hmul, hcancel]

lemma Tn_right_lower (n : ℕ) (hn : 100 ≤ n) {z : ℝ} (hz : 2 ≤ z) : z ≤ Tn n z := by
  have hstep : ∀ B : ℝ, z ≤ B → Φ B - Φ z ≤ Fn n B - Fn n z := by
    intro B hB
    rw [Φ_sub_Φ hB, Fn_sub_Fn n (by omega) hB]
    exact intervalIntegral.integral_mono_on hB (continuous_φ.intervalIntegrable z B)
      ((integrable_gDens n (by omega)).intervalIntegrable)
      fun t ht => φ_le_gDens_right n hn (le_trans hz ht.1)
  have hlim_lhs : Tendsto (fun B : ℝ => Φ B - Φ z) atTop (nhds (1 - Φ z)) :=
    tendsto_Φ_atTop.sub tendsto_const_nhds
  have hlim_rhs : Tendsto (fun B : ℝ => Fn n B - Fn n z) atTop (nhds (1 - Fn n z)) :=
    (tendsto_Fn_atTop n (by omega)).sub tendsto_const_nhds
  have hle_lim : 1 - Φ z ≤ 1 - Fn n z :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (by filter_upwards [eventually_ge_atTop z] with B hB; exact hstep B hB)
  exact (le_Tn_iff n (by omega) z z).mpr (by linarith only [hle_lim])

/-- Case 3 (left-tail lower): `gDens n t ≤ φ t` for `t ≤ -2, n ≥ 100`. -/
lemma gDens_le_φ_left (n : ℕ) (hn : 100 ≤ n) {t : ℝ} (ht : t ≤ -2) : gDens n t ≤ φ t := by
  by_cases htl : t ≤ -Real.sqrt (n : ℝ)
  · rw [gDens_eq_zero_of_le n htl]; exact φ_nonneg t
  push Not at htl
  have hsn : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hsn10 : 10 ≤ Real.sqrt (n : ℝ) := by
    rw [show (10 : ℝ) = Real.sqrt 100 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
  set s₀ := 2 / Real.sqrt (n : ℝ) with hs₀_def
  set s := -t / Real.sqrt (n : ℝ) with hs_def
  have hs₀_pos : 0 < s₀ := by rw [hs₀_def]; positivity
  have hs₀_le : s₀ ≤ 1 / 5 := by rw [hs₀_def, div_le_iff₀ hsn]; linarith only [hsn10]
  have hs_ge : s₀ ≤ s := by rw [hs₀_def, hs_def]; exact div_le_div_of_nonneg_right (by linarith only [ht]) hsn.le
  have hs_lt1 : s < 1 := by rw [hs_def, div_lt_one hsn]; linarith only [htl]
  have hns₀2 : (n : ℝ) * s₀ ^ 2 = 4 := by
    rw [hs₀_def, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    field_simp [ne_of_gt hn_pos]; norm_num
  let f₃ : ℝ → ℝ := fun x =>
    ((n : ℝ) - 1) * Real.log (1 - x) + (n : ℝ) * x + (n : ℝ) * x ^ 2 / 2
  have hf₃_deriv : ∀ x : ℝ, x < 1 →
      HasDerivAt f₃ ((1 - (n : ℝ) * x ^ 2) / (1 - x)) x := by
    intro x hx
    have h1 : HasDerivAt (fun u : ℝ => ((n : ℝ) - 1) * Real.log (1 - u))
        (-((n : ℝ) - 1) / (1 - x)) x :=
      ((((hasDerivAt_id x).const_sub 1).log (by simp; linarith only [hx])).const_mul _).congr_deriv (by
        simp; ring)
    have h2 : HasDerivAt (fun u : ℝ => (n : ℝ) * u) (n : ℝ) x :=
      ((hasDerivAt_id x).const_mul _).congr_deriv (by ring)
    have h3 : HasDerivAt (fun u : ℝ => (n : ℝ) * u ^ 2 / 2) ((n : ℝ) * x) x :=
      (((hasDerivAt_pow 2 x).const_mul _).div_const 2).congr_deriv (by ring)
    exact ((h1.add h2).add h3).congr_deriv (by field_simp [show 1 - x ≠ 0 by linarith only [hx]]; ring)
  have hf₃_anti : AntitoneOn f₃ (Set.Ico s₀ 1) :=
    antitoneOn_of_deriv_nonpos (convex_Ico s₀ 1)
      (fun x hx => (hf₃_deriv x (Set.mem_Ico.mp hx).2).continuousAt.continuousWithinAt)
      (fun x hx => (hf₃_deriv x (Set.mem_Ioo.mp (interior_Ico.subset hx)).2).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hxge : s₀ ≤ x := le_of_lt (Set.mem_Ioo.mp (interior_Ico.subset hx)).1
        have hxlt : x < 1 := (Set.mem_Ioo.mp (interior_Ico.subset hx)).2
        rw [(hf₃_deriv x hxlt).deriv]
        have hnx2 : 4 ≤ (n : ℝ) * x ^ 2 := by
          calc (4 : ℝ) = (n : ℝ) * s₀ ^ 2 := hns₀2.symm
            _ ≤ (n : ℝ) * x ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₀_pos.le hxge 2) (Nat.cast_nonneg n)
        exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hnx2]) (by linarith only [hxlt]))
  have hf₃_s₀ : f₃ s₀ ≤ 0 := by
    have hlog := log_one_sub_le_cube hs₀_pos.le (by linarith only [hs₀_le])
    have hn1_nn : 0 ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      linarith only [this]
    have h1 := mul_le_mul_of_nonneg_left hlog hn1_nn
    have hn_eq : (n : ℝ) = 4 / s₀ ^ 2 := by
      have : s₀ ^ 2 ≠ 0 := by positivity
      field_simp [this]; linarith only [hns₀2]
    have halg : ((n : ℝ) - 1) * (-s₀ - s₀ ^ 2 / 2 - s₀ ^ 3 / 3) +
        (n : ℝ) * s₀ + (n : ℝ) * s₀ ^ 2 / 2 =
        -(1 / 3) * s₀ + (1 / 2) * s₀ ^ 2 + (1 / 3) * s₀ ^ 3 := by
      rw [hn_eq]; field_simp [ne_of_gt hs₀_pos]; ring
    have h2 : s₀ ^ 2 ≤ s₀ / 5 := by nlinarith only [hs₀_pos, hs₀_le]
    have h3 : s₀ ^ 3 ≤ s₀ / 25 := by nlinarith only [hs₀_pos, hs₀_le, h2]
    simp only [f₃]
    linarith only [h1, halg, h2, h3, hs₀_pos]
  have hf₃_s : f₃ s ≤ 0 :=
    le_trans (hf₃_anti ⟨le_rfl, by linarith only [hs₀_le]⟩ ⟨hs_ge, hs_lt1⟩ hs_ge) hf₃_s₀
  rw [gDens_eq_cNorm_exp n (by omega) htl, φ_eq]
  have h1s : 1 + t / Real.sqrt (n : ℝ) = 1 - s := by rw [hs_def]; ring
  have hexp_eq : ((n : ℝ) - 1) * Real.log (1 - s) - Real.sqrt (n : ℝ) * t = -t ^ 2 / 2 + f₃ s := by
    have hns : (n : ℝ) * s = -Real.sqrt (n : ℝ) * t := by
      calc (n : ℝ) * s = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (-t / Real.sqrt (n : ℝ)) := by
            rw [hsq, hs_def]
        _ = -Real.sqrt (n : ℝ) * t := by field_simp [ne_of_gt hsn]
    have hns2 : (n : ℝ) * s ^ 2 = t ^ 2 := by
      rw [hs_def, div_pow, neg_sq, Real.sq_sqrt (Nat.cast_nonneg n)]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      field_simp [ne_of_gt hn_pos]
    simp only [f₃]; linarith only [hns, hns2]
  rw [h1s, hexp_eq, Real.exp_add]
  have hexp_f3 : Real.exp (f₃ s) ≤ 1 := Real.exp_le_one_iff.mpr hf₃_s
  calc cNorm n * (Real.exp (-t ^ 2 / 2) * Real.exp (f₃ s))
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-t ^ 2 / 2) * 1) :=
        mul_le_mul (cNorm_le n (by omega)) (mul_le_mul_of_nonneg_left hexp_f3 (Real.exp_pos _).le)
          (by positivity) (by positivity)
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by ring

lemma Tn_left_lower (n : ℕ) (hn : 100 ≤ n) {z : ℝ} (hz : z ≤ -2) : z ≤ Tn n z := by
  rw [le_Tn_iff n (by omega) z z, Fn, Φ]
  exact setIntegral_mono_on (integrable_gDens n (by omega)).integrableOn integrable_φ.integrableOn
    measurableSet_Iic fun t ht => gDens_le_φ_left n hn (le_trans (Set.mem_Iic.mp ht) hz)

/-- Case 4a (left-tail upper density comparison on `[-√n/8, -2]` for `n ≥ 1000000`). -/
lemma φ_le_gDens_comp_h4 (n : ℕ) (hn : 1000000 ≤ n) {t : ℝ}
    (ht1 : -Real.sqrt (n : ℝ) / 8 ≤ t) (ht2 : t ≤ -2) :
    φ t ≤ gDens n (t + 2 * t ^ 2 / Real.sqrt (n : ℝ)) * (1 + 4 * t / Real.sqrt (n : ℝ)) := by
  have hsn : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hsn1000 : 1000 ≤ Real.sqrt (n : ℝ) := by
    rw [show (1000 : ℝ) = Real.sqrt 1000000 by
      rw [show (1000000 : ℝ) = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
  set s₀ := 2 / Real.sqrt (n : ℝ) with hs₀_def
  set s := -t / Real.sqrt (n : ℝ) with hs_def
  have hs₀_pos : 0 < s₀ := by rw [hs₀_def]; positivity
  have hs₀_le : s₀ ≤ 1 / 500 := by rw [hs₀_def, div_le_iff₀ hsn]; linarith only [hsn1000]
  have hs_ge : s₀ ≤ s := by rw [hs₀_def, hs_def]; exact div_le_div_of_nonneg_right (by linarith only [ht2]) hsn.le
  have hs_le : s ≤ 1 / 8 := by rw [hs_def, div_le_iff₀ hsn]; linarith only [ht1]
  have hns₀2 : (n : ℝ) * s₀ ^ 2 = 4 := by
    rw [hs₀_def, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    field_simp [ne_of_gt hn_pos]; norm_num
  let f₄ : ℝ → ℝ := fun x =>
    ((n : ℝ) - 1) * Real.log (1 - x + 2 * x ^ 2) + (n : ℝ) * x -
      (3 / 2 : ℝ) * (n : ℝ) * x ^ 2 + Real.log (1 - 4 * x)
  have hf₄_deriv : ∀ x : ℝ, s₀ ≤ x → x ≤ 1 / 8 →
      HasDerivAt f₄
        ((n : ℝ) * x ^ 2 * (5 - 6 * x) / (1 - x + 2 * x ^ 2) +
          (1 - 4 * x) / (1 - x + 2 * x ^ 2) - 4 / (1 - 4 * x)) x := by
    intro x hx1 hx2
    have hq_pos : 0 < 1 - x + 2 * x ^ 2 := by nlinarith only [hx2, sq_nonneg x]
    have hl_pos : 0 < 1 - 4 * x := by linarith only [hx2]
    have hq : HasDerivAt (fun u : ℝ => 1 - u + 2 * u ^ 2) (-1 + 4 * x) x :=
      (((hasDerivAt_id x).const_sub 1).add ((hasDerivAt_pow 2 x).const_mul 2)).congr_deriv (by ring)
    have hlog1 : HasDerivAt (fun u : ℝ => ((n : ℝ) - 1) * Real.log (1 - u + 2 * u ^ 2))
        (((n : ℝ) - 1) * ((-1 + 4 * x) / (1 - x + 2 * x ^ 2))) x :=
      (hq.log (ne_of_gt hq_pos)).const_mul _
    have hlin : HasDerivAt (fun u : ℝ => (n : ℝ) * u) (n : ℝ) x :=
      ((hasDerivAt_id x).const_mul _).congr_deriv (by ring)
    have hquad : HasDerivAt (fun u : ℝ => (3 / 2 : ℝ) * (n : ℝ) * u ^ 2) (3 * (n : ℝ) * x) x :=
      ((hasDerivAt_pow 2 x).const_mul _).congr_deriv (by ring)
    have hl : HasDerivAt (fun u : ℝ => 1 - 4 * u) (-4) x :=
      (((hasDerivAt_id x).const_mul 4).const_sub 1).congr_deriv (by ring)
    have hlog2 : HasDerivAt (fun u : ℝ => Real.log (1 - 4 * u)) (-4 / (1 - 4 * x)) x :=
      hl.log (ne_of_gt hl_pos)
    exact (((hlog1.add hlin).sub hquad).add hlog2).congr_deriv (by
      have hq_ne : 1 - x + 2 * x ^ 2 ≠ 0 := ne_of_gt hq_pos
      have hfirst : ((n : ℝ) - 1) * ((-1 + 4 * x) / (1 - x + 2 * x ^ 2)) + (n : ℝ) - 3 * (n : ℝ) * x =
          (n : ℝ) * x ^ 2 * (5 - 6 * x) / (1 - x + 2 * x ^ 2) + (1 - 4 * x) / (1 - x + 2 * x ^ 2) := by
        apply mul_right_cancel₀ hq_ne
        have h1 : ((n : ℝ) - 1) * ((-1 + 4 * x) / (1 - x + 2 * x ^ 2)) * (1 - x + 2 * x ^ 2) =
            ((n : ℝ) - 1) * (-1 + 4 * x) := by
          rw [mul_assoc, div_mul_cancel₀ _ hq_ne]
        have h2 : ((n : ℝ) * x ^ 2 * (5 - 6 * x) / (1 - x + 2 * x ^ 2) +
            (1 - 4 * x) / (1 - x + 2 * x ^ 2)) * (1 - x + 2 * x ^ 2) =
            (n : ℝ) * x ^ 2 * (5 - 6 * x) + (1 - 4 * x) := by
          rw [add_mul, div_mul_cancel₀ _ hq_ne, div_mul_cancel₀ _ hq_ne]
        calc (((n : ℝ) - 1) * ((-1 + 4 * x) / (1 - x + 2 * x ^ 2)) + (n : ℝ) - 3 * (n : ℝ) * x) *
              (1 - x + 2 * x ^ 2)
            = ((n : ℝ) - 1) * ((-1 + 4 * x) / (1 - x + 2 * x ^ 2)) * (1 - x + 2 * x ^ 2) +
              ((n : ℝ) - 3 * (n : ℝ) * x) * (1 - x + 2 * x ^ 2) := by ring
          _ = ((n : ℝ) - 1) * (-1 + 4 * x) + ((n : ℝ) - 3 * (n : ℝ) * x) * (1 - x + 2 * x ^ 2) := by rw [h1]
          _ = (n : ℝ) * x ^ 2 * (5 - 6 * x) + (1 - 4 * x) := by ring
          _ = ((n : ℝ) * x ^ 2 * (5 - 6 * x) / (1 - x + 2 * x ^ 2) +
                (1 - 4 * x) / (1 - x + 2 * x ^ 2)) * (1 - x + 2 * x ^ 2) := h2.symm
      rw [hfirst]; ring)
  have hf₄_mono : MonotoneOn f₄ (Set.Icc s₀ (1 / 8)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc s₀ (1 / 8))
      (fun x hx => (hf₄_deriv x (Set.mem_Icc.mp hx).1 (Set.mem_Icc.mp hx).2).continuousAt.continuousWithinAt)
      (fun x hx => (hf₄_deriv x (le_of_lt (Set.mem_Ioo.mp (interior_Icc.subset hx)).1)
        (le_of_lt (Set.mem_Ioo.mp (interior_Icc.subset hx)).2)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx1 : s₀ ≤ x := le_of_lt (Set.mem_Ioo.mp (interior_Icc.subset hx)).1
        have hx2 : x ≤ 1 / 8 := le_of_lt (Set.mem_Ioo.mp (interior_Icc.subset hx)).2
        have hxpos : 0 < x := lt_of_lt_of_le hs₀_pos hx1
        rw [(hf₄_deriv x hx1 hx2).deriv]
        have hq_pos : 0 < 1 - x + 2 * x ^ 2 := by nlinarith only [hx2, sq_nonneg x]
        have hq_le1 : 1 - x + 2 * x ^ 2 ≤ 1 := by nlinarith only [hxpos, hx2]
        have hnx2 : 4 ≤ (n : ℝ) * x ^ 2 := by
          calc (4 : ℝ) = (n : ℝ) * s₀ ^ 2 := hns₀2.symm
            _ ≤ (n : ℝ) * x ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₀_pos.le hx1 2) (Nat.cast_nonneg n)
        have hterm1 : 16 ≤ (n : ℝ) * x ^ 2 * (5 - 6 * x) / (1 - x + 2 * x ^ 2) := by
          rw [le_div_iff₀ hq_pos]
          have h1 : 16 * (1 - x + 2 * x ^ 2) ≤ 16 := by linarith only [hq_le1]
          have h2 : 16 ≤ (n : ℝ) * x ^ 2 * (5 - 6 * x) := by
            calc (16 : ℝ) = 4 * 4 := by norm_num
              _ ≤ (n : ℝ) * x ^ 2 * (5 - 6 * x) :=
                  mul_le_mul hnx2 (by linarith only [hx2]) (by norm_num) (by positivity)
          linarith only [h1, h2]
        have hterm2 : 0 ≤ (1 - 4 * x) / (1 - x + 2 * x ^ 2) :=
          div_nonneg (by linarith only [hx2]) hq_pos.le
        have hterm3 : 4 / (1 - 4 * x) ≤ 8 := by
          rw [div_le_iff₀ (by linarith only [hx2])]; linarith only [hx2]
        linarith only [hterm1, hterm2, hterm3])
  have hf₄_s₀ : 1 / (12 * (n : ℝ)) ≤ f₄ s₀ := by
    set r := s₀ - 2 * s₀ ^ 2 with hr_def
    have hr0 : 0 ≤ r := by rw [hr_def]; nlinarith only [hs₀_pos, hs₀_le]
    have hr_le : r ≤ s₀ := by rw [hr_def]; linarith only [sq_nonneg s₀]
    have hr_half : r ≤ 1 / 2 := by linarith only [hr_le, hs₀_le]
    have h1r : 1 - s₀ + 2 * s₀ ^ 2 = 1 - r := by rw [hr_def]; ring
    have hlog1 : -r - r ^ 2 / 2 - r ^ 3 / 3 - r ^ 4 / 2 ≤ Real.log (1 - r) :=
      log_one_sub_ge_quartic hr0 hr_half
    have hlog1_nonpos : Real.log (1 - r) ≤ 0 :=
      Real.log_nonpos (by linarith only [hr_half]) (by linarith only [hr0])
    have hlog2 : -4 * s₀ - (4 * s₀) ^ 2 ≤ Real.log (1 - 4 * s₀) := by
      have := log_one_sub_ge_sq (by positivity : 0 ≤ 4 * s₀) (by linarith only [hs₀_le])
      linarith only [this]
    have hr3 : r ^ 3 ≤ s₀ ^ 3 := pow_le_pow_left₀ hr0 hr_le 3
    have hr4 : r ^ 4 ≤ s₀ ^ 4 := pow_le_pow_left₀ hr0 hr_le 4
    have hlog1' : -r - r ^ 2 / 2 - s₀ ^ 3 / 3 - s₀ ^ 4 / 2 ≤ Real.log (1 - r) := by
      linarith only [hlog1, hr3, hr4]
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hmul := mul_le_mul_of_nonneg_left hlog1' hn_nn
    have hn_eq : (n : ℝ) = 4 / s₀ ^ 2 := by
      have : s₀ ^ 2 ≠ 0 := by positivity
      field_simp [this]; linarith only [hns₀2]
    have halg : (n : ℝ) * (-r - r ^ 2 / 2 - s₀ ^ 3 / 3 - s₀ ^ 4 / 2) + (n : ℝ) * s₀ -
        (3 / 2 : ℝ) * (n : ℝ) * s₀ ^ 2 + (-4 * s₀ - (4 * s₀) ^ 2) - 1 / (12 * (n : ℝ)) =
        (8 / 3 : ℝ) * s₀ - (26 + 1 / 48 : ℝ) * s₀ ^ 2 := by
      rw [hr_def, hn_eq]; field_simp [ne_of_gt hs₀_pos]; ring
    have hs2 : s₀ ^ 2 ≤ s₀ / 500 := by nlinarith only [hs₀_pos, hs₀_le]
    simp only [f₄]; rw [h1r]
    linarith only [hmul, hlog1_nonpos, hlog2, halg, hs2, hs₀_pos]
  have hf₄_s : 1 / (12 * (n : ℝ)) ≤ f₄ s :=
    le_trans hf₄_s₀ (hf₄_mono ⟨le_rfl, by linarith only [hs₀_le]⟩ ⟨hs_ge, hs_le⟩ hs_ge)
  have hy_gt : -Real.sqrt (n : ℝ) < t + 2 * t ^ 2 / Real.sqrt (n : ℝ) := by
    have : t + 2 * t ^ 2 / Real.sqrt (n : ℝ) ≥ -Real.sqrt (n : ℝ) / 8 := by
      have hnn : 0 ≤ 2 * t ^ 2 / Real.sqrt (n : ℝ) := by positivity
      linarith only [ht1, hnn]
    linarith only [this, hsn]
  rw [gDens_eq_cNorm_exp n (by omega) hy_gt, φ_eq]
  have h1s : 1 + (t + 2 * t ^ 2 / Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ) = 1 - s + 2 * s ^ 2 := by
    rw [hs_def]; field_simp [ne_of_gt hsn]; ring
  have h14s : 1 + 4 * t / Real.sqrt (n : ℝ) = Real.exp (Real.log (1 - 4 * s)) := by
    rw [Real.exp_log (by linarith only [hs_le]), hs_def]; ring
  have hexp_eq : ((n : ℝ) - 1) * Real.log (1 - s + 2 * s ^ 2) -
      Real.sqrt (n : ℝ) * (t + 2 * t ^ 2 / Real.sqrt (n : ℝ)) + Real.log (1 - 4 * s) =
      -t ^ 2 / 2 + f₄ s := by
    have hns : (n : ℝ) * s = -Real.sqrt (n : ℝ) * t := by
      calc (n : ℝ) * s = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (-t / Real.sqrt (n : ℝ)) := by
            rw [hsq, hs_def]
        _ = -Real.sqrt (n : ℝ) * t := by field_simp [ne_of_gt hsn]
    have hns2 : (n : ℝ) * s ^ 2 = t ^ 2 := by
      rw [hs_def, div_pow, neg_sq, Real.sq_sqrt (Nat.cast_nonneg n)]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      field_simp [ne_of_gt hn_pos]
    have hrt : Real.sqrt (n : ℝ) * (t + 2 * t ^ 2 / Real.sqrt (n : ℝ)) = Real.sqrt (n : ℝ) * t + 2 * t ^ 2 := by
      field_simp [ne_of_gt hsn]
    simp only [f₄]; linarith only [hns, hns2, hrt]
  rw [h1s, h14s, mul_assoc, ← Real.exp_add, hexp_eq, Real.exp_add]
  have hlogc := log_cNorm_mul_sqrt_two_pi_ge n (by omega)
  have hnd : -(1 : ℝ) / (12 * (n : ℝ)) = -(1 / (12 * (n : ℝ))) := neg_div _ _
  have htot : 0 ≤ Real.log (cNorm n * Real.sqrt (2 * Real.pi)) + f₄ s := by linarith only [hlogc, hnd, hf₄_s]
  have hexp_ge : 1 ≤ Real.exp (Real.log (cNorm n * Real.sqrt (2 * Real.pi)) + f₄ s) :=
    Real.one_le_exp htot
  rw [Real.exp_add, Real.exp_log (by have := cNorm_pos n (by omega); positivity)] at hexp_ge
  have hmul := mul_le_mul_of_nonneg_left hexp_ge (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2))
  have hcancel : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) *
      (cNorm n * Real.sqrt (2 * Real.pi) * Real.exp (f₄ s)) =
      cNorm n * (Real.exp (-t ^ 2 / 2) * Real.exp (f₄ s)) := by
    have h2pi : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    field_simp [h2pi]
  linarith only [hmul, hcancel]

/-- Gaussian left-tail upper bound `Φ (-a) ≤ exp (-a² / 2)` for `a ≥ 1`. -/
lemma Φ_neg_le_exp {a : ℝ} (ha : 1 ≤ a) : Φ (-a) ≤ Real.exp (-a ^ 2 / 2) := by
  have hint : Integrable (fun t : ℝ => -t * φ t) := by
    have hdom : ∀ t : ℝ, ‖-t * φ t‖ ≤ |t| * φ t := by
      intro t; rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg (φ_nonneg t)]
    exact (by simpa using integrable_abs_pow_mul_φ 1 : Integrable (fun t : ℝ => |t| * φ t)).mono'
      (continuous_neg.mul continuous_φ).aestronglyMeasurable (ae_of_all _ hdom)
  have hbot : Tendsto φ atBot (nhds 0) := by
    have hdom : ∀ t : ℝ, t ≤ -2 → ‖φ t‖ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(-t)) := by
      intro t ht
      rw [Real.norm_of_nonneg (φ_nonneg t), φ_eq]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [ht])) (by positivity)
    have hlim : Tendsto (fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(-t))) atBot (nhds 0) := by
      have := (tendsto_exp_neg_atTop_nhds_zero.comp tendsto_neg_atBot_atTop).const_mul (Real.sqrt (2 * Real.pi))⁻¹
      simpa using this
    exact squeeze_zero_norm' (by filter_upwards [eventually_le_atBot (-2 : ℝ)] with t ht; exact hdom t ht) hlim
  have hlim1 : Tendsto (fun b : ℝ => ∫ t in b..(-a), (-t * φ t)) atBot (nhds (φ (-a))) := by
    have hsub : Tendsto (fun b : ℝ => φ (-a) - φ b) atBot (nhds (φ (-a))) := by
      simpa using tendsto_const_nhds.sub hbot
    refine hsub.congr fun b => ?_
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_φ t)
      hint.intervalIntegrable).symm
  have hlim2 : Tendsto (fun b : ℝ => ∫ t in b..(-a), (-t * φ t))
      atBot (nhds (∫ t in Set.Iic (-a), (-t * φ t))) := by
    rw [← integral_indicator measurableSet_Iic]
    have hrew : ∀ᶠ b : ℝ in atBot,
        (∫ t in b..(-a), (-t * φ t)) =
          ∫ t, (Set.Ioc b (-a)).indicator (fun t => -t * φ t) t := by
      filter_upwards [eventually_le_atBot (-a)] with b hba
      rw [intervalIntegral.integral_of_le hba, integral_indicator measurableSet_Ioc]
    refine (tendsto_integral_filter_of_dominated_convergence (fun t => ‖-t * φ t‖)
      (Eventually.of_forall fun b => hint.aestronglyMeasurable.indicator measurableSet_Ioc)
      (Eventually.of_forall fun b => ae_of_all _ fun t => by
        by_cases ht : t ∈ Set.Ioc b (-a)
        · simp [Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem ht, norm_zero]; exact norm_nonneg _)
      hint.norm (ae_of_all _ fun t => ?_)).congr' (hrew.mono fun _ h => h.symm)
    by_cases hta : t ≤ -a
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hta)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_lt_atBot t] with b hbt
      exact (Set.indicator_of_mem (show t ∈ Set.Ioc b (-a) from ⟨hbt, hta⟩) (fun t => -t * φ t)).symm
    · rw [Set.indicator_of_notMem (show t ∉ Set.Iic (-a) from hta)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards with b
      exact (Set.indicator_of_notMem (fun h => hta h.2) (fun t => -t * φ t)).symm
  have hIic : ∫ t in Set.Iic (-a), (-t * φ t) = φ (-a) := tendsto_nhds_unique hlim2 hlim1
  have hle1 : Φ (-a) ≤ φ (-a) := by
    rw [Φ, ← hIic]
    refine setIntegral_mono_on integrable_φ.integrableOn hint.integrableOn measurableSet_Iic fun t ht => ?_
    have ht1 : 1 ≤ -t := by linarith only [Set.mem_Iic.mp ht, ha]
    nlinarith only [ht1, φ_nonneg t]
  have hc1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
    have : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
    simpa using inv_anti₀ (by norm_num) this
  calc Φ (-a) ≤ φ (-a) := hle1
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-a ^ 2 / 2) := by rw [φ_eq, neg_sq]
    _ ≤ 1 * Real.exp (-a ^ 2 / 2) := mul_le_mul_of_nonneg_right hc1 (Real.exp_pos _).le
    _ = Real.exp (-a ^ 2 / 2) := one_mul _

/-- Case 4b (left endpoint comparison): `Φ (-√n / 8) ≤ Fn n (-3 √n / 32)` for `n ≥ 1000000`. -/
lemma Φ_endpoint_le_Fn (n : ℕ) (hn : 1000000 ≤ n) :
    Φ (-Real.sqrt (n : ℝ) / 8) ≤ Fn n (-3 * Real.sqrt (n : ℝ) / 32) := by
  have hsn : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hsn1000 : 1000 ≤ Real.sqrt (n : ℝ) := by
    rw [show (1000 : ℝ) = Real.sqrt 1000000 by
      rw [show (1000000 : ℝ) = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1e6 : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  -- Upper bound `Φ (-√n / 8) ≤ exp (-n / 128)`.
  have hΦ_le : Φ (-Real.sqrt (n : ℝ) / 8) ≤ Real.exp (-(n : ℝ) / 128) := by
    have h1 : Φ (-(Real.sqrt (n : ℝ) / 8)) ≤ Real.exp (-(Real.sqrt (n : ℝ) / 8) ^ 2 / 2) :=
      Φ_neg_le_exp (by linarith only [hsn1000])
    have heq1 : -(Real.sqrt (n : ℝ) / 8) = -Real.sqrt (n : ℝ) / 8 := by ring
    have heq2 : -(Real.sqrt (n : ℝ) / 8) ^ 2 / 2 = -(n : ℝ) / 128 := by
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
    rwa [heq1, heq2] at h1
  -- `gDens n` is monotone increasing on `[tL, tR]` where `tR = -3√n/32`, `tL = tR - 1/√n`.
  set tR := -3 * Real.sqrt (n : ℝ) / 32 with htR_def
  set tL := tR - 1 / Real.sqrt (n : ℝ) with htL_def
  have htL_gt : -Real.sqrt (n : ℝ) < tL := by
    have hinv : 1 / Real.sqrt (n : ℝ) ≤ 1 := by rw [div_le_one hsn]; linarith only [hsn1000]
    linarith only [htL_def, htR_def, hinv, hsn1000]
  have hg_mono : ∀ t ∈ Set.Icc tL tR, gDens n tL ≤ gDens n t := by
    let ψ : ℝ → ℝ := fun y =>
      ((n : ℝ) - 1) * Real.log (1 + y / Real.sqrt (n : ℝ)) - Real.sqrt (n : ℝ) * y
    have hψ_deriv : ∀ y : ℝ, -Real.sqrt (n : ℝ) < y →
        HasDerivAt ψ (-(1 + Real.sqrt (n : ℝ) * y) / (Real.sqrt (n : ℝ) + y)) y := by
      intro y hy
      have h1y : 0 < 1 + y / Real.sqrt (n : ℝ) := by
        rw [← div_self (ne_of_gt hsn), ← add_div]
        exact div_pos (by linarith only [hy]) hsn
      have hsy_pos : 0 < Real.sqrt (n : ℝ) + y := by linarith only [hy]
      have h1 : HasDerivAt (fun u : ℝ => 1 + u / Real.sqrt (n : ℝ)) (1 / Real.sqrt (n : ℝ)) y :=
        (((hasDerivAt_id y).div_const _).const_add 1).congr_deriv (by ring)
      have hlog : HasDerivAt (fun u : ℝ => ((n : ℝ) - 1) * Real.log (1 + u / Real.sqrt (n : ℝ)))
          (((n : ℝ) - 1) * ((1 / Real.sqrt (n : ℝ)) / (1 + y / Real.sqrt (n : ℝ)))) y :=
        (h1.log (ne_of_gt h1y)).const_mul _
      have hlin : HasDerivAt (fun u : ℝ => Real.sqrt (n : ℝ) * u) (Real.sqrt (n : ℝ)) y :=
        ((hasDerivAt_id y).const_mul _).congr_deriv (by ring)
      exact (hlog.sub hlin).congr_deriv (by
        have hfrac : (1 / Real.sqrt (n : ℝ)) / (1 + y / Real.sqrt (n : ℝ)) = 1 / (Real.sqrt (n : ℝ) + y) := by
          field_simp [ne_of_gt hsn, ne_of_gt hsy_pos]
        rw [hfrac]
        field_simp [ne_of_gt hsy_pos]
        nlinarith only [hsq])
    have hψ_mono : MonotoneOn ψ (Set.Icc tL tR) :=
      monotoneOn_of_deriv_nonneg (convex_Icc tL tR)
        (fun y hy => (hψ_deriv y (lt_of_lt_of_le htL_gt (Set.mem_Icc.mp hy).1)).continuousAt.continuousWithinAt)
        (fun y hy => (hψ_deriv y (lt_of_lt_of_le htL_gt (le_of_lt (Set.mem_Ioo.mp (interior_Icc.subset hy)).1))).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          have hy1 : -Real.sqrt (n : ℝ) < y := lt_of_lt_of_le htL_gt (le_of_lt (Set.mem_Ioo.mp (interior_Icc.subset hy)).1)
          have hy2 : y ≤ tR := le_of_lt (Set.mem_Ioo.mp (interior_Icc.subset hy)).2
          rw [(hψ_deriv y hy1).deriv]
          have hnum : 0 ≤ -(1 + Real.sqrt (n : ℝ) * y) := by
            have hmy : Real.sqrt (n : ℝ) * y ≤ Real.sqrt (n : ℝ) * tR :=
              mul_le_mul_of_nonneg_left hy2 hsn.le
            have hmr : Real.sqrt (n : ℝ) * tR = -(3 / 32 : ℝ) * (n : ℝ) := by
              rw [htR_def]; nlinarith only [hsq]
            linarith only [hmy, hmr, hn1e6]
          exact div_nonneg hnum (by linarith only [hy1]))
    intro t ht
    rw [gDens_eq_cNorm_exp n (by omega) htL_gt,
      gDens_eq_cNorm_exp n (by omega) (lt_of_lt_of_le htL_gt ht.1)]
    have htL_le_tR : tL ≤ tR := by linarith only [htL_def, div_pos one_pos hsn]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hψ_mono ⟨le_rfl, htL_le_tR⟩ ht ht.1))
      (cNorm_pos n (by omega)).le
  -- Lower bound `Fn n tR ≥ (1 / √n) * gDens n tL`.
  have hFn_ge : (1 / Real.sqrt (n : ℝ)) * gDens n tL ≤ Fn n tR := by
    have hnn : 0 ≤ Fn n tL := setIntegral_nonneg measurableSet_Iic fun _ _ => gDens_nonneg n _
    have htL_le_tR : tL ≤ tR := by linarith only [htL_def, div_pos one_pos hsn]
    have hsub := Fn_sub_Fn n (by omega) htL_le_tR
    have hint_mono : ∫ _ in tL..tR, gDens n tL ≤ ∫ t in tL..tR, gDens n t :=
      intervalIntegral.integral_mono_on htL_le_tR (continuous_const.intervalIntegrable tL tR)
        ((integrable_gDens n (by omega)).intervalIntegrable) hg_mono
    rw [intervalIntegral.integral_const, smul_eq_mul, show tR - tL = 1 / Real.sqrt (n : ℝ) by linarith only [htL_def]] at hint_mono
    linarith only [hnn, hsub, hint_mono]
  -- Evaluate `(1 / √n) * gDens n tL ≥ exp (-n / 128)`.
  set sL := -tL / Real.sqrt (n : ℝ) with hsL_def
  have hsL_eq : sL = 3 / 32 + 1 / (n : ℝ) := by
    rw [hsL_def, htL_def, htR_def]
    calc -(-3 * Real.sqrt (n : ℝ) / 32 - 1 / Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ)
        = 3 / 32 + 1 / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by field_simp [ne_of_gt hsn]; ring
      _ = 3 / 32 + 1 / (n : ℝ) := by rw [hsq]
  have hsL_nn : 0 ≤ sL := by rw [hsL_eq]; positivity
  have hsL_le : sL ≤ 1 / 10 := by
    rw [hsL_eq]
    have hinv : 1 / (n : ℝ) ≤ 1 / 1000000 := one_div_le_one_div_of_le (by norm_num) hn1e6
    linarith only [hinv]
  have hlogL : -sL - sL ^ 2 / 2 - sL ^ 3 ≤ Real.log (1 - sL) := by
    have h := log_one_sub_ge_quartic hsL_nn (by linarith only [hsL_le])
    have h3 : 0 ≤ sL ^ 3 := pow_nonneg hsL_nn 3
    have h4 : sL ^ 4 ≤ sL ^ 3 / 2 := by
      calc sL ^ 4 = sL * sL ^ 3 := by ring
        _ ≤ (1 / 10) * sL ^ 3 := mul_le_mul_of_nonneg_right hsL_le h3
        _ ≤ sL ^ 3 / 2 := by linarith only [h3]
    linarith only [h, h4, h3]
  have hlogL_nonpos : Real.log (1 - sL) ≤ 0 :=
    Real.log_nonpos (by linarith only [hsL_le]) (by linarith only [hsL_nn])
  have hexp_ge : -(6 / 1000 : ℝ) * (n : ℝ) ≤
      ((n : ℝ) - 1) * Real.log (1 + tL / Real.sqrt (n : ℝ)) - Real.sqrt (n : ℝ) * tL := by
    have h1s : 1 + tL / Real.sqrt (n : ℝ) = 1 - sL := by rw [hsL_def]; ring
    have hns : (n : ℝ) * sL = -Real.sqrt (n : ℝ) * tL := by
      calc (n : ℝ) * sL = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (-tL / Real.sqrt (n : ℝ)) := by
            rw [hsq, hsL_def]
        _ = -Real.sqrt (n : ℝ) * tL := by field_simp [ne_of_gt hsn]
    rw [h1s]
    have hmul := mul_le_mul_of_nonneg_left hlogL hn_pos.le
    have hs2 : sL ^ 2 ≤ 1 / 100 := by nlinarith only [hsL_nn, hsL_le]
    have hs3 : sL ^ 3 ≤ 1 / 1000 := by nlinarith only [hsL_nn, hsL_le, hs2]
    have hcomb : -(6 / 1000 : ℝ) * (n : ℝ) ≤ (n : ℝ) * (-sL ^ 2 / 2 - sL ^ 3) := by
      have : -(6 / 1000 : ℝ) ≤ -sL ^ 2 / 2 - sL ^ 3 := by linarith only [hs2, hs3]
      nlinarith only [this, hn_pos]
    linarith only [hmul, hlogL_nonpos, hns, hcomb]
  have hinv_ge : Real.exp (-Real.sqrt (n : ℝ)) ≤ 1 / Real.sqrt (n : ℝ) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hsn (by linarith only [Real.add_one_le_exp (Real.sqrt (n : ℝ))])
  have hc_ge := cNorm_ge_exp_neg_one n (by omega)
  have hprod_ge : Real.exp (-Real.sqrt (n : ℝ) - 1 - (6 / 1000 : ℝ) * (n : ℝ)) ≤
      (1 / Real.sqrt (n : ℝ)) * gDens n tL := by
    rw [gDens_eq_cNorm_exp n (by omega) htL_gt]
    calc Real.exp (-Real.sqrt (n : ℝ) - 1 - (6 / 1000 : ℝ) * (n : ℝ))
        = Real.exp (-Real.sqrt (n : ℝ)) * (Real.exp (-1) * Real.exp (-(6 / 1000 : ℝ) * (n : ℝ))) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ (1 / Real.sqrt (n : ℝ)) * (cNorm n *
            Real.exp (((n : ℝ) - 1) * Real.log (1 + tL / Real.sqrt (n : ℝ)) - Real.sqrt (n : ℝ) * tL)) :=
          mul_le_mul hinv_ge (mul_le_mul hc_ge (Real.exp_le_exp.mpr hexp_ge) (Real.exp_pos _).le (cNorm_pos n (by omega)).le)
            (by positivity) (by positivity)
  have hcomp_exp : -(n : ℝ) / 128 ≤ -Real.sqrt (n : ℝ) - 1 - (6 / 1000 : ℝ) * (n : ℝ) := by
    have hsn_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 1000 := by
      have : 1000 * Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_right hsn1000 hsn.le
      linarith only [this, hsq]
    linarith only [hsn_le, hn1e6]
  have hchain : Real.exp (-(n : ℝ) / 128) ≤ (1 / Real.sqrt (n : ℝ)) * gDens n tL :=
    le_trans (Real.exp_le_exp.mpr hcomp_exp) hprod_ge
  linarith only [hΦ_le, hchain, hFn_ge]

lemma Tn_left_upper (n : ℕ) (hn : 1000000 ≤ n) (hFn0 : Φ (-2) ≤ Fn n 0)
    {z : ℝ} (hz : z ≤ -2) : Tn n z ≤ z + 8 * z ^ 2 / Real.sqrt (n : ℝ) := by
  have hsn : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  by_cases hfar : z ≤ -Real.sqrt (n : ℝ) / 8
  · have hΦz : Φ z ≤ Fn n 0 := le_trans (strictMono_Φ.monotone hz) hFn0
    have hTn0 : Tn n z ≤ 0 := (Tn_le_iff n (by omega) z 0).mpr hΦz
    have hge0 : 0 ≤ z + 8 * z ^ 2 / Real.sqrt (n : ℝ) := by
      have : 8 * z ^ 2 ≥ -z * Real.sqrt (n : ℝ) := by nlinarith only [hfar, hz]
      have hdiv : -z ≤ 8 * z ^ 2 / Real.sqrt (n : ℝ) := (le_div_iff₀ hsn).mpr (by linarith only [this])
      linarith only [hdiv]
    linarith only [hTn0, hge0]
  push Not at hfar
  let h₄ : ℝ → ℝ := fun t => t + 2 * t ^ 2 / Real.sqrt (n : ℝ)
  set t₀ := -Real.sqrt (n : ℝ) / 8 with ht₀_def
  have ht₀_le : t₀ ≤ z := hfar.le
  have hh4_t₀ : h₄ t₀ = -3 * Real.sqrt (n : ℝ) / 32 := by
    simp only [h₄, ht₀_def]
    calc -Real.sqrt (n : ℝ) / 8 + 2 * (-Real.sqrt (n : ℝ) / 8) ^ 2 / Real.sqrt (n : ℝ)
        = -Real.sqrt (n : ℝ) / 8 + 2 * ((Real.sqrt (n : ℝ)) ^ 2 / 64) / Real.sqrt (n : ℝ) := by ring
      _ = -3 * Real.sqrt (n : ℝ) / 32 := by field_simp [ne_of_gt hsn]; ring
  have hle_h4 : h₄ t₀ ≤ h₄ z := by
    have hderiv : ∀ t ∈ Set.Icc t₀ z, HasDerivAt h₄ (1 + 4 * t / Real.sqrt (n : ℝ)) t := by
      intro t _
      exact ((hasDerivAt_id t).add (((hasDerivAt_pow 2 t).const_mul 2).div_const (Real.sqrt (n : ℝ)))).congr_deriv (by ring)
    have hmono : MonotoneOn h₄ (Set.Icc t₀ z) :=
      monotoneOn_of_deriv_nonneg (convex_Icc t₀ z)
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht1 : t₀ ≤ t := (interior_subset ht).1
          rw [(hderiv t (interior_subset ht)).deriv]
          have h1 : -(4 * t / Real.sqrt (n : ℝ)) ≤ 1 / 2 := by
            rw [← neg_div, div_le_iff₀ hsn]; linarith only [ht1, ht₀_def]
          linarith only [h1])
    exact hmono ⟨le_rfl, ht₀_le⟩ ⟨ht₀_le, le_rfl⟩ ht₀_le
  have hint_comp : Φ z - Φ t₀ ≤ Fn n (h₄ z) - Fn n (h₄ t₀) := by
    rw [Φ_sub_Φ ht₀_le, Fn_sub_Fn n (by omega) hle_h4]
    have hderiv : ∀ t ∈ Set.uIcc t₀ z, HasDerivAt h₄ (1 + 4 * t / Real.sqrt (n : ℝ)) t := by
      intro t _
      exact ((hasDerivAt_id t).add (((hasDerivAt_pow 2 t).const_mul 2).div_const (Real.sqrt (n : ℝ)))).congr_deriv (by ring)
    have hcont_g : ContinuousOn (gDens n) (h₄ '' Set.uIcc t₀ z) := by
      refine (continuousOn_gDens n (by omega)).mono ?_
      rintro _ ⟨t, ht, rfl⟩
      rw [Set.uIcc_of_le ht₀_le] at ht
      have hnn : 0 ≤ 2 * t ^ 2 / Real.sqrt (n : ℝ) := by positivity
      exact Set.mem_Ioi.mpr (by simp only [h₄]; linarith only [ht.1, ht₀_def, hnn, hsn])
    have hcomp := intervalIntegral.integral_comp_mul_deriv' hderiv
      (by fun_prop : Continuous (fun t : ℝ => 1 + 4 * t / Real.sqrt (n : ℝ))).continuousOn hcont_g
    rw [← hcomp]
    refine intervalIntegral.integral_mono_on ht₀_le (continuous_φ.intervalIntegrable t₀ z) ?_ ?_
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le ht₀_le]
      have hg_c : ContinuousOn (fun t => gDens n (h₄ t)) (Set.Icc t₀ z) :=
        (continuousOn_gDens n (by omega)).comp (by fun_prop : Continuous h₄).continuousOn
          fun t ht => Set.mem_Ioi.mpr (by
            have hnn : 0 ≤ 2 * t ^ 2 / Real.sqrt (n : ℝ) := by positivity
            simp only [h₄]; linarith only [ht.1, ht₀_def, hnn, hsn])
      exact hg_c.mul (by fun_prop : Continuous (fun t : ℝ => 1 + 4 * t / Real.sqrt (n : ℝ))).continuousOn
    · intro t ht
      exact φ_le_gDens_comp_h4 n hn (by linarith only [ht.1, ht₀_def]) (le_trans ht.2 hz)
  have hend := Φ_endpoint_le_Fn n hn
  rw [← ht₀_def, ← hh4_t₀] at hend
  have hTn_le : Tn n z ≤ h₄ z := (Tn_le_iff n (by omega) z (h₄ z)).mpr (by linarith only [hint_comp, hend])
  have h28 : h₄ z ≤ z + 8 * z ^ 2 / Real.sqrt (n : ℝ) := by
    simp only [h₄, mul_div_assoc]
    have : 0 ≤ z ^ 2 / Real.sqrt (n : ℝ) := by positivity
    linarith only [this]
  linarith only [hTn_le, h28]

/-- Global polynomial tail bound: eventually `|√n (Tn n z - z)| ≤ 8 (1 + z²)` for ALL `z ∈ ℝ`. -/
lemma Tn_global_bound :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℝ, |Real.sqrt (n : ℝ) * (Tn n z - z)| ≤ 8 * (1 + z ^ 2) := by
  have hFn0_ev : ∀ᶠ n : ℕ in atTop, Φ (-2) ≤ Fn n 0 := by
    have hgap : 0 < Φ 0 - Φ (-2) := sub_pos.mpr (strictMono_Φ (by norm_num))
    filter_upwards [uniform_tendsto_Fn_sub_Φ 1 le_rfl 1 one_pos,
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
        ((1 + φ 0 / 3) / (Φ 0 - Φ (-2)) + 1),
      eventually_ge_atTop 1] with n hFn hsn_big hn
    simp only [Function.comp_apply] at hsn_big
    have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    have h0 := hFn 0 (by norm_num)
    simp only [zero_pow (by norm_num : 2 ≠ 0), sub_zero] at h0
    have h1 : Real.sqrt (n : ℝ) * (Fn n 0 - Φ 0) ≥ -1 - φ 0 / 3 := by
      have := (abs_le.mp h0).1
      linarith only [this, φ_nonneg 0]
    have h2 : (1 + φ 0 / 3) / Real.sqrt (n : ℝ) ≤ Φ 0 - Φ (-2) := by
      rw [div_le_iff₀ hsn]
      have : (1 + φ 0 / 3) / (Φ 0 - Φ (-2)) ≤ Real.sqrt (n : ℝ) := by linarith only [hsn_big]
      have := (div_le_iff₀ hgap).mp this
      linarith only [this]
    have h3 : Fn n 0 - Φ 0 ≥ -(1 + φ 0 / 3) / Real.sqrt (n : ℝ) := by
      rw [ge_iff_le, div_le_iff₀ hsn]
      linarith only [h1]
    have hnd : -(1 + φ 0 / 3) / Real.sqrt (n : ℝ) = -((1 + φ 0 / 3) / Real.sqrt (n : ℝ)) := neg_div _ _
    linarith only [h2, h3, hnd]
  filter_upwards [uniform_tendsto_Tn_sub_id 2 (by norm_num) 1 one_pos,
    hFn0_ev, eventually_ge_atTop 1000000] with n hmid hFn0 hn
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  intro z
  by_cases hz_hi : 2 ≤ z
  · have hlo := Tn_right_lower n (by omega) hz_hi
    have hhi := Tn_right_upper n (by omega) hz_hi
    rw [abs_of_nonneg (mul_nonneg hsn.le (by linarith only [hlo]))]
    have h1 := mul_le_mul_of_nonneg_left (show Tn n z - z ≤ z ^ 2 / Real.sqrt (n : ℝ) by linarith only [hhi]) hsn.le
    rw [mul_div_cancel₀ _ (ne_of_gt hsn)] at h1
    linarith only [h1, sq_nonneg z]
  · push Not at hz_hi
    by_cases hz_lo : z ≤ -2
    · have hlo := Tn_left_lower n (by omega) hz_lo
      have hhi := Tn_left_upper n hn hFn0 hz_lo
      rw [abs_of_nonneg (mul_nonneg hsn.le (by linarith only [hlo]))]
      have h1 := mul_le_mul_of_nonneg_left (show Tn n z - z ≤ 8 * z ^ 2 / Real.sqrt (n : ℝ) by linarith only [hhi]) hsn.le
      rw [mul_div_cancel₀ _ (ne_of_gt hsn)] at h1
      linarith only [h1, sq_nonneg z]
    · push Not at hz_lo
      have hm := hmid z ⟨hz_lo.le, hz_hi.le⟩
      rw [abs_le] at hm ⊢
      constructor <;> linarith only [hm.1, hm.2, sq_nonneg z]

/-- Polynomial moments of `gaussianReal 0 1` are integrable. -/
lemma integrable_gaussianReal_abs_pow (k : ℕ) :
    Integrable (fun z : ℝ => |z| ^ k) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  have heq : (fun z : ℝ => |z| ^ k * (gaussianPDF 0 1 z).toReal) = fun z => |z| ^ k * φ z := by
    ext z; simp [φ, toReal_gaussianPDF]
  rw [heq]
  exact integrable_abs_pow_mul_φ k

lemma integrable_gaussianReal_one_add_sq_pow (m : ℕ) :
    Integrable (fun z : ℝ => (8 * (1 + z ^ 2)) ^ m) (gaussianReal 0 1) := by
  have hdom : ∀ z : ℝ, ‖(8 * (1 + z ^ 2)) ^ m‖ ≤ (16 ^ m : ℝ) * (|z| ^ (2 * m) + 1) := by
    intro z
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : 1 + z ^ 2 ≤ 2 * max (z ^ 2) 1 := by
      linarith [le_max_left (z ^ 2) 1, le_max_right (z ^ 2) 1]
    have h2 : (max (z ^ 2) 1) ^ m ≤ |z| ^ (2 * m) + 1 := by
      rcases le_total (z ^ 2) 1 with h | h
      · rw [max_eq_right h, one_pow]; linarith [pow_nonneg (abs_nonneg z) (2 * m)]
      · rw [max_eq_left h, ← sq_abs z, ← pow_mul]; linarith
    calc (8 * (1 + z ^ 2)) ^ m ≤ (8 * (2 * max (z ^ 2) 1)) ^ m :=
          pow_le_pow_left₀ (by positivity) (by linarith) m
      _ = 16 ^ m * (max (z ^ 2) 1) ^ m := by rw [show (8 : ℝ) * (2 * max (z ^ 2) 1) = 16 * max (z ^ 2) 1 by ring, mul_pow]
      _ ≤ 16 ^ m * (|z| ^ (2 * m) + 1) := by gcongr
  exact (((integrable_gaussianReal_abs_pow (2 * m)).add (integrable_const 1)).const_mul (16 ^ m)).mono'
    (by fun_prop) (ae_of_all _ hdom)

/-- Moment convergence `∫ (√n (Tn n z - z))^m dγ₁ → ∫ ((z² - 1)/3)^m dγ₁` for any `m : ℕ`. -/
lemma tendsto_integral_Tn_sub_pow (m : ℕ) :
    Tendsto (fun n : ℕ => ∫ z : ℝ, (Real.sqrt (n : ℝ) * (Tn n z - z)) ^ m ∂(gaussianReal 0 1))
      atTop (nhds (∫ z : ℝ, ((z ^ 2 - 1) / 3) ^ m ∂(gaussianReal 0 1))) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun z : ℝ => (8 * (1 + z ^ 2)) ^ m)
    ?_ ?_ (integrable_gaussianReal_one_add_sq_pow m) ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (((measurable_Tn n hn).sub measurable_id).const_mul _ |>.pow_const m).aestronglyMeasurable
  · filter_upwards [Tn_global_bound] with n hbd
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbd z) m
  · refine ae_of_all _ fun z => ?_
    have hpt : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * (Tn n z - z))
        atTop (nhds ((z ^ 2 - 1) / 3)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      set M := max (|z|) 1 with hM_def
      have hM : 1 ≤ M := le_max_right _ _
      have hzM : z ∈ Set.Icc (-M) M := by
        have := le_max_left |z| 1
        rw [← hM_def] at this
        exact abs_le.mp this
      obtain ⟨N, hN⟩ := eventually_atTop.mp (uniform_tendsto_Tn_sub_id M hM (ε / 2) (by linarith))
      exact ⟨N, fun n hn => by
        rw [Real.dist_eq]
        exact lt_of_le_of_lt (hN n hn z hzM) (by linarith)⟩
    exact hpt.pow m

/-! ## Section 5: Gaussian-Preserving Disk Rotation & Symbolic Green's Theorem -/

/-- Pushforward of `(gaussianReal 0 1).prod (gaussianReal 0 1)` by `toVec2` is `stdGaussian (Vec 2)`. -/
lemma map_toVec2_gaussianReal_prod :
    Measure.map toVec2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) = stdGaussian (Vec 2) := by
  let γ₁ : Measure ℝ := gaussianReal 0 1
  have hmp_fin2 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ))
      (Measure.pi fun _ : Fin 2 => γ₁) (γ₁.prod γ₁) := by
    have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin 2 => γ₁) (0 : Fin 2)
    have h2 := (MeasurePreserving.id γ₁).prod (measurePreserving_eval (fun _ : Fin 1 => γ₁) (0 : Fin 1))
    have hcomp := h2.comp h1
    have hfun : ((Prod.map id (fun f : Fin 1 → ℝ => f 0)) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0)) =
        MeasurableEquiv.finTwoArrow (α := ℝ) := by
      ext x
      · simp [MeasurableEquiv.piFinSuccAbove_apply, MeasurableEquiv.finTwoArrow]
      · simp [MeasurableEquiv.piFinSuccAbove_apply, MeasurableEquiv.finTwoArrow, Fin.tail]
    rwa [hfun] at hcomp
  have hsymm : Measure.map (MeasurableEquiv.finTwoArrow (α := ℝ)).symm (γ₁.prod γ₁) =
      Measure.pi fun _ : Fin 2 => γ₁ := hmp_fin2.symm.map_eq
  have hm_toLp : Measurable (WithLp.toLp 2 : (Fin 2 → ℝ) → Vec 2) :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable
  rw [show (toVec2 : ℝ × ℝ → Vec 2) = (WithLp.toLp 2 : (Fin 2 → ℝ) → Vec 2) ∘
        (MeasurableEquiv.finTwoArrow (α := ℝ)).symm from rfl,
    ← Measure.map_map hm_toLp (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurable,
    hsymm]
  exact ProbabilityTheory.map_pi_eq_stdGaussian

/-- Uniform probability measure on `(0, 1)`. -/
noncomputable def uMeas : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

instance isProbabilityMeasure_uMeas : IsProbabilityMeasure uMeas := by
  constructor
  rw [uMeas, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]
  norm_num

lemma map_Φ_gaussianReal : Measure.map Φ (gaussianReal 0 1) = uMeas := by
  have : IsProbabilityMeasure (Measure.map Φ (gaussianReal 0 1)) :=
    Measure.isProbabilityMeasure_map continuous_Φ.measurable.aemeasurable
  refine Measure.ext_of_Iic _ _ fun u => ?_
  rw [Measure.map_apply continuous_Φ.measurable measurableSet_Iic,
    uMeas, Measure.restrict_apply measurableSet_Iic]
  by_cases hu0 : u ≤ 0
  · have hemp1 : Φ ⁻¹' Set.Iic u = ∅ := by
      ext z; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
      linarith [Φ_pos z]
    have hemp2 : Set.Iic u ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, _⟩; linarith
    rw [hemp1, hemp2, measure_empty, measure_empty]
  · push Not at hu0
    by_cases hu1 : 1 ≤ u
    · have huniv : Φ ⁻¹' Set.Iic u = Set.univ := by
        ext z; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
        linarith [Φ_lt_one z]
      have hinter : Set.Iic u ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, and_iff_right_iff_imp]
        rintro ⟨_, h2⟩; linarith
      rw [huniv, hinter, measure_univ, Real.volume_Ioo]; norm_num
    · push Not at hu1
      have hmem : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu0, hu1⟩
      have hpre : Φ ⁻¹' Set.Iic u = Set.Iic (Φ_inv u) := by
        ext z; simp only [Set.mem_preimage, Set.mem_Iic]
        conv_lhs => rw [← Φ_Φ_inv hmem]
        exact strictMono_Φ.le_iff_le
      have hinter : Set.Iic u ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc (0 : ℝ) u := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
        constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, lt_of_le_of_lt h2 hu1⟩
      rw [hpre, hinter, gaussianReal_Iic_eq_ofReal_Φ, Φ_Φ_inv hmem, Real.volume_Ioc, sub_zero]

lemma map_Φ_inv_uMeas : Measure.map Φ_inv uMeas = gaussianReal 0 1 := by
  rw [← map_Φ_gaussianReal, Measure.map_map measurable_Φ_inv continuous_Φ.measurable]
  have hid : Φ_inv ∘ Φ = id := funext Φ_inv_Φ
  rw [hid, Measure.map_id]

/-- Closed disk `diskSet ⊂ (Φ 1, 1) × (Φ 0, Φ 1)` where `z₁ > 1, 0 < z₂ < 1`. -/
noncomputable def u₀ : ℝ := (Φ 1 + 1) / 2
noncomputable def v₀ : ℝ := (Φ 0 + Φ 1) / 2
noncomputable def rDisk : ℝ := min ((1 - Φ 1) / 4) ((Φ 1 - Φ 0) / 4)

lemma rDisk_pos : 0 < rDisk := by
  have h1 : Φ 1 < 1 := Φ_lt_one 1
  have h2 : Φ 0 < Φ 1 := strictMono_Φ (by norm_num)
  exact lt_min (by linarith) (by linarith)

def diskSet : Set (ℝ × ℝ) := {p : ℝ × ℝ | (p.1 - u₀) ^ 2 + (p.2 - v₀) ^ 2 ≤ rDisk ^ 2}

lemma isClosed_diskSet : IsClosed diskSet :=
  isClosed_le (by fun_prop) continuous_const

lemma measurableSet_diskSet : MeasurableSet diskSet := isClosed_diskSet.measurableSet

lemma diskSet_subset_Icc :
    diskSet ⊆ Set.Icc (u₀ - rDisk) (u₀ + rDisk) ×ˢ Set.Icc (v₀ - rDisk) (v₀ + rDisk) := by
  intro p hp
  have hp' : (p.1 - u₀) ^ 2 + (p.2 - v₀) ^ 2 ≤ rDisk ^ 2 := hp
  have h1 : (p.1 - u₀) ^ 2 ≤ rDisk ^ 2 := by linarith [sq_nonneg (p.2 - v₀)]
  have h2 : (p.2 - v₀) ^ 2 ≤ rDisk ^ 2 := by linarith [sq_nonneg (p.1 - u₀)]
  have hr := rDisk_pos.le
  have habs1 : |p.1 - u₀| ≤ rDisk := by
    have := sq_le_sq.mp h1; rwa [abs_of_nonneg hr] at this
  have habs2 : |p.2 - v₀| ≤ rDisk := by
    have := sq_le_sq.mp h2; rwa [abs_of_nonneg hr] at this
  exact ⟨⟨by linarith [(abs_le.mp habs1).1], by linarith [(abs_le.mp habs1).2]⟩,
    ⟨by linarith [(abs_le.mp habs2).1], by linarith [(abs_le.mp habs2).2]⟩⟩

lemma isCompact_diskSet : IsCompact diskSet :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_diskSet diskSet_subset_Icc

lemma Icc_u_subset_Ioo : Set.Icc (u₀ - rDisk) (u₀ + rDisk) ⊆ Set.Ioo (Φ 1) 1 := by
  intro u hu
  have hr1 : rDisk ≤ (1 - Φ 1) / 4 := min_le_left _ _
  have h1 : Φ 1 < 1 := Φ_lt_one 1
  simp only [Set.mem_Ioo, u₀] at hu ⊢
  constructor <;> linarith [hu.1, hu.2]

lemma Icc_v_subset_Ioo : Set.Icc (v₀ - rDisk) (v₀ + rDisk) ⊆ Set.Ioo (Φ 0) (Φ 1) := by
  intro v hv
  have hr2 : rDisk ≤ (Φ 1 - Φ 0) / 4 := min_le_right _ _
  have h2 : Φ 0 < Φ 1 := strictMono_Φ (by norm_num)
  simp only [Set.mem_Ioo, v₀] at hv ⊢
  constructor <;> linarith [hv.1, hv.2]

lemma diskSet_subset_box {p : ℝ × ℝ} (hp : p ∈ diskSet) :
    p.1 ∈ Set.Ioo (Φ 1) 1 ∧ p.2 ∈ Set.Ioo (Φ 0) (Φ 1) :=
  ⟨Icc_u_subset_Ioo (diskSet_subset_Icc hp).1, Icc_v_subset_Ioo (diskSet_subset_Icc hp).2⟩

lemma diskSet_subset_unitSquare : diskSet ⊆ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
  intro p hp
  have hb := diskSet_subset_box hp
  have h0 : 0 < Φ 0 := Φ_pos 0
  have h1 : Φ 0 < Φ 1 := strictMono_Φ (by norm_num)
  have h2 : Φ 1 < 1 := Φ_lt_one 1
  exact ⟨⟨by linarith [hb.1.1], hb.1.2⟩, ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩⟩

lemma Φ_inv_bounds_on_diskSet {p : ℝ × ℝ} (hp : p ∈ diskSet) :
    1 < Φ_inv p.1 ∧ 0 < Φ_inv p.2 ∧ Φ_inv p.2 < 1 := by
  have hb := diskSet_subset_box hp
  have hs := diskSet_subset_unitSquare hp
  refine ⟨?_, ?_, ?_⟩
  · have := strictMonoOn_Φ_inv (Φ_mem_Ioo 1) hs.1 hb.1.1
    rwa [Φ_inv_Φ 1] at this
  · have := strictMonoOn_Φ_inv (Φ_mem_Ioo 0) hs.2 hb.2.1
    rwa [Φ_inv_Φ 0] at this
  · have := strictMonoOn_Φ_inv hs.2 (Φ_mem_Ioo 1) hb.2.2
    rwa [Φ_inv_Φ 1] at this

/-- Affine rotation by `θ` around `(u₀, v₀)`. -/
noncomputable def rotAff (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (u₀ + Real.cos θ * (p.1 - u₀) - Real.sin θ * (p.2 - v₀),
   v₀ + Real.sin θ * (p.1 - u₀) + Real.cos θ * (p.2 - v₀))

lemma continuous_rotAff (θ : ℝ) : Continuous (rotAff θ) := by
  unfold rotAff; fun_prop

lemma rotAff_dist_sq (θ : ℝ) (p : ℝ × ℝ) :
    ((rotAff θ p).1 - u₀) ^ 2 + ((rotAff θ p).2 - v₀) ^ 2 =
      (p.1 - u₀) ^ 2 + (p.2 - v₀) ^ 2 := by
  simp only [rotAff]
  have hsc := Real.sin_sq_add_cos_sq θ
  calc (u₀ + Real.cos θ * (p.1 - u₀) - Real.sin θ * (p.2 - v₀) - u₀) ^ 2 +
        (v₀ + Real.sin θ * (p.1 - u₀) + Real.cos θ * (p.2 - v₀) - v₀) ^ 2
      = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * ((p.1 - u₀) ^ 2 + (p.2 - v₀) ^ 2) := by ring
    _ = (p.1 - u₀) ^ 2 + (p.2 - v₀) ^ 2 := by rw [hsc, one_mul]

lemma rotAff_mem_diskSet_iff (θ : ℝ) (p : ℝ × ℝ) : rotAff θ p ∈ diskSet ↔ p ∈ diskSet := by
  simp only [diskSet, Set.mem_ofPred_eq, rotAff_dist_sq]

lemma measurePreserving_rotAff (θ : ℝ) : MeasurePreserving (rotAff θ) volume volume := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]
  have hdet : LinearMap.det (Matrix.toLin' M) = 1 := by
    rw [LinearMap.det_toLin', Matrix.det_fin_two]
    simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [Real.sin_sq_add_cos_sq θ]
  have hmp_mat : MeasurePreserving (Matrix.toLin' M) volume volume := by
    refine ⟨(Matrix.toLin' M).continuous_of_finiteDimensional.measurable, ?_⟩
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (by rw [hdet]; norm_num),
      hdet, inv_one, abs_one, ENNReal.ofReal_one, one_smul]
  have hmp_e := volume_preserving_finTwoArrow ℝ
  have hmp_lin : MeasurePreserving
      (fun q : ℝ × ℝ => (Real.cos θ * q.1 - Real.sin θ * q.2, Real.sin θ * q.1 + Real.cos θ * q.2))
      volume volume := by
    have hcomp := hmp_e.comp (hmp_mat.comp hmp_e.symm)
    have hfun : ((MeasurableEquiv.finTwoArrow (α := ℝ)) ∘ (Matrix.toLin' M) ∘
        (MeasurableEquiv.finTwoArrow (α := ℝ)).symm) =
        fun q : ℝ × ℝ => (Real.cos θ * q.1 - Real.sin θ * q.2, Real.sin θ * q.1 + Real.cos θ * q.2) := by
      ext q
      · simp [M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          MeasurableEquiv.finTwoArrow, sub_eq_add_neg]
      · simp [M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          MeasurableEquiv.finTwoArrow]
    rwa [hfun] at hcomp
  have htr1 : MeasurePreserving (fun p : ℝ × ℝ => p + (-u₀, -v₀)) volume volume :=
    measurePreserving_add_right volume (-u₀, -v₀)
  have htr2 : MeasurePreserving (fun q : ℝ × ℝ => q + (u₀, v₀)) volume volume :=
    measurePreserving_add_right volume (u₀, v₀)
  have htot := htr2.comp (hmp_lin.comp htr1)
  have hfun2 : ((fun q : ℝ × ℝ => q + (u₀, v₀)) ∘
      (fun q : ℝ × ℝ => (Real.cos θ * q.1 - Real.sin θ * q.2, Real.sin θ * q.1 + Real.cos θ * q.2)) ∘
      (fun p : ℝ × ℝ => p + (-u₀, -v₀))) = rotAff θ := by
    ext p <;> simp [rotAff] <;> ring
  rwa [hfun2] at htot

open Classical in
/-- Piecewise disk rotation `rotD θ`: rotates inside `diskSet`, identity outside. -/
noncomputable def rotD (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if p ∈ diskSet then rotAff θ p else p

lemma measurable_rotD (θ : ℝ) : Measurable (rotD θ) := by
  classical
  have h : rotD θ = fun p => if p ∈ diskSet then rotAff θ p else id p := by
    funext p; by_cases hp : p ∈ diskSet <;> simp [rotD, hp]
  rw [h]
  exact (continuous_rotAff θ).measurable.ite measurableSet_diskSet measurable_id

lemma measurePreserving_rotD_volume (θ : ℝ) : MeasurePreserving (rotD θ) volume volume := by
  refine ⟨measurable_rotD θ, ?_⟩
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply (measurable_rotD θ) hA]
  have hpre : rotD θ ⁻¹' A = (rotAff θ ⁻¹' (diskSet ∩ A)) ∪ (diskSetᶜ ∩ A) := by
    ext p
    by_cases hp : p ∈ diskSet
    · simp [rotD, hp, rotAff_mem_diskSet_iff]
    · simp [rotD, hp, rotAff_mem_diskSet_iff]
  have hdisj : Disjoint (rotAff θ ⁻¹' (diskSet ∩ A)) (diskSetᶜ ∩ A) := by
    rw [Set.disjoint_left]
    intro p h1 h2
    exact h2.1 ((rotAff_mem_diskSet_iff θ p).mp h1.1)
  rw [hpre, measure_union hdisj (measurableSet_diskSet.compl.inter hA),
    (measurePreserving_rotAff θ).measure_preimage (measurableSet_diskSet.inter hA).nullMeasurableSet,
    ← measure_union (Set.disjoint_left.mpr fun p h1 h2 => h2.1 h1.1)
      (measurableSet_diskSet.compl.inter hA)]
  congr 1
  ext p; by_cases hp : p ∈ diskSet <;> simp [hp]

lemma measurePreserving_rotD_uMeas (θ : ℝ) :
    MeasurePreserving (rotD θ) (uMeas.prod uMeas) (uMeas.prod uMeas) := by
  have hu_eq : uMeas.prod uMeas = volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
    rw [uMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  rw [hu_eq]
  refine ⟨measurable_rotD θ, ?_⟩
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply (measurable_rotD θ) hA,
    Measure.restrict_apply (hA.preimage (measurable_rotD θ)),
    Measure.restrict_apply hA]
  have hpre_sq : rotD θ ⁻¹' A ∩ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) =
      rotD θ ⁻¹' (A ∩ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) := by
    ext p
    by_cases hp : p ∈ diskSet
    · have h1 := diskSet_subset_unitSquare hp
      have h2 := diskSet_subset_unitSquare ((rotAff_mem_diskSet_iff θ p).mpr hp)
      simp [rotD, hp, h1, h2]
    · simp [rotD, hp]
  rw [hpre_sq]
  exact (measurePreserving_rotD_volume θ).measure_preimage
    (hA.inter (measurableSet_Ioo.prod measurableSet_Ioo)).nullMeasurableSet

/-- Gaussian-to-uniform coordinate chart `Ψ`, its inverse `Ψ_inv`, and Gaussian-preserving `S θ`. -/
noncomputable def Ψ (z : Vec 2) : ℝ × ℝ := (Φ (z.ofLp 0), Φ (z.ofLp 1))
noncomputable def Ψ_inv (p : ℝ × ℝ) : Vec 2 := toVec2 (Φ_inv p.1, Φ_inv p.2)
noncomputable def S (θ : ℝ) (z : Vec 2) : Vec 2 := Ψ_inv (rotD θ (Ψ z))

lemma measurable_Ψ : Measurable Ψ := by
  unfold Ψ
  exact (continuous_Φ.measurable.comp ((EuclideanSpace.proj (0 : Fin 2)).continuous.measurable)).prodMk
    (continuous_Φ.measurable.comp ((EuclideanSpace.proj (1 : Fin 2)).continuous.measurable))

lemma measurable_Ψ_inv : Measurable Ψ_inv := by
  unfold Ψ_inv
  exact toVec2.measurable.comp ((measurable_Φ_inv.comp measurable_fst).prodMk
    (measurable_Φ_inv.comp measurable_snd))

lemma measurable_S (θ : ℝ) : Measurable (S θ) :=
  measurable_Ψ_inv.comp ((measurable_rotD θ).comp measurable_Ψ)

lemma Ψ_inv_Ψ (z : Vec 2) : Ψ_inv (Ψ z) = z := by
  ext i; fin_cases i
  · simp [Ψ, Ψ_inv, toVec2_apply_zero, Φ_inv_Φ]
  · simp [Ψ, Ψ_inv, toVec2_apply_one, Φ_inv_Φ]

lemma Ψ_Ψ_inv {p : ℝ × ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :
    Ψ (Ψ_inv p) = p := by
  ext
  · simp [Ψ, Ψ_inv, toVec2_apply_zero, Φ_Φ_inv hp.1]
  · simp [Ψ, Ψ_inv, toVec2_apply_one, Φ_Φ_inv hp.2]

lemma map_Ψ_stdGaussian : Measure.map Ψ (stdGaussian (Vec 2)) = uMeas.prod uMeas := by
  rw [← map_toVec2_gaussianReal_prod, Measure.map_map measurable_Ψ toVec2.measurable]
  have hcomp : Ψ ∘ toVec2 = Prod.map Φ Φ := by
    ext p <;> simp [Ψ, toVec2_apply_zero, toVec2_apply_one]
  rw [hcomp, ← Measure.map_prod_map _ _ continuous_Φ.measurable continuous_Φ.measurable,
    map_Φ_gaussianReal]

lemma map_Ψ_inv_uMeas : Measure.map Ψ_inv (uMeas.prod uMeas) = stdGaussian (Vec 2) := by
  rw [← map_toVec2_gaussianReal_prod, ← map_Φ_inv_uMeas,
    Measure.map_prod_map _ _ measurable_Φ_inv measurable_Φ_inv,
    Measure.map_map toVec2.measurable (measurable_Φ_inv.prodMap measurable_Φ_inv)]
  rfl

lemma map_S_stdGaussian (θ : ℝ) :
    Measure.map (S θ) (stdGaussian (Vec 2)) = stdGaussian (Vec 2) := by
  have hS : S θ = Ψ_inv ∘ rotD θ ∘ Ψ := rfl
  rw [hS, ← Measure.map_map measurable_Ψ_inv ((measurable_rotD θ).comp measurable_Ψ),
    ← Measure.map_map (measurable_rotD θ) measurable_Ψ,
    map_Ψ_stdGaussian, (measurePreserving_rotD_uMeas θ).map_eq, map_Ψ_inv_uMeas]

/-! ### Symbolic Green's Theorem on `diskSet` (`∃ θ₀ > 0, J θ₀ < J 0`) -/

noncomputable def v1D (u : ℝ) : ℝ := ((Φ_inv u) ^ 2 - 1) / 3
noncomputable def w1D_x (p : ℝ × ℝ) : ℝ := -(p.2 - v₀) / φ (Φ_inv p.1)
noncomputable def w1D_y (p : ℝ × ℝ) : ℝ := (p.1 - u₀) / φ (Φ_inv p.2)
noncomputable def ηDisk (p : ℝ × ℝ) : ℝ := (rDisk ^ 2 - (p.1 - u₀) ^ 2 - (p.2 - v₀) ^ 2) / 2

/-- Quartic transport-cost functional on `diskSet` along the rotation direction. -/
noncomputable def JDisk (θ : ℝ) : ℝ :=
  ∫ p in diskSet, ((v1D p.1 + θ * w1D_x p) ^ 2 + (v1D p.2 + θ * w1D_y p) ^ 2) ^ 2

lemma continuousOn_v1D_Icc_u : ContinuousOn v1D (Set.Icc (u₀ - rDisk) (u₀ + rDisk)) := by
  intro u hu
  have h1 := Icc_u_subset_Ioo hu
  have h01 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [Φ_pos 0, strictMono_Φ (by norm_num : (0 : ℝ) < 1), h1.1], h1.2⟩
  exact (((continuousAt_Φ_inv h01).pow 2).sub continuousAt_const).div_const 3 |>.continuousWithinAt

lemma continuousOn_v1D_Icc_v : ContinuousOn v1D (Set.Icc (v₀ - rDisk) (v₀ + rDisk)) := by
  intro v hv
  have h1 := Icc_v_subset_Ioo hv
  have h01 : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [Φ_pos 0, h1.1], by linarith [Φ_lt_one 1, h1.2]⟩
  exact (((continuousAt_Φ_inv h01).pow 2).sub continuousAt_const).div_const 3 |>.continuousWithinAt

lemma continuousOn_inv_φ_Φ_inv_Ioo :
    ContinuousOn (fun u : ℝ => (φ (Φ_inv u))⁻¹) (Set.Ioo (0 : ℝ) 1) := fun _ hu =>
  ((continuous_φ.continuousAt.comp (continuousAt_Φ_inv hu)).inv₀ (ne_of_gt (φ_pos _))).continuousWithinAt

lemma continuousOn_w1D_x : ContinuousOn w1D_x diskSet := by
  intro p hp
  have hs := diskSet_subset_unitSquare hp
  have hc1 : ContinuousAt (fun q : ℝ × ℝ => -(q.2 - v₀)) p := by fun_prop
  have hc2 : ContinuousAt (fun q : ℝ × ℝ => φ (Φ_inv q.1)) p :=
    (continuous_φ.continuousAt.comp (continuousAt_Φ_inv hs.1)).comp continuous_fst.continuousAt
  exact (hc1.div hc2 (ne_of_gt (φ_pos _))).continuousWithinAt

lemma continuousOn_w1D_y : ContinuousOn w1D_y diskSet := by
  intro p hp
  have hs := diskSet_subset_unitSquare hp
  have hc1 : ContinuousAt (fun q : ℝ × ℝ => q.1 - u₀) p := by fun_prop
  have hc2 : ContinuousAt (fun q : ℝ × ℝ => φ (Φ_inv q.2)) p :=
    (continuous_φ.continuousAt.comp (continuousAt_Φ_inv hs.2)).comp continuous_snd.continuousAt
  exact (hc1.div hc2 (ne_of_gt (φ_pos _))).continuousWithinAt

lemma continuousOn_v1D_fst : ContinuousOn (fun p : ℝ × ℝ => v1D p.1) diskSet :=
  continuousOn_v1D_Icc_u.comp continuous_fst.continuousOn fun _ hp => (diskSet_subset_Icc hp).1

lemma continuousOn_v1D_snd : ContinuousOn (fun p : ℝ × ℝ => v1D p.2) diskSet :=
  continuousOn_v1D_Icc_v.comp continuous_snd.continuousOn fun _ hp => (diskSet_subset_Icc hp).2

lemma hasDerivAt_v1D {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt v1D (2 * Φ_inv u / (3 * φ (Φ_inv u))) u := by
  have hd := hasDerivAt_Φ_inv hu
  have h1 : HasDerivAt (fun x : ℝ => ((Φ_inv x) ^ 2 - 1) / 3)
      ((2 * Φ_inv u * (φ (Φ_inv u))⁻¹) / 3) u := by
    have hp := (hd.pow 2).sub_const 1
    exact (hp.div_const 3).congr_deriv (by ring)
  exact h1.congr_deriv (by field_simp [ne_of_gt (φ_pos _)])

/-- First-order integration by parts along vertical slices of `diskSet`. -/
lemma integral_diskSet_IBP_v :
    ∫ p in diskSet, ((v1D p.1) ^ 2 + (v1D p.2) ^ 2) * v1D p.1 * w1D_x p =
      -(4 / 3 : ℝ) * ∫ p in diskSet, ηDisk p * (v1D p.1 * v1D p.2 * Φ_inv p.2 /
        (φ (Φ_inv p.1) * φ (Φ_inv p.2))) := by
  let F1 : ℝ × ℝ → ℝ := fun p => ((v1D p.1) ^ 2 + (v1D p.2) ^ 2) * v1D p.1 / φ (Φ_inv p.1)
  let G1 : ℝ × ℝ → ℝ := fun p =>
    ηDisk p * (4 / 3 * (v1D p.1 * v1D p.2 * Φ_inv p.2 / (φ (Φ_inv p.1) * φ (Φ_inv p.2))))
  have hcont_lhs : ContinuousOn (fun p : ℝ × ℝ => ((v1D p.1) ^ 2 + (v1D p.2) ^ 2) * v1D p.1 * w1D_x p) diskSet :=
    (((continuousOn_v1D_fst.pow 2).add (continuousOn_v1D_snd.pow 2)).mul continuousOn_v1D_fst).mul continuousOn_w1D_x
  have hcont_G1 : ContinuousOn G1 diskSet := by
    have hη : ContinuousOn ηDisk diskSet := (by unfold ηDisk; fun_prop : Continuous ηDisk).continuousOn
    have hφ1 : ContinuousOn (fun p : ℝ × ℝ => φ (Φ_inv p.1)) diskSet :=
      fun p hp => ((continuous_φ.continuousAt.comp (continuousAt_Φ_inv (diskSet_subset_unitSquare hp).1)).comp
        continuous_fst.continuousAt).continuousWithinAt
    have hφ2 : ContinuousOn (fun p : ℝ × ℝ => φ (Φ_inv p.2)) diskSet :=
      fun p hp => ((continuous_φ.continuousAt.comp (continuousAt_Φ_inv (diskSet_subset_unitSquare hp).2)).comp
        continuous_snd.continuousAt).continuousWithinAt
    have hΦ2 : ContinuousOn (fun p : ℝ × ℝ => Φ_inv p.2) diskSet :=
      fun p hp => ((continuousAt_Φ_inv (diskSet_subset_unitSquare hp).2).comp
        continuous_snd.continuousAt).continuousWithinAt
    exact hη.mul (continuousOn_const.mul
      (((continuousOn_v1D_fst.mul continuousOn_v1D_snd).mul hΦ2).div
        (hφ1.mul hφ2) fun p _ => mul_ne_zero (ne_of_gt (φ_pos _)) (ne_of_gt (φ_pos _))))
  have hint_lhs : Integrable (diskSet.indicator fun p : ℝ × ℝ => ((v1D p.1) ^ 2 + (v1D p.2) ^ 2) * v1D p.1 * w1D_x p) :=
    (integrable_indicator_iff measurableSet_diskSet).mpr (hcont_lhs.integrableOn_compact isCompact_diskSet)
  have hint_G1 : Integrable (diskSet.indicator G1) :=
    (integrable_indicator_iff measurableSet_diskSet).mpr (hcont_G1.integrableOn_compact isCompact_diskSet)
  rw [← integral_indicator measurableSet_diskSet, ← integral_const_mul,
    ← integral_indicator measurableSet_diskSet]
  have hG1_eq : (∫ p : ℝ × ℝ, diskSet.indicator (fun p => -(4 / 3 : ℝ) *
      (ηDisk p * (v1D p.1 * v1D p.2 * Φ_inv p.2 / (φ (Φ_inv p.1) * φ (Φ_inv p.2))))) p) =
      ∫ p : ℝ × ℝ, -(diskSet.indicator G1 p) := by
    congr 1; ext p; by_cases hp : p ∈ diskSet
    · simp [hp, G1]; ring
    · simp [hp, G1]
  rw [hG1_eq, integral_neg, Measure.volume_eq_prod, integral_prod _ hint_lhs, integral_prod _ hint_G1,
    ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  by_cases hu : u ∈ Set.Ioo (u₀ - rDisk) (u₀ + rDisk)
  · set h := Real.sqrt (rDisk ^ 2 - (u - u₀) ^ 2) with hh_def
    have hrad : 0 < rDisk ^ 2 - (u - u₀) ^ 2 := by
      have h1 : |u - u₀| < rDisk := abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hsq : (u - u₀) ^ 2 < rDisk ^ 2 := by
        rw [← sq_abs (u - u₀), ← sq_abs rDisk, abs_of_pos rDisk_pos]
        exact sq_lt_sq' (by linarith [abs_nonneg (u - u₀)]) h1
      linarith
    have hh_pos : 0 < h := Real.sqrt_pos.mpr hrad
    have hh_sq : h ^ 2 = rDisk ^ 2 - (u - u₀) ^ 2 := Real.sq_sqrt hrad.le
    set a := v₀ - h with ha_def
    set b := v₀ + h with hb_def
    have hab : a ≤ b := by linarith [ha_def, hb_def, hh_pos]
    have hmem_iff : ∀ v : ℝ, (u, v) ∈ diskSet ↔ v ∈ Set.Icc a b := by
      intro v
      simp only [diskSet, Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · intro hp
        have hsq : (v - v₀) ^ 2 ≤ h ^ 2 := by linarith [hp, hh_sq]
        have habs : |v - v₀| ≤ h := by
          have := sq_le_sq.mp hsq; rwa [abs_of_nonneg hh_pos.le] at this
        exact ⟨by linarith [(abs_le.mp habs).1, ha_def], by linarith [(abs_le.mp habs).2, hb_def]⟩
      · rintro ⟨h1, h2⟩
        have hsq : (v - v₀) ^ 2 ≤ h ^ 2 := by
          have : |v - v₀| ≤ h := abs_le.mpr ⟨by linarith [h1, ha_def], by linarith [h2, hb_def]⟩
          rw [← sq_abs (v - v₀)]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
        linarith [hsq, hh_sq]
    have hslice_lhs : (∫ v : ℝ, diskSet.indicator
        (fun p : ℝ × ℝ => ((v1D p.1) ^ 2 + (v1D p.2) ^ 2) * v1D p.1 * w1D_x p) (u, v)) =
        ∫ v in a..b, F1 (u, v) * (-(v - v₀)) := by
      have heq : (fun v : ℝ => diskSet.indicator
          (fun p : ℝ × ℝ => ((v1D p.1) ^ 2 + (v1D p.2) ^ 2) * v1D p.1 * w1D_x p) (u, v)) =
          Set.indicator (Set.Icc a b) (fun v => F1 (u, v) * (-(v - v₀))) := by
        ext v
        by_cases hv : v ∈ Set.Icc a b
        · have hp : (u, v) ∈ diskSet := (hmem_iff v).mpr hv
          simp only [Set.indicator_of_mem hp, Set.indicator_of_mem hv, F1, w1D_x]; ring
        · have hp : (u, v) ∉ diskSet := fun h => hv ((hmem_iff v).mp h)
          simp only [Set.indicator_of_notMem hp, Set.indicator_of_notMem hv]
      rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hab]
    have hslice_rhs : (∫ v : ℝ, diskSet.indicator G1 (u, v)) =
        ∫ v in a..b, (4 / 3 * (v1D u * v1D v * Φ_inv v / (φ (Φ_inv u) * φ (Φ_inv v)))) * ηDisk (u, v) := by
      have heq : (fun v : ℝ => diskSet.indicator G1 (u, v)) =
          Set.indicator (Set.Icc a b) (fun v =>
            (4 / 3 * (v1D u * v1D v * Φ_inv v / (φ (Φ_inv u) * φ (Φ_inv v)))) * ηDisk (u, v)) := by
        ext v
        by_cases hv : v ∈ Set.Icc a b
        · have hp : (u, v) ∈ diskSet := (hmem_iff v).mpr hv
          simp only [Set.indicator_of_mem hp, Set.indicator_of_mem hv, G1]; ring
        · have hp : (u, v) ∉ diskSet := fun h => hv ((hmem_iff v).mp h)
          simp only [Set.indicator_of_notMem hp, Set.indicator_of_notMem hv]
      rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hab]
    rw [hslice_lhs, hslice_rhs]
    have hsub_Ioo : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 1 := fun v hv =>
      (diskSet_subset_unitSquare ((hmem_iff v).mpr hv)).2
    have hF1_deriv : ∀ v ∈ Set.Icc a b,
        HasDerivAt (fun t : ℝ => F1 (u, t))
          (4 / 3 * (v1D u * v1D v * Φ_inv v / (φ (Φ_inv u) * φ (Φ_inv v)))) v := by
      intro v hv
      have hd := hasDerivAt_v1D (hsub_Ioo hv)
      have h1 : HasDerivAt (fun t : ℝ => (((v1D u) ^ 2 + (v1D t) ^ 2) * v1D u) / φ (Φ_inv u))
          ((((2 * v1D v * (2 * Φ_inv v / (3 * φ (Φ_inv v)))) * v1D u) / φ (Φ_inv u))) v := by
        have hp := ((hd.pow 2).const_add ((v1D u) ^ 2)).mul_const (v1D u) |>.div_const (φ (Φ_inv u))
        exact hp.congr_deriv (by ring)
      exact h1.congr_deriv (by field_simp [ne_of_gt (φ_pos _)]; ring)
    have hη_deriv : ∀ v : ℝ, HasDerivAt (fun t : ℝ => ηDisk (u, t)) (-(v - v₀)) v := by
      intro v
      have h1 := ((hasDerivAt_id v).sub_const v₀).pow 2
      have h2 := (h1.const_sub (rDisk ^ 2 - (u - u₀) ^ 2)).div_const 2
      exact h2.congr_deriv (by simp; ring)
    have hη_a : ηDisk (u, a) = 0 := by
      simp only [ηDisk, ha_def]; linarith [hh_sq, show (v₀ - h - v₀) ^ 2 = h ^ 2 by ring]
    have hη_b : ηDisk (u, b) = 0 := by
      simp only [ηDisk, hb_def]; linarith [hh_sq, show (v₀ + h - v₀) ^ 2 = h ^ 2 by ring]
    have hcont_F1' : ContinuousOn
        (fun v : ℝ => 4 / 3 * (v1D u * v1D v * Φ_inv v / (φ (Φ_inv u) * φ (Φ_inv v)))) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      intro v hv
      have hv01 := hsub_Ioo hv
      have hc_v : ContinuousAt v1D v :=
        (((continuousAt_Φ_inv hv01).pow 2).sub continuousAt_const).div_const 3
      have hc_φ : ContinuousAt (fun t => φ (Φ_inv t)) v :=
        continuous_φ.continuousAt.comp (continuousAt_Φ_inv hv01)
      exact (continuousAt_const.mul
        (((continuousAt_const.mul hc_v).mul (continuousAt_Φ_inv hv01)).div
          (continuousAt_const.mul hc_φ) (mul_ne_zero (ne_of_gt (φ_pos _)) (ne_of_gt (φ_pos _))))).continuousWithinAt
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := fun t => F1 (u, t))
      (u' := fun v => 4 / 3 * (v1D u * v1D v * Φ_inv v / (φ (Φ_inv u) * φ (Φ_inv v))))
      (v := fun t => ηDisk (u, t))
      (v' := fun v => -(v - v₀))
      (by rw [Set.uIcc_of_le hab]; exact fun v hv => (hF1_deriv v hv).continuousAt.continuousWithinAt)
      (by unfold ηDisk; fun_prop : Continuous (fun t => ηDisk (u, t))).continuousOn
      (fun v hv => hF1_deriv v (by
        rw [min_eq_left hab, max_eq_right hab] at hv; exact ⟨hv.1.le, hv.2.le⟩))
      (fun v _ => hη_deriv v)
      hcont_F1'.intervalIntegrable
      ((by fun_prop : Continuous (fun v : ℝ => -(v - v₀))).intervalIntegrable a b)
    rw [hibp, hη_a, hη_b, mul_zero, mul_zero, sub_self, zero_sub]
  · have hae : ∀ᵐ v : ℝ, (u, v) ∉ diskSet := by
      have hsub : {v : ℝ | (u, v) ∈ diskSet} ⊆ {v₀} := by
        intro v hv
        simp only [Set.mem_ofPred_eq, diskSet] at hv
        have hge : rDisk ^ 2 ≤ (u - u₀) ^ 2 := by
          have : rDisk ≤ |u - u₀| := by
            by_contra hlt; push Not at hlt
            exact hu ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
          rw [← sq_abs (u - u₀)]
          exact pow_le_pow_left₀ rDisk_pos.le this 2
        have h0 : (v - v₀) ^ 2 = 0 := by nlinarith [sq_nonneg (v - v₀)]
        have : v - v₀ = 0 := sq_eq_zero_iff.mp h0
        exact Set.mem_singleton_iff.mpr (by linarith)
      rw [ae_iff]
      have hmeas0 : volume {v : ℝ | (u, v) ∈ diskSet} = 0 :=
        measure_mono_null hsub (by simp)
      simpa using hmeas0
    have hl : (∫ v : ℝ, diskSet.indicator
        (fun p : ℝ × ℝ => ((v1D p.1) ^ 2 + (v1D p.2) ^ 2) * v1D p.1 * w1D_x p) (u, v)) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with v hv
      exact Set.indicator_of_notMem hv _
    have hr : (∫ v : ℝ, diskSet.indicator G1 (u, v)) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with v hv
      exact Set.indicator_of_notMem hv _
    rw [hl, hr, neg_zero]

/-- First-order integration by parts along horizontal slices of `diskSet`. -/
lemma integral_diskSet_IBP_u :
    ∫ p in diskSet, ((v1D p.1) ^ 2 + (v1D p.2) ^ 2) * v1D p.2 * w1D_y p =
      (4 / 3 : ℝ) * ∫ p in diskSet, ηDisk p * (v1D p.1 * v1D p.2 * Φ_inv p.1 /
        (φ (Φ_inv p.1) * φ (Φ_inv p.2))) := by
  let F2 : ℝ × ℝ → ℝ := fun p => ((v1D p.1) ^ 2 + (v1D p.2) ^ 2) * v1D p.2 / φ (Φ_inv p.2)
  let G2 : ℝ × ℝ → ℝ := fun p =>
    ηDisk p * (4 / 3 * (v1D p.1 * v1D p.2 * Φ_inv p.1 / (φ (Φ_inv p.1) * φ (Φ_inv p.2))))
  have hcont_lhs : ContinuousOn (fun p : ℝ × ℝ => ((v1D p.1) ^ 2 + (v1D p.2) ^ 2) * v1D p.2 * w1D_y p) diskSet :=
    (((continuousOn_v1D_fst.pow 2).add (continuousOn_v1D_snd.pow 2)).mul continuousOn_v1D_snd).mul continuousOn_w1D_y
  have hcont_G2 : ContinuousOn G2 diskSet := by
    have hη : ContinuousOn ηDisk diskSet := (by unfold ηDisk; fun_prop : Continuous ηDisk).continuousOn
    have hφ1 : ContinuousOn (fun p : ℝ × ℝ => φ (Φ_inv p.1)) diskSet :=
      fun p hp => ((continuous_φ.continuousAt.comp (continuousAt_Φ_inv (diskSet_subset_unitSquare hp).1)).comp
        continuous_fst.continuousAt).continuousWithinAt
    have hφ2 : ContinuousOn (fun p : ℝ × ℝ => φ (Φ_inv p.2)) diskSet :=
      fun p hp => ((continuous_φ.continuousAt.comp (continuousAt_Φ_inv (diskSet_subset_unitSquare hp).2)).comp
        continuous_snd.continuousAt).continuousWithinAt
    have hΦ1 : ContinuousOn (fun p : ℝ × ℝ => Φ_inv p.1) diskSet :=
      fun p hp => ((continuousAt_Φ_inv (diskSet_subset_unitSquare hp).1).comp
        continuous_fst.continuousAt).continuousWithinAt
    exact hη.mul (continuousOn_const.mul
      (((continuousOn_v1D_fst.mul continuousOn_v1D_snd).mul hΦ1).div
        (hφ1.mul hφ2) fun p _ => mul_ne_zero (ne_of_gt (φ_pos _)) (ne_of_gt (φ_pos _))))
  have hint_lhs : Integrable (diskSet.indicator fun p : ℝ × ℝ => ((v1D p.1) ^ 2 + (v1D p.2) ^ 2) * v1D p.2 * w1D_y p) :=
    (integrable_indicator_iff measurableSet_diskSet).mpr (hcont_lhs.integrableOn_compact isCompact_diskSet)
  have hint_G2 : Integrable (diskSet.indicator G2) :=
    (integrable_indicator_iff measurableSet_diskSet).mpr (hcont_G2.integrableOn_compact isCompact_diskSet)
  rw [← integral_indicator measurableSet_diskSet, ← integral_const_mul,
    ← integral_indicator measurableSet_diskSet]
  have hG2_eq : (∫ p : ℝ × ℝ, diskSet.indicator (fun p => (4 / 3 : ℝ) *
      (ηDisk p * (v1D p.1 * v1D p.2 * Φ_inv p.1 / (φ (Φ_inv p.1) * φ (Φ_inv p.2))))) p) =
      ∫ p : ℝ × ℝ, diskSet.indicator G2 p := by
    congr 1; ext p; by_cases hp : p ∈ diskSet
    · simp [hp, G2]; ring
    · simp [hp, G2]
  rw [hG2_eq, Measure.volume_eq_prod, integral_prod_symm _ hint_lhs, integral_prod_symm _ hint_G2]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  by_cases hv : v ∈ Set.Ioo (v₀ - rDisk) (v₀ + rDisk)
  · set h := Real.sqrt (rDisk ^ 2 - (v - v₀) ^ 2) with hh_def
    have hrad : 0 < rDisk ^ 2 - (v - v₀) ^ 2 := by
      have h1 : |v - v₀| < rDisk := abs_lt.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
      have hsq : (v - v₀) ^ 2 < rDisk ^ 2 := by
        rw [← sq_abs (v - v₀), ← sq_abs rDisk, abs_of_pos rDisk_pos]
        exact sq_lt_sq' (by linarith [abs_nonneg (v - v₀)]) h1
      linarith
    have hh_pos : 0 < h := Real.sqrt_pos.mpr hrad
    have hh_sq : h ^ 2 = rDisk ^ 2 - (v - v₀) ^ 2 := Real.sq_sqrt hrad.le
    set c := u₀ - h with hc_def
    set d := u₀ + h with hd_def
    have hcd : c ≤ d := by linarith [hc_def, hd_def, hh_pos]
    have hmem_iff : ∀ u : ℝ, (u, v) ∈ diskSet ↔ u ∈ Set.Icc c d := by
      intro u
      simp only [diskSet, Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · intro hp
        have hsq : (u - u₀) ^ 2 ≤ h ^ 2 := by linarith [hp, hh_sq]
        have habs : |u - u₀| ≤ h := by
          have := sq_le_sq.mp hsq; rwa [abs_of_nonneg hh_pos.le] at this
        exact ⟨by linarith [(abs_le.mp habs).1, hc_def], by linarith [(abs_le.mp habs).2, hd_def]⟩
      · rintro ⟨h1, h2⟩
        have hsq : (u - u₀) ^ 2 ≤ h ^ 2 := by
          have : |u - u₀| ≤ h := abs_le.mpr ⟨by linarith [h1, hc_def], by linarith [h2, hd_def]⟩
          rw [← sq_abs (u - u₀)]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
        linarith [hsq, hh_sq]
    have hslice_lhs : (∫ u : ℝ, diskSet.indicator
        (fun p : ℝ × ℝ => ((v1D p.1) ^ 2 + (v1D p.2) ^ 2) * v1D p.2 * w1D_y p) (u, v)) =
        ∫ u in c..d, F2 (u, v) * (u - u₀) := by
      have heq : (fun u : ℝ => diskSet.indicator
          (fun p : ℝ × ℝ => ((v1D p.1) ^ 2 + (v1D p.2) ^ 2) * v1D p.2 * w1D_y p) (u, v)) =
          Set.indicator (Set.Icc c d) (fun u => F2 (u, v) * (u - u₀)) := by
        ext u
        by_cases hu : u ∈ Set.Icc c d
        · have hp : (u, v) ∈ diskSet := (hmem_iff u).mpr hu
          simp only [Set.indicator_of_mem hp, Set.indicator_of_mem hu, F2, w1D_y]; ring
        · have hp : (u, v) ∉ diskSet := fun h => hu ((hmem_iff u).mp h)
          simp only [Set.indicator_of_notMem hp, Set.indicator_of_notMem hu]
      rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hcd]
    have hslice_rhs : (∫ u : ℝ, diskSet.indicator G2 (u, v)) =
        ∫ u in c..d, (4 / 3 * (v1D u * v1D v * Φ_inv u / (φ (Φ_inv u) * φ (Φ_inv v)))) * ηDisk (u, v) := by
      have heq : (fun u : ℝ => diskSet.indicator G2 (u, v)) =
          Set.indicator (Set.Icc c d) (fun u =>
            (4 / 3 * (v1D u * v1D v * Φ_inv u / (φ (Φ_inv u) * φ (Φ_inv v)))) * ηDisk (u, v)) := by
        ext u
        by_cases hu : u ∈ Set.Icc c d
        · have hp : (u, v) ∈ diskSet := (hmem_iff u).mpr hu
          simp only [Set.indicator_of_mem hp, Set.indicator_of_mem hu, G2]; ring
        · have hp : (u, v) ∉ diskSet := fun h => hu ((hmem_iff u).mp h)
          simp only [Set.indicator_of_notMem hp, Set.indicator_of_notMem hu]
      rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hcd]
    rw [hslice_lhs, hslice_rhs]
    have hsub_Ioo : Set.Icc c d ⊆ Set.Ioo (0 : ℝ) 1 := fun u hu =>
      (diskSet_subset_unitSquare ((hmem_iff u).mpr hu)).1
    have hF2_deriv : ∀ u ∈ Set.Icc c d,
        HasDerivAt (fun t : ℝ => F2 (t, v))
          (4 / 3 * (v1D u * v1D v * Φ_inv u / (φ (Φ_inv u) * φ (Φ_inv v)))) u := by
      intro u hu
      have hd := hasDerivAt_v1D (hsub_Ioo hu)
      have h1 : HasDerivAt (fun t : ℝ => (((v1D t) ^ 2 + (v1D v) ^ 2) * v1D v) / φ (Φ_inv v))
          ((((2 * v1D u * (2 * Φ_inv u / (3 * φ (Φ_inv u)))) * v1D v) / φ (Φ_inv v))) u := by
        have hp := ((hd.pow 2).add_const ((v1D v) ^ 2)).mul_const (v1D v) |>.div_const (φ (Φ_inv v))
        exact hp.congr_deriv (by ring)
      exact h1.congr_deriv (by field_simp [ne_of_gt (φ_pos _)]; ring)
    have hη_deriv : ∀ u : ℝ, HasDerivAt (fun t : ℝ => -ηDisk (t, v)) (u - u₀) u := by
      intro u
      have h1 := ((hasDerivAt_id u).sub_const u₀).pow 2
      have h2 := ((h1.const_sub (rDisk ^ 2)).sub_const ((v - v₀) ^ 2)).div_const 2 |>.neg
      exact h2.congr_deriv (by simp; ring)
    have hη_c : -ηDisk (c, v) = 0 := by
      simp only [ηDisk, hc_def]; linarith [hh_sq, show (u₀ - h - u₀) ^ 2 = h ^ 2 by ring]
    have hη_d : -ηDisk (d, v) = 0 := by
      simp only [ηDisk, hd_def]; linarith [hh_sq, show (u₀ + h - u₀) ^ 2 = h ^ 2 by ring]
    have hcont_F2' : ContinuousOn
        (fun u : ℝ => 4 / 3 * (v1D u * v1D v * Φ_inv u / (φ (Φ_inv u) * φ (Φ_inv v)))) (Set.uIcc c d) := by
      rw [Set.uIcc_of_le hcd]
      intro u hu
      have hu01 := hsub_Ioo hu
      have hc_u : ContinuousAt v1D u :=
        (((continuousAt_Φ_inv hu01).pow 2).sub continuousAt_const).div_const 3
      have hc_φ : ContinuousAt (fun t => φ (Φ_inv t)) u :=
        continuous_φ.continuousAt.comp (continuousAt_Φ_inv hu01)
      exact (continuousAt_const.mul
        (((hc_u.mul continuousAt_const).mul (continuousAt_Φ_inv hu01)).div
          (hc_φ.mul continuousAt_const) (mul_ne_zero (ne_of_gt (φ_pos _)) (ne_of_gt (φ_pos _))))).continuousWithinAt
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := fun t => F2 (t, v))
      (u' := fun u => 4 / 3 * (v1D u * v1D v * Φ_inv u / (φ (Φ_inv u) * φ (Φ_inv v))))
      (v := fun t => -ηDisk (t, v))
      (v' := fun u => u - u₀)
      (by rw [Set.uIcc_of_le hcd]; exact fun u hu => (hF2_deriv u hu).continuousAt.continuousWithinAt)
      (by unfold ηDisk; fun_prop : Continuous (fun t => -ηDisk (t, v))).continuousOn
      (fun u hu => hF2_deriv u (by
        rw [min_eq_left hcd, max_eq_right hcd] at hu; exact ⟨hu.1.le, hu.2.le⟩))
      (fun u _ => hη_deriv u)
      hcont_F2'.intervalIntegrable
      ((by fun_prop : Continuous (fun u : ℝ => u - u₀)).intervalIntegrable c d)
    rw [hibp, hη_c, hη_d, mul_zero, mul_zero, sub_self, zero_sub]
    simp_rw [mul_neg]
    rw [intervalIntegral.integral_neg, neg_neg]
  · have hae : ∀ᵐ u : ℝ, (u, v) ∉ diskSet := by
      have hsub : {u : ℝ | (u, v) ∈ diskSet} ⊆ {u₀} := by
        intro u hu
        simp only [Set.mem_ofPred_eq, diskSet] at hu
        have hge : rDisk ^ 2 ≤ (v - v₀) ^ 2 := by
          have : rDisk ≤ |v - v₀| := by
            by_contra hlt; push Not at hlt
            exact hv ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
          rw [← sq_abs (v - v₀)]
          exact pow_le_pow_left₀ rDisk_pos.le this 2
        have h0 : (u - u₀) ^ 2 = 0 := by nlinarith [sq_nonneg (u - u₀)]
        have : u - u₀ = 0 := sq_eq_zero_iff.mp h0
        exact Set.mem_singleton_iff.mpr (by linarith)
      rw [ae_iff]
      have hmeas0 : volume {u : ℝ | (u, v) ∈ diskSet} = 0 :=
        measure_mono_null hsub (by simp)
      simpa using hmeas0
    have hl : (∫ u : ℝ, diskSet.indicator
        (fun p : ℝ × ℝ => ((v1D p.1) ^ 2 + (v1D p.2) ^ 2) * v1D p.2 * w1D_y p) (u, v)) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with u hu
      exact Set.indicator_of_notMem hu _
    have hr : (∫ u : ℝ, diskSet.indicator G2 (u, v)) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with u hu
      exact Set.indicator_of_notMem hu _
    rw [hl, hr]

/-- Strict negativity of the first variation `a₁ < 0`, yielding `∃ θ₀ > 0, JDisk θ₀ < JDisk 0`. -/
lemma exists_theta_JDisk_lt : ∃ θ₀ : ℝ, 0 < θ₀ ∧ JDisk θ₀ < JDisk 0 := by
  let p0 : ℝ × ℝ → ℝ := fun p => ((v1D p.1) ^ 2 + (v1D p.2) ^ 2) ^ 2
  let p1 : ℝ × ℝ → ℝ := fun p =>
    4 * ((v1D p.1) ^ 2 + (v1D p.2) ^ 2) * (v1D p.1 * w1D_x p + v1D p.2 * w1D_y p)
  let p2 : ℝ × ℝ → ℝ := fun p =>
    2 * ((v1D p.1) ^ 2 + (v1D p.2) ^ 2) * ((w1D_x p) ^ 2 + (w1D_y p) ^ 2) +
      4 * (v1D p.1 * w1D_x p + v1D p.2 * w1D_y p) ^ 2
  let p3 : ℝ × ℝ → ℝ := fun p =>
    4 * ((w1D_x p) ^ 2 + (w1D_y p) ^ 2) * (v1D p.1 * w1D_x p + v1D p.2 * w1D_y p)
  let p4 : ℝ × ℝ → ℝ := fun p => ((w1D_x p) ^ 2 + (w1D_y p) ^ 2) ^ 2
  have hc0 : ContinuousOn p0 diskSet := ((continuousOn_v1D_fst.pow 2).add (continuousOn_v1D_snd.pow 2)).pow 2
  have hc1 : ContinuousOn p1 diskSet :=
    (continuousOn_const.mul ((continuousOn_v1D_fst.pow 2).add (continuousOn_v1D_snd.pow 2))).mul
      ((continuousOn_v1D_fst.mul continuousOn_w1D_x).add (continuousOn_v1D_snd.mul continuousOn_w1D_y))
  have hc2 : ContinuousOn p2 diskSet :=
    ((continuousOn_const.mul ((continuousOn_v1D_fst.pow 2).add (continuousOn_v1D_snd.pow 2))).mul
      ((continuousOn_w1D_x.pow 2).add (continuousOn_w1D_y.pow 2))).add
      (continuousOn_const.mul (((continuousOn_v1D_fst.mul continuousOn_w1D_x).add
        (continuousOn_v1D_snd.mul continuousOn_w1D_y)).pow 2))
  have hc3 : ContinuousOn p3 diskSet :=
    (continuousOn_const.mul ((continuousOn_w1D_x.pow 2).add (continuousOn_w1D_y.pow 2))).mul
      ((continuousOn_v1D_fst.mul continuousOn_w1D_x).add (continuousOn_v1D_snd.mul continuousOn_w1D_y))
  have hc4 : ContinuousOn p4 diskSet := ((continuousOn_w1D_x.pow 2).add (continuousOn_w1D_y.pow 2)).pow 2
  have hi0 : IntegrableOn p0 diskSet := hc0.integrableOn_compact isCompact_diskSet
  have hi1 : IntegrableOn p1 diskSet := hc1.integrableOn_compact isCompact_diskSet
  have hi2 : IntegrableOn p2 diskSet := hc2.integrableOn_compact isCompact_diskSet
  have hi3 : IntegrableOn p3 diskSet := hc3.integrableOn_compact isCompact_diskSet
  have hi4 : IntegrableOn p4 diskSet := hc4.integrableOn_compact isCompact_diskSet
  set a0 := ∫ p in diskSet, p0 p
  set a1 := ∫ p in diskSet, p1 p
  set a2 := ∫ p in diskSet, p2 p
  set a3 := ∫ p in diskSet, p3 p
  set a4 := ∫ p in diskSet, p4 p
  have hpoly : ∀ θ : ℝ, JDisk θ = a0 + θ * a1 + θ ^ 2 * a2 + θ ^ 3 * a3 + θ ^ 4 * a4 := by
    intro θ
    have hpt : (fun p : ℝ × ℝ => ((v1D p.1 + θ * w1D_x p) ^ 2 + (v1D p.2 + θ * w1D_y p) ^ 2) ^ 2) =
        fun p => (((p0 p + θ * p1 p) + θ ^ 2 * p2 p) + θ ^ 3 * p3 p) + θ ^ 4 * p4 p := by
      ext p; simp only [p0, p1, p2, p3, p4]; ring
    have h01 : IntegrableOn (fun p => p0 p + θ * p1 p) diskSet := hi0.add (hi1.const_mul θ)
    have h012 : IntegrableOn (fun p => (p0 p + θ * p1 p) + θ ^ 2 * p2 p) diskSet :=
      h01.add (hi2.const_mul (θ ^ 2))
    have h0123 : IntegrableOn (fun p => ((p0 p + θ * p1 p) + θ ^ 2 * p2 p) + θ ^ 3 * p3 p) diskSet :=
      h012.add (hi3.const_mul (θ ^ 3))
    rw [JDisk, hpt,
      integral_add h0123 (hi4.const_mul (θ ^ 4)),
      integral_add h012 (hi3.const_mul (θ ^ 3)),
      integral_add h01 (hi2.const_mul (θ ^ 2)),
      integral_add hi0 (hi1.const_mul θ),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  have hJ0 : JDisk 0 = a0 := by simpa using hpoly 0
  -- Prove `a1 < 0` using `integral_diskSet_IBP_v` and `integral_diskSet_IBP_u`.
  have ha1_neg : a1 < 0 := by
    let term_v : ℝ × ℝ → ℝ := fun p => ((v1D p.1) ^ 2 + (v1D p.2) ^ 2) * v1D p.1 * w1D_x p
    let term_u : ℝ × ℝ → ℝ := fun p => ((v1D p.1) ^ 2 + (v1D p.2) ^ 2) * v1D p.2 * w1D_y p
    have hiv : IntegrableOn term_v diskSet :=
      ((((continuousOn_v1D_fst.pow 2).add (continuousOn_v1D_snd.pow 2)).mul continuousOn_v1D_fst).mul
        continuousOn_w1D_x).integrableOn_compact isCompact_diskSet
    have hiu : IntegrableOn term_u diskSet :=
      ((((continuousOn_v1D_fst.pow 2).add (continuousOn_v1D_snd.pow 2)).mul continuousOn_v1D_snd).mul
        continuousOn_w1D_y).integrableOn_compact isCompact_diskSet
    have hp1_split : p1 = fun p => 4 * (term_v p + term_u p) := by
      ext p; simp only [p1, term_v, term_u]; ring
    have ha1_eq1 : a1 = 4 * ((∫ p in diskSet, term_v p) + (∫ p in diskSet, term_u p)) := by
      rw [show a1 = ∫ p in diskSet, p1 p from rfl, hp1_split, integral_const_mul,
        integral_add hiv hiu]
    let g_pos : ℝ × ℝ → ℝ := fun p =>
      ηDisk p * (v1D p.1 * (-v1D p.2) * (Φ_inv p.1 - Φ_inv p.2) / (φ (Φ_inv p.1) * φ (Φ_inv p.2)))
    have hcont_gpos : ContinuousOn g_pos diskSet := by
      have hη : ContinuousOn ηDisk diskSet := (by unfold ηDisk; fun_prop : Continuous ηDisk).continuousOn
      have hφ1 : ContinuousOn (fun p : ℝ × ℝ => φ (Φ_inv p.1)) diskSet :=
        fun p hp => ((continuous_φ.continuousAt.comp (continuousAt_Φ_inv (diskSet_subset_unitSquare hp).1)).comp
          continuous_fst.continuousAt).continuousWithinAt
      have hφ2 : ContinuousOn (fun p : ℝ × ℝ => φ (Φ_inv p.2)) diskSet :=
        fun p hp => ((continuous_φ.continuousAt.comp (continuousAt_Φ_inv (diskSet_subset_unitSquare hp).2)).comp
          continuous_snd.continuousAt).continuousWithinAt
      have hΦ1 : ContinuousOn (fun p : ℝ × ℝ => Φ_inv p.1) diskSet :=
        fun p hp => ((continuousAt_Φ_inv (diskSet_subset_unitSquare hp).1).comp
          continuous_fst.continuousAt).continuousWithinAt
      have hΦ2 : ContinuousOn (fun p : ℝ × ℝ => Φ_inv p.2) diskSet :=
        fun p hp => ((continuousAt_Φ_inv (diskSet_subset_unitSquare hp).2).comp
          continuous_snd.continuousAt).continuousWithinAt
      exact hη.mul (((continuousOn_v1D_fst.mul continuousOn_v1D_snd.neg).mul (hΦ1.sub hΦ2)).div
        (hφ1.mul hφ2) fun p _ => mul_ne_zero (ne_of_gt (φ_pos _)) (ne_of_gt (φ_pos _)))
    have higpos : IntegrableOn g_pos diskSet := hcont_gpos.integrableOn_compact isCompact_diskSet
    have hi_sub1 : IntegrableOn (fun p : ℝ × ℝ =>
        ηDisk p * (v1D p.1 * v1D p.2 * Φ_inv p.1 / (φ (Φ_inv p.1) * φ (Φ_inv p.2)))) diskSet := by
      have hη : ContinuousOn ηDisk diskSet := (by unfold ηDisk; fun_prop : Continuous ηDisk).continuousOn
      have hφ1 : ContinuousOn (fun p : ℝ × ℝ => φ (Φ_inv p.1)) diskSet :=
        fun p hp => ((continuous_φ.continuousAt.comp (continuousAt_Φ_inv (diskSet_subset_unitSquare hp).1)).comp
          continuous_fst.continuousAt).continuousWithinAt
      have hφ2 : ContinuousOn (fun p : ℝ × ℝ => φ (Φ_inv p.2)) diskSet :=
        fun p hp => ((continuous_φ.continuousAt.comp (continuousAt_Φ_inv (diskSet_subset_unitSquare hp).2)).comp
          continuous_snd.continuousAt).continuousWithinAt
      have hΦ1 : ContinuousOn (fun p : ℝ × ℝ => Φ_inv p.1) diskSet :=
        fun p hp => ((continuousAt_Φ_inv (diskSet_subset_unitSquare hp).1).comp
          continuous_fst.continuousAt).continuousWithinAt
      exact (hη.mul (((continuousOn_v1D_fst.mul continuousOn_v1D_snd).mul hΦ1).div
        (hφ1.mul hφ2) fun p _ => mul_ne_zero (ne_of_gt (φ_pos _)) (ne_of_gt (φ_pos _)))).integrableOn_compact isCompact_diskSet
    have hi_sub2 : IntegrableOn (fun p : ℝ × ℝ =>
        ηDisk p * (v1D p.1 * v1D p.2 * Φ_inv p.2 / (φ (Φ_inv p.1) * φ (Φ_inv p.2)))) diskSet := by
      have hη : ContinuousOn ηDisk diskSet := (by unfold ηDisk; fun_prop : Continuous ηDisk).continuousOn
      have hφ1 : ContinuousOn (fun p : ℝ × ℝ => φ (Φ_inv p.1)) diskSet :=
        fun p hp => ((continuous_φ.continuousAt.comp (continuousAt_Φ_inv (diskSet_subset_unitSquare hp).1)).comp
          continuous_fst.continuousAt).continuousWithinAt
      have hφ2 : ContinuousOn (fun p : ℝ × ℝ => φ (Φ_inv p.2)) diskSet :=
        fun p hp => ((continuous_φ.continuousAt.comp (continuousAt_Φ_inv (diskSet_subset_unitSquare hp).2)).comp
          continuous_snd.continuousAt).continuousWithinAt
      have hΦ2 : ContinuousOn (fun p : ℝ × ℝ => Φ_inv p.2) diskSet :=
        fun p hp => ((continuousAt_Φ_inv (diskSet_subset_unitSquare hp).2).comp
          continuous_snd.continuousAt).continuousWithinAt
      exact (hη.mul (((continuousOn_v1D_fst.mul continuousOn_v1D_snd).mul hΦ2).div
        (hφ1.mul hφ2) fun p _ => mul_ne_zero (ne_of_gt (φ_pos _)) (ne_of_gt (φ_pos _)))).integrableOn_compact isCompact_diskSet
    have ha1_eq2 : a1 = -(16 / 3 : ℝ) * ∫ p in diskSet, g_pos p := by
      rw [ha1_eq1, integral_diskSet_IBP_v, integral_diskSet_IBP_u]
      have hsub := integral_sub hi_sub1 hi_sub2
      have hneg_gpos : (fun p : ℝ × ℝ =>
          ηDisk p * (v1D p.1 * v1D p.2 * Φ_inv p.1 / (φ (Φ_inv p.1) * φ (Φ_inv p.2))) -
          ηDisk p * (v1D p.1 * v1D p.2 * Φ_inv p.2 / (φ (Φ_inv p.1) * φ (Φ_inv p.2)))) =
          fun p => -g_pos p := by ext p; simp only [g_pos]; ring
      rw [hneg_gpos, integral_neg] at hsub
      linarith only [hsub]
    -- Show `∫ p in diskSet, g_pos p > 0` using the inner box `B_c ⊆ diskSet`.
    let Bc : Set (ℝ × ℝ) :=
      Set.Icc (u₀ - rDisk / 2) (u₀ + rDisk / 2) ×ˢ Set.Icc (v₀ - rDisk / 2) (v₀ + rDisk / 2)
    have hBc_sub : Bc ⊆ diskSet := by
      rintro ⟨u, v⟩ ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
      simp only [diskSet, Set.mem_ofPred_eq]
      have h1 : (u - u₀) ^ 2 ≤ (rDisk / 2) ^ 2 := by
        rw [← sq_abs (u - u₀)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2
      have h2 : (v - v₀) ^ 2 ≤ (rDisk / 2) ^ 2 := by
        rw [← sq_abs (v - v₀)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2
      nlinarith [rDisk_pos]
    have hBc_compact : IsCompact Bc := isCompact_Icc.prod isCompact_Icc
    have hBc_ne : Bc.Nonempty := ⟨(u₀, v₀), ⟨by linarith [rDisk_pos], by linarith [rDisk_pos]⟩,
      ⟨by linarith [rDisk_pos], by linarith [rDisk_pos]⟩⟩
    obtain ⟨pmin, hpmin_mem, hpmin_le⟩ :=
      hBc_compact.exists_isMinOn hBc_ne (hcont_gpos.mono hBc_sub)
    have hgpos_pos_Bc : ∀ p ∈ Bc, 0 < g_pos p := by
      intro p hp
      have hpd := hBc_sub hp
      have hb := Φ_inv_bounds_on_diskSet hpd
      have hv1 : 0 < v1D p.1 := by unfold v1D; nlinarith [hb.1]
      have hv2 : 0 < -v1D p.2 := by unfold v1D; nlinarith [hb.2.1, hb.2.2]
      have hdiff : 0 < Φ_inv p.1 - Φ_inv p.2 := by linarith [hb.1, hb.2.2]
      have hη_pos : 0 < ηDisk p := by
        rcases hp with ⟨⟨hu1, hu2⟩, ⟨hv1', hv2'⟩⟩
        have h1 : (p.1 - u₀) ^ 2 ≤ (rDisk / 2) ^ 2 := by
          rw [← sq_abs (p.1 - u₀)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2
        have h2 : (p.2 - v₀) ^ 2 ≤ (rDisk / 2) ^ 2 := by
          rw [← sq_abs (p.2 - v₀)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2
        simp only [ηDisk]; nlinarith [rDisk_pos]
      have hφ1 := φ_pos (Φ_inv p.1)
      have hφ2 := φ_pos (Φ_inv p.2)
      simp only [g_pos]; positivity
    have hm_pos : 0 < g_pos pmin := hgpos_pos_Bc pmin hpmin_mem
    have hgpos_nn : ∀ p ∈ diskSet, 0 ≤ g_pos p := by
      intro p hp
      have hb := Φ_inv_bounds_on_diskSet hp
      have hv1 : 0 < v1D p.1 := by unfold v1D; nlinarith [hb.1]
      have hv2 : 0 < -v1D p.2 := by unfold v1D; nlinarith [hb.2.1, hb.2.2]
      have hdiff : 0 < Φ_inv p.1 - Φ_inv p.2 := by linarith [hb.1, hb.2.2]
      have hη_nn : 0 ≤ ηDisk p := by
        have hp' : (p.1 - u₀) ^ 2 + (p.2 - v₀) ^ 2 ≤ rDisk ^ 2 := hp
        simp only [ηDisk]; linarith
      have hφ1 := φ_pos (Φ_inv p.1)
      have hφ2 := φ_pos (Φ_inv p.2)
      simp only [g_pos]; positivity
    have hvol_Bc : volume.real Bc = rDisk ^ 2 := by
      have hr := rDisk_pos
      rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        show u₀ + rDisk / 2 - (u₀ - rDisk / 2) = rDisk by ring,
        show v₀ + rDisk / 2 - (v₀ - rDisk / 2) = rDisk by ring,
        ← ENNReal.ofReal_mul hr.le, ENNReal.toReal_ofReal (by positivity), sq]
    have hint_pos : 0 < ∫ p in diskSet, g_pos p := by
      have h1 : ∫ p in Bc, g_pos pmin ≤ ∫ p in Bc, g_pos p :=
        setIntegral_mono_on (integrableOn_const (by
          rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
          exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne))
          (higpos.mono_set hBc_sub) (measurableSet_Icc.prod measurableSet_Icc)
          (fun p hp => hpmin_le hp)
      have h2 : ∫ p in Bc, g_pos p ≤ ∫ p in diskSet, g_pos p :=
        setIntegral_mono_set higpos (by
          filter_upwards [ae_restrict_mem measurableSet_diskSet] with p hp; exact hgpos_nn p hp)
          (Eventually.of_forall hBc_sub)
      rw [setIntegral_const, smul_eq_mul, hvol_Bc] at h1
      have h3 : 0 < rDisk ^ 2 * g_pos pmin := mul_pos (sq_pos_of_pos rDisk_pos) hm_pos
      linarith only [h1, h2, h3]
    linarith only [ha1_eq2, hint_pos]
  -- Pick `θ₀ = min 1 (-a1 / (2 * (|a2| + |a3| + |a4| + 1))) > 0`.
  set M := |a2| + |a3| + |a4| + 1 with hM_def
  have hM_pos : 0 < M := by rw [hM_def]; positivity
  set θ₀ := min 1 (-a1 / (2 * M)) with hθ₀_def
  have hθ₀_pos : 0 < θ₀ := lt_min one_pos (div_pos (by linarith only [ha1_neg]) (by linarith only [hM_pos]))
  have hθ₀_le1 : θ₀ ≤ 1 := min_le_left _ _
  have hθ₀_le2 : θ₀ ≤ -a1 / (2 * M) := min_le_right _ _
  refine ⟨θ₀, hθ₀_pos, ?_⟩
  rw [hpoly θ₀, hJ0]
  have h3 : θ₀ ^ 3 ≤ θ₀ ^ 2 := by nlinarith only [hθ₀_pos, hθ₀_le1]
  have h4 : θ₀ ^ 4 ≤ θ₀ ^ 2 := by nlinarith only [hθ₀_pos, hθ₀_le1, h3]
  have htail : θ₀ ^ 2 * a2 + θ₀ ^ 3 * a3 + θ₀ ^ 4 * a4 ≤ θ₀ ^ 2 * M := by
    have h2' : θ₀ ^ 2 * a2 ≤ θ₀ ^ 2 * |a2| := mul_le_mul_of_nonneg_left (le_abs_self a2) (sq_nonneg θ₀)
    have h3' : θ₀ ^ 3 * a3 ≤ θ₀ ^ 2 * |a3| := by
      calc θ₀ ^ 3 * a3 ≤ θ₀ ^ 3 * |a3| := mul_le_mul_of_nonneg_left (le_abs_self a3) (pow_nonneg hθ₀_pos.le 3)
        _ ≤ θ₀ ^ 2 * |a3| := mul_le_mul_of_nonneg_right h3 (abs_nonneg a3)
    have h4' : θ₀ ^ 4 * a4 ≤ θ₀ ^ 2 * |a4| := by
      calc θ₀ ^ 4 * a4 ≤ θ₀ ^ 4 * |a4| := mul_le_mul_of_nonneg_left (le_abs_self a4) (pow_nonneg hθ₀_pos.le 4)
        _ ≤ θ₀ ^ 2 * |a4| := mul_le_mul_of_nonneg_right h4 (abs_nonneg a4)
    have h1' : 0 ≤ θ₀ ^ 2 * 1 := by positivity
    rw [hM_def]; linarith only [h2', h3', h4', h1']
  have hquad : θ₀ ^ 2 * M ≤ -θ₀ * a1 / 2 := by
    have h1 : θ₀ * M ≤ -a1 / 2 := by
      have := (le_div_iff₀ (by linarith only [hM_pos] : 0 < 2 * M)).mp hθ₀_le2
      linarith only [this]
    have h2 := mul_le_mul_of_nonneg_left h1 hθ₀_pos.le
    linarith only [h2]
  have hlin : θ₀ * a1 < 0 := mul_neg_of_pos_of_neg hθ₀_pos ha1_neg
  linarith only [htail, hquad, hlin]

/-! ## Section 6: Coupling `πn`, Upper Bound on `W₄`, and Final Contradiction -/

noncomputable def θ₀ : ℝ := exists_theta_JDisk_lt.choose

lemma θ₀_pos : 0 < θ₀ := exists_theta_JDisk_lt.choose_spec.1

lemma JDisk_θ₀_lt : JDisk θ₀ < JDisk 0 := exists_theta_JDisk_lt.choose_spec.2

noncomputable def Sn (n : ℕ) : Vec 2 → Vec 2 := S (θ₀ / Real.sqrt (n : ℝ))
noncomputable def G0n (n : ℕ) (z : Vec 2) : Vec 2 := toVec2 (Tn n (z.ofLp 0), Tn n (z.ofLp 1))
noncomputable def Gn (n : ℕ) (z : Vec 2) : Vec 2 := G0n n (Sn n z)
noncomputable def πn (n : ℕ) : Measure (Vec 2 × Vec 2) :=
  Measure.map (fun z : Vec 2 => (Gn n z, z)) (stdGaussian (Vec 2))

lemma measurable_G0n (n : ℕ) (hn : 1 ≤ n) : Measurable (G0n n) :=
  toVec2.measurable.comp
    (((measurable_Tn n hn).comp (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).prodMk
      ((measurable_Tn n hn).comp (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable))

lemma measurable_Gn (n : ℕ) (hn : 1 ≤ n) : Measurable (Gn n) :=
  (measurable_G0n n hn).comp (measurable_S _)

lemma map_snd_πn (n : ℕ) (hn : 1 ≤ n) :
    Measure.map Prod.snd (πn n) = stdGaussian (Vec 2) := by
  unfold πn
  have hm : Measurable (fun z : Vec 2 => (Gn n z, z)) := (measurable_Gn n hn).prodMk measurable_id
  have hcomp : Prod.snd ∘ (fun z : Vec 2 => (Gn n z, z)) = id := rfl
  rw [Measure.map_map measurable_snd hm, hcomp, Measure.map_id]

lemma map_fst_πn (n : ℕ) (hn : 1 ≤ n) :
    Measure.map Prod.fst (πn n) = normalizedSum μ2 n := by
  unfold πn
  have hm : Measurable (fun z : Vec 2 => (Gn n z, z)) := (measurable_Gn n hn).prodMk measurable_id
  rw [Measure.map_map measurable_fst hm]
  have hcomp : Prod.fst ∘ (fun z : Vec 2 => (Gn n z, z)) = G0n n ∘ S (θ₀ / Real.sqrt (n : ℝ)) := rfl
  rw [hcomp, ← Measure.map_map (measurable_G0n n hn) (measurable_S _),
    map_S_stdGaussian, ← map_toVec2_gaussianReal_prod,
    Measure.map_map (measurable_G0n n hn) toVec2.measurable]
  have hcomp2 : G0n n ∘ toVec2 = toVec2 ∘ Prod.map (Tn n) (Tn n) := by
    ext p i; fin_cases i <;> simp [G0n, toVec2_apply_zero, toVec2_apply_one]
  rw [hcomp2, ← Measure.map_map toVec2.measurable ((measurable_Tn n hn).prodMap (measurable_Tn n hn)),
    ← Measure.map_prod_map _ _ (measurable_Tn n hn) (measurable_Tn n hn),
    map_Tn_gaussianReal n hn, normalizedSum_μ2_eq n hn]

/-- Target limiting fourth-power constant `L4 = ∫ ‖(1/6) • correction μ2 z‖⁴ dγ`. -/
noncomputable def L4 : ℝ :=
  ∫ z : Vec 2, ‖(1 / 6 : ℝ) • correction μ2 z‖ ^ 4 ∂(stdGaussian (Vec 2))

lemma norm_correction_div_six_pow4 (p : ℝ × ℝ) :
    ‖(1 / 6 : ℝ) • correction μ2 (toVec2 p)‖ ^ 4 =
      (((p.1 ^ 2 - 1) / 3) ^ 2 + ((p.2 ^ 2 - 1) / 3) ^ 2) ^ 2 := by
  have hcorr : (1 / 6 : ℝ) • correction μ2 (toVec2 p) =
      toVec2 ((p.1 ^ 2 - 1) / 3, (p.2 ^ 2 - 1) / 3) := by
    rw [correction_μ2]
    ext i; fin_cases i
    · simp [toVec2_apply_zero]; ring
    · simp [toVec2_apply_one]; ring
  rw [hcorr]
  have hsq := norm_sq_toVec2 ((p.1 ^ 2 - 1) / 3, (p.2 ^ 2 - 1) / 3)
  calc ‖toVec2 ((p.1 ^ 2 - 1) / 3, (p.2 ^ 2 - 1) / 3)‖ ^ 4
      = (‖toVec2 ((p.1 ^ 2 - 1) / 3, (p.2 ^ 2 - 1) / 3)‖ ^ 2) ^ 2 := by ring
    _ = (((p.1 ^ 2 - 1) / 3) ^ 2 + ((p.2 ^ 2 - 1) / 3) ^ 2) ^ 2 := by rw [hsq]

lemma integrable_prod_pow_gaussianReal (a b : ℕ) :
    Integrable (fun p : ℝ × ℝ => |p.1| ^ a * |p.2| ^ b)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  (integrable_gaussianReal_abs_pow a).mul_prod (integrable_gaussianReal_abs_pow b)

lemma integrable_one_add_sq_prod (a b : ℕ) :
    Integrable (fun p : ℝ × ℝ => (8 * (1 + p.1 ^ 2)) ^ a * (8 * (1 + p.2 ^ 2)) ^ b)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  (integrable_gaussianReal_one_add_sq_pow a).mul_prod (integrable_gaussianReal_one_add_sq_pow b)

lemma integrable_correction_pow4 :
    Integrable (fun z : Vec 2 => ‖correction μ2 z‖ ^ 4) (stdGaussian (Vec 2)) := by
  rw [← map_toVec2_gaussianReal_prod,
    integrable_map_measure (by
      have hc : Continuous (correction μ2) := by
        have h : correction μ2 = fun z => toVec2 (2 * (z.ofLp 0 ^ 2 - 1), 2 * (z.ofLp 1 ^ 2 - 1)) :=
          funext correction_μ2
        rw [h]
        have h1 : Continuous (fun z : Vec 2 => (2 * (z.ofLp 0 ^ 2 - 1), 2 * (z.ofLp 1 ^ 2 - 1))) :=
          ((continuous_const.mul (((EuclideanSpace.proj (0 : Fin 2)).continuous.pow 2).sub continuous_const)).prodMk
            (continuous_const.mul (((EuclideanSpace.proj (1 : Fin 2)).continuous.pow 2).sub continuous_const)))
        have h2 : Continuous (toVec2 : ℝ × ℝ → Vec 2) :=
          (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
            (continuous_pi fun i => by fin_cases i <;> [exact continuous_fst; exact continuous_snd])
        exact h2.comp h1
      exact (hc.norm.pow 4).aestronglyMeasurable) toVec2.measurable.aemeasurable]
  have hdom : ∀ p : ℝ × ℝ, ‖‖correction μ2 (toVec2 p)‖ ^ 4‖ ≤
      (6 ^ 4 : ℝ) * ((8 * (1 + p.1 ^ 2)) ^ 4 * (8 * (1 + p.2 ^ 2)) ^ 0 +
        2 * ((8 * (1 + p.1 ^ 2)) ^ 2 * (8 * (1 + p.2 ^ 2)) ^ 2) +
        (8 * (1 + p.1 ^ 2)) ^ 0 * (8 * (1 + p.2 ^ 2)) ^ 4) := by
    intro p
    rw [Real.norm_of_nonneg (by positivity)]
    have hscale : ‖correction μ2 (toVec2 p)‖ ^ 4 =
        6 ^ 4 * ‖(1 / 6 : ℝ) • correction μ2 (toVec2 p)‖ ^ 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6), mul_pow]; ring
    rw [hscale, norm_correction_div_six_pow4]
    have h1 : ((p.1 ^ 2 - 1) / 3) ^ 2 ≤ (8 * (1 + p.1 ^ 2)) ^ 2 := by
      have : |(p.1 ^ 2 - 1) / 3| ≤ 8 * (1 + p.1 ^ 2) := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg p.1]
      rw [← sq_abs ((p.1 ^ 2 - 1) / 3)]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have h2 : ((p.2 ^ 2 - 1) / 3) ^ 2 ≤ (8 * (1 + p.2 ^ 2)) ^ 2 := by
      have : |(p.2 ^ 2 - 1) / 3| ≤ 8 * (1 + p.2 ^ 2) := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg p.2]
      rw [← sq_abs ((p.2 ^ 2 - 1) / 3)]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have hsq : (((p.1 ^ 2 - 1) / 3) ^ 2 + ((p.2 ^ 2 - 1) / 3) ^ 2) ^ 2 ≤
        ((8 * (1 + p.1 ^ 2)) ^ 2 + (8 * (1 + p.2 ^ 2)) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    simp only [pow_zero, mul_one, one_mul]
    have hexp : ((8 * (1 + p.1 ^ 2)) ^ 2 + (8 * (1 + p.2 ^ 2)) ^ 2) ^ 2 =
        (8 * (1 + p.1 ^ 2)) ^ 4 + 2 * ((8 * (1 + p.1 ^ 2)) ^ 2 * (8 * (1 + p.2 ^ 2)) ^ 2) +
          (8 * (1 + p.2 ^ 2)) ^ 4 := by ring
    nlinarith [hsq, hexp]
  have hint_dom : Integrable (fun p : ℝ × ℝ =>
      (6 ^ 4 : ℝ) * ((8 * (1 + p.1 ^ 2)) ^ 4 * (8 * (1 + p.2 ^ 2)) ^ 0 +
        2 * ((8 * (1 + p.1 ^ 2)) ^ 2 * (8 * (1 + p.2 ^ 2)) ^ 2) +
        (8 * (1 + p.1 ^ 2)) ^ 0 * (8 * (1 + p.2 ^ 2)) ^ 4))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (((integrable_one_add_sq_prod 4 0).add ((integrable_one_add_sq_prod 2 2).const_mul 2)).add
      (integrable_one_add_sq_prod 0 4)).const_mul _
  refine hint_dom.mono' ?_ (ae_of_all _ hdom)
  change AEStronglyMeasurable (fun p : ℝ × ℝ => ‖correction μ2 (toVec2 p)‖ ^ 4) _
  have heq : (fun p : ℝ × ℝ => ‖correction μ2 (toVec2 p)‖ ^ 4) =
      fun p => 6 ^ 4 * (((p.1 ^ 2 - 1) / 3) ^ 2 + ((p.2 ^ 2 - 1) / 3) ^ 2) ^ 2 := by
    ext p
    rw [show ‖correction μ2 (toVec2 p)‖ ^ 4 = 6 ^ 4 * ‖(1 / 6 : ℝ) • correction μ2 (toVec2 p)‖ ^ 4 by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6), mul_pow]; ring,
      norm_correction_div_six_pow4]
  rw [heq]; fun_prop

lemma eLpNorm_correction_div_six_pow4 :
    ((eLpNorm (correction μ2) (ENNReal.ofReal 4) (stdGaussian (Vec 2))).toReal / 6) ^ 4 = L4 := by
  have h4 : ENNReal.ofReal (4 : ℝ) = (4 : ℝ≥0∞) := by norm_num
  rw [h4, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  have hlin : (∫⁻ z : Vec 2, ‖correction μ2 z‖ₑ ^ (4 : ℝ) ∂(stdGaussian (Vec 2))) =
      ENNReal.ofReal (∫ z : Vec 2, ‖correction μ2 z‖ ^ 4 ∂(stdGaussian (Vec 2))) := by
    rw [ofReal_integral_eq_lintegral_ofReal integrable_correction_pow4
      (ae_of_all _ fun _ => by positivity)]
    refine lintegral_congr fun z => ?_
    rw [← ofReal_norm, show (4 : ℝ) = (4 : ℕ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (norm_nonneg _) 4]
  rw [hlin, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => by positivity)]
  have hint_nn : 0 ≤ ∫ z : Vec 2, ‖correction μ2 z‖ ^ 4 ∂(stdGaussian (Vec 2)) :=
    integral_nonneg fun _ => by positivity
  rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hint_nn]
  norm_num
  rw [L4]
  have hsmul : (fun z : Vec 2 => ‖(1 / 6 : ℝ) • correction μ2 z‖ ^ 4) =
      fun z => (1 / 6 : ℝ) ^ 4 * ‖correction μ2 z‖ ^ 4 := by
    ext z; rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6), mul_pow]
  rw [hsmul, integral_const_mul]
  ring

/-- `L4` written as a product of 1D Gaussian moments. -/
lemma L4_eq_1D_moments :
    L4 = 2 * (∫ t : ℝ, ((t ^ 2 - 1) / 3) ^ 4 ∂(gaussianReal 0 1)) +
      2 * (∫ t : ℝ, ((t ^ 2 - 1) / 3) ^ 2 ∂(gaussianReal 0 1)) ^ 2 := by
  have haesm : AEStronglyMeasurable (fun z : Vec 2 => ‖(1 / 6 : ℝ) • correction μ2 z‖ ^ 4)
      (Measure.map toVec2 ((gaussianReal 0 1).prod (gaussianReal 0 1))) := by
    rw [map_toVec2_gaussianReal_prod]
    have h : (fun z : Vec 2 => ‖(1 / 6 : ℝ) • correction μ2 z‖ ^ 4) =
        fun z => (1 / 6 : ℝ) ^ 4 * ‖correction μ2 z‖ ^ 4 := by
      ext z; rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6), mul_pow]
    rw [h]
    exact (integrable_correction_pow4.const_mul _).aestronglyMeasurable
  rw [L4, ← map_toVec2_gaussianReal_prod,
    integral_map toVec2.measurable.aemeasurable haesm]
  simp_rw [norm_correction_div_six_pow4]
  have hexp : (fun p : ℝ × ℝ => (((p.1 ^ 2 - 1) / 3) ^ 2 + ((p.2 ^ 2 - 1) / 3) ^ 2) ^ 2) =
      fun p => (((p.1 ^ 2 - 1) / 3) ^ 4 * (1 : ℝ) +
        2 * (((p.1 ^ 2 - 1) / 3) ^ 2 * ((p.2 ^ 2 - 1) / 3) ^ 2)) +
        (1 : ℝ) * ((p.2 ^ 2 - 1) / 3) ^ 4 := by ext p; ring
  have hi_sq : Integrable (fun t : ℝ => ((t ^ 2 - 1) / 3) ^ 2) (gaussianReal 0 1) := by
    refine (integrable_gaussianReal_one_add_sq_pow 2).mono' (by fun_prop) (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have : |(t ^ 2 - 1) / 3| ≤ 8 * (1 + t ^ 2) := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]
    rw [← sq_abs ((t ^ 2 - 1) / 3)]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hi_4 : Integrable (fun t : ℝ => ((t ^ 2 - 1) / 3) ^ 4) (gaussianReal 0 1) := by
    refine (integrable_gaussianReal_one_add_sq_pow 4).mono' (by fun_prop) (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have : |(t ^ 2 - 1) / 3| ≤ 8 * (1 + t ^ 2) := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]
    rw [show ((t ^ 2 - 1) / 3) ^ 4 = |(t ^ 2 - 1) / 3| ^ 4 by
      rw [← abs_pow, abs_of_nonneg (by positivity)]]
    exact pow_le_pow_left₀ (abs_nonneg _) this 4
  have hp1 : Integrable (fun p : ℝ × ℝ => ((p.1 ^ 2 - 1) / 3) ^ 4 * (1 : ℝ))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := hi_4.mul_prod (integrable_const 1)
  have hp2 : Integrable (fun p : ℝ × ℝ => 2 * (((p.1 ^ 2 - 1) / 3) ^ 2 * ((p.2 ^ 2 - 1) / 3) ^ 2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := (hi_sq.mul_prod hi_sq).const_mul 2
  have hp3 : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * ((p.2 ^ 2 - 1) / 3) ^ 4)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := (integrable_const 1).mul_prod hi_4
  have hp12 : Integrable (fun p : ℝ × ℝ => ((p.1 ^ 2 - 1) / 3) ^ 4 * (1 : ℝ) +
      2 * (((p.1 ^ 2 - 1) / 3) ^ 2 * ((p.2 ^ 2 - 1) / 3) ^ 2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := hp1.add hp2
  rw [hexp, integral_add hp12 hp3, integral_add hp1 hp2, integral_const_mul,
    integral_prod_mul (fun t => ((t ^ 2 - 1) / 3) ^ 4) (fun _ => (1 : ℝ)),
    integral_prod_mul (fun t => ((t ^ 2 - 1) / 3) ^ 2) (fun t => ((t ^ 2 - 1) / 3) ^ 2),
    integral_prod_mul (fun _ => (1 : ℝ)) (fun t => ((t ^ 2 - 1) / 3) ^ 4)]
  simp only [integral_const, probReal_univ, one_smul, mul_one, one_mul]
  ring

/-- Integrands `f0n` (unperturbed 1D quantile map) and `fn` (rotated coupling). -/
noncomputable def f0n (n : ℕ) (z : Vec 2) : ℝ := ‖Real.sqrt (n : ℝ) • (G0n n z - z)‖ ^ 4
noncomputable def fn (n : ℕ) (z : Vec 2) : ℝ := ‖Real.sqrt (n : ℝ) • (Gn n z - z)‖ ^ 4

lemma measurable_f0n (n : ℕ) (hn : 1 ≤ n) : Measurable (f0n n) :=
  ((continuous_norm : Continuous (fun z : Vec 2 => ‖z‖)).pow 4).measurable.comp
    ((continuous_const_smul (Real.sqrt (n : ℝ)) :
        Continuous (fun z : Vec 2 => Real.sqrt (n : ℝ) • z)).measurable.comp
      ((measurable_G0n n hn).sub measurable_id))

lemma measurable_fn (n : ℕ) (hn : 1 ≤ n) : Measurable (fn n) :=
  ((continuous_norm : Continuous (fun z : Vec 2 => ‖z‖)).pow 4).measurable.comp
    ((continuous_const_smul (Real.sqrt (n : ℝ)) :
        Continuous (fun z : Vec 2 => Real.sqrt (n : ℝ) • z)).measurable.comp
      ((measurable_Gn n hn).sub measurable_id))

lemma f0n_toVec2 (n : ℕ) (p : ℝ × ℝ) :
    f0n n (toVec2 p) =
      ((Real.sqrt (n : ℝ) * (Tn n p.1 - p.1)) ^ 2 +
        (Real.sqrt (n : ℝ) * (Tn n p.2 - p.2)) ^ 2) ^ 2 := by
  unfold f0n G0n
  have hvec : Real.sqrt (n : ℝ) • (toVec2 (Tn n ((toVec2 p).ofLp 0), Tn n ((toVec2 p).ofLp 1)) - toVec2 p) =
      toVec2 (Real.sqrt (n : ℝ) * (Tn n p.1 - p.1), Real.sqrt (n : ℝ) * (Tn n p.2 - p.2)) := by
    ext i; fin_cases i <;> simp [toVec2_apply_zero, toVec2_apply_one]
  rw [hvec]
  calc ‖toVec2 (Real.sqrt (n : ℝ) * (Tn n p.1 - p.1), Real.sqrt (n : ℝ) * (Tn n p.2 - p.2))‖ ^ 4
      = (‖toVec2 (Real.sqrt (n : ℝ) * (Tn n p.1 - p.1), Real.sqrt (n : ℝ) * (Tn n p.2 - p.2))‖ ^ 2) ^ 2 := by ring
    _ = _ := by rw [norm_sq_toVec2]

lemma integrable_f0n_eventually :
    ∀ᶠ n : ℕ in atTop, Integrable (f0n n) (stdGaussian (Vec 2)) := by
  filter_upwards [Tn_global_bound, eventually_ge_atTop 1] with n hbd hn
  rw [← map_toVec2_gaussianReal_prod,
    integrable_map_measure (measurable_f0n n hn).aestronglyMeasurable toVec2.measurable.aemeasurable]
  have hdom : ∀ p : ℝ × ℝ, ‖f0n n (toVec2 p)‖ ≤
      (8 * (1 + p.1 ^ 2)) ^ 4 * (8 * (1 + p.2 ^ 2)) ^ 0 +
      2 * ((8 * (1 + p.1 ^ 2)) ^ 2 * (8 * (1 + p.2 ^ 2)) ^ 2) +
      (8 * (1 + p.1 ^ 2)) ^ 0 * (8 * (1 + p.2 ^ 2)) ^ 4 := by
    intro p
    rw [Real.norm_of_nonneg (by unfold f0n; positivity), f0n_toVec2]
    have h1 : (Real.sqrt (n : ℝ) * (Tn n p.1 - p.1)) ^ 2 ≤ (8 * (1 + p.1 ^ 2)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd p.1) 2
    have h2 : (Real.sqrt (n : ℝ) * (Tn n p.2 - p.2)) ^ 2 ≤ (8 * (1 + p.2 ^ 2)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd p.2) 2
    have hsq := pow_le_pow_left₀ (by positivity) (add_le_add h1 h2) 2
    simp only [pow_zero, mul_one, one_mul]
    linarith [hsq, show ((8 * (1 + p.1 ^ 2)) ^ 2 + (8 * (1 + p.2 ^ 2)) ^ 2) ^ 2 =
      (8 * (1 + p.1 ^ 2)) ^ 4 + 2 * ((8 * (1 + p.1 ^ 2)) ^ 2 * (8 * (1 + p.2 ^ 2)) ^ 2) +
        (8 * (1 + p.2 ^ 2)) ^ 4 by ring]
  have hint_dom := ((integrable_one_add_sq_prod 4 0).add ((integrable_one_add_sq_prod 2 2).const_mul 2)).add
    (integrable_one_add_sq_prod 0 4)
  exact hint_dom.mono' ((measurable_f0n n hn).comp toVec2.measurable).aestronglyMeasurable
    (ae_of_all _ hdom)

lemma tendsto_An :
    Tendsto (fun n : ℕ => ∫ z : Vec 2, f0n n z ∂(stdGaussian (Vec 2))) atTop (nhds L4) := by
  have hlim : Tendsto (fun n : ℕ =>
      2 * (∫ t : ℝ, (Real.sqrt (n : ℝ) * (Tn n t - t)) ^ 4 ∂(gaussianReal 0 1)) +
      2 * (∫ t : ℝ, (Real.sqrt (n : ℝ) * (Tn n t - t)) ^ 2 ∂(gaussianReal 0 1)) ^ 2)
      atTop (nhds L4) := by
    rw [L4_eq_1D_moments]
    exact ((tendsto_integral_Tn_sub_pow 4).const_mul 2).add
      (((tendsto_integral_Tn_sub_pow 2).pow 2).const_mul 2)
  refine hlim.congr' ?_
  filter_upwards [Tn_global_bound, eventually_ge_atTop 1] with n hbd hn
  symm
  rw [← map_toVec2_gaussianReal_prod,
    integral_map toVec2.measurable.aemeasurable (measurable_f0n n hn).aestronglyMeasurable]
  simp_rw [f0n_toVec2]
  have hi2 : Integrable (fun t : ℝ => (Real.sqrt (n : ℝ) * (Tn n t - t)) ^ 2) (gaussianReal 0 1) := by
    refine (integrable_gaussianReal_one_add_sq_pow 2).mono'
      ((((measurable_Tn n hn).sub measurable_id).const_mul _ |>.pow_const 2).aestronglyMeasurable)
      (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbd t) 2
  have hi4 : Integrable (fun t : ℝ => (Real.sqrt (n : ℝ) * (Tn n t - t)) ^ 4) (gaussianReal 0 1) := by
    refine (integrable_gaussianReal_one_add_sq_pow 4).mono'
      ((((measurable_Tn n hn).sub measurable_id).const_mul _ |>.pow_const 4).aestronglyMeasurable)
      (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity),
      show (Real.sqrt (n : ℝ) * (Tn n t - t)) ^ 4 = |Real.sqrt (n : ℝ) * (Tn n t - t)| ^ 4 by
        rw [← abs_pow, abs_of_nonneg (by positivity)]]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbd t) 4
  have hexp : (fun p : ℝ × ℝ =>
      ((Real.sqrt (n : ℝ) * (Tn n p.1 - p.1)) ^ 2 + (Real.sqrt (n : ℝ) * (Tn n p.2 - p.2)) ^ 2) ^ 2) =
      fun p => ((Real.sqrt (n : ℝ) * (Tn n p.1 - p.1)) ^ 4 * (1 : ℝ) +
        2 * ((Real.sqrt (n : ℝ) * (Tn n p.1 - p.1)) ^ 2 * (Real.sqrt (n : ℝ) * (Tn n p.2 - p.2)) ^ 2)) +
        (1 : ℝ) * (Real.sqrt (n : ℝ) * (Tn n p.2 - p.2)) ^ 4 := by ext p; ring
  have hp1 : Integrable (fun p : ℝ × ℝ => (Real.sqrt (n : ℝ) * (Tn n p.1 - p.1)) ^ 4 * (1 : ℝ))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := hi4.mul_prod (integrable_const (1 : ℝ))
  have hp2 : Integrable (fun p : ℝ × ℝ =>
      2 * ((Real.sqrt (n : ℝ) * (Tn n p.1 - p.1)) ^ 2 * (Real.sqrt (n : ℝ) * (Tn n p.2 - p.2)) ^ 2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := (hi2.mul_prod hi2).const_mul 2
  have hp3 : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * (Real.sqrt (n : ℝ) * (Tn n p.2 - p.2)) ^ 4)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := (integrable_const (1 : ℝ)).mul_prod hi4
  have hp12 : Integrable (fun p : ℝ × ℝ => (Real.sqrt (n : ℝ) * (Tn n p.1 - p.1)) ^ 4 * (1 : ℝ) +
      2 * ((Real.sqrt (n : ℝ) * (Tn n p.1 - p.1)) ^ 2 * (Real.sqrt (n : ℝ) * (Tn n p.2 - p.2)) ^ 2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := hp1.add hp2
  rw [hexp, integral_add hp12 hp3, integral_add hp1 hp2, integral_const_mul,
    integral_prod_mul (fun t => (Real.sqrt (n : ℝ) * (Tn n t - t)) ^ 4) (fun _ => (1 : ℝ)),
    integral_prod_mul (fun t => (Real.sqrt (n : ℝ) * (Tn n t - t)) ^ 2)
      (fun t => (Real.sqrt (n : ℝ) * (Tn n t - t)) ^ 2),
    integral_prod_mul (fun _ => (1 : ℝ)) (fun t => (Real.sqrt (n : ℝ) * (Tn n t - t)) ^ 4)]
  simp only [integral_const, probReal_univ, one_smul, mul_one, one_mul]
  ring

/-- Uniform bound constant `M_D ≥ 1` for `Φ_inv` on `diskSet`. -/
noncomputable def MD : ℝ :=
  max 1 (max (|Φ_inv (u₀ - rDisk)|) (max (|Φ_inv (u₀ + rDisk)|)
    (max (|Φ_inv (v₀ - rDisk)|) (|Φ_inv (v₀ + rDisk)|))))

lemma one_le_MD : 1 ≤ MD := le_max_left _ _

lemma abs_Φ_inv_le_MD_u {u : ℝ} (hu : u ∈ Set.Icc (u₀ - rDisk) (u₀ + rDisk)) :
    |Φ_inv u| ≤ MD := by
  have hsub : ∀ x ∈ Set.Icc (u₀ - rDisk) (u₀ + rDisk), x ∈ Set.Ioo (0 : ℝ) 1 := fun x hx => by
    have h1 := Icc_u_subset_Ioo hx
    exact ⟨by linarith [Φ_pos 0, strictMono_Φ (by norm_num : (0 : ℝ) < 1), h1.1], h1.2⟩
  have hlo : Φ_inv (u₀ - rDisk) ≤ Φ_inv u :=
    strictMonoOn_Φ_inv.monotoneOn (hsub _ ⟨le_rfl, by linarith [rDisk_pos]⟩) (hsub _ hu) hu.1
  have hhi : Φ_inv u ≤ Φ_inv (u₀ + rDisk) :=
    strictMonoOn_Φ_inv.monotoneOn (hsub _ hu) (hsub _ ⟨by linarith [rDisk_pos], le_rfl⟩) hu.2
  have h1 : |Φ_inv (u₀ - rDisk)| ≤ MD :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have h2 : |Φ_inv (u₀ + rDisk)| ≤ MD :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  rw [abs_le]
  exact ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h2).2]⟩

lemma abs_Φ_inv_le_MD_v {v : ℝ} (hv : v ∈ Set.Icc (v₀ - rDisk) (v₀ + rDisk)) :
    |Φ_inv v| ≤ MD := by
  have hsub : ∀ x ∈ Set.Icc (v₀ - rDisk) (v₀ + rDisk), x ∈ Set.Ioo (0 : ℝ) 1 := fun x hx => by
    have h1 := Icc_v_subset_Ioo hx
    exact ⟨by linarith [Φ_pos 0, h1.1], by linarith [Φ_lt_one 1, h1.2]⟩
  have hlo : Φ_inv (v₀ - rDisk) ≤ Φ_inv v :=
    strictMonoOn_Φ_inv.monotoneOn (hsub _ ⟨le_rfl, by linarith [rDisk_pos]⟩) (hsub _ hv) hv.1
  have hhi : Φ_inv v ≤ Φ_inv (v₀ + rDisk) :=
    strictMonoOn_Φ_inv.monotoneOn (hsub _ hv) (hsub _ ⟨by linarith [rDisk_pos], le_rfl⟩) hv.2
  have h1 : |Φ_inv (v₀ - rDisk)| ≤ MD :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have h2 : |Φ_inv (v₀ + rDisk)| ≤ MD :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  rw [abs_le]
  exact ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h2).2]⟩

lemma lipschitz_Φ_inv_Icc_u {a b : ℝ}
    (ha : a ∈ Set.Icc (u₀ - rDisk) (u₀ + rDisk)) (hb : b ∈ Set.Icc (u₀ - rDisk) (u₀ + rDisk)) :
    |Φ_inv a - Φ_inv b| ≤ (φ MD)⁻¹ * |a - b| := by
  have hsub : ∀ x ∈ Set.Icc (u₀ - rDisk) (u₀ + rDisk), x ∈ Set.Ioo (0 : ℝ) 1 := fun x hx => by
    have h1 := Icc_u_subset_Ioo hx
    exact ⟨by linarith [Φ_pos 0, strictMono_Φ (by norm_num : (0 : ℝ) < 1), h1.1], h1.2⟩
  have hbound : ∀ x ∈ Set.Icc (u₀ - rDisk) (u₀ + rDisk), ‖(φ (Φ_inv x))⁻¹‖ ≤ (φ MD)⁻¹ := by
    intro x hx
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (φ_nonneg _))]
    apply inv_anti₀ (φ_pos MD)
    rw [φ_eq, φ_eq]
    have hsq : (Φ_inv x) ^ 2 ≤ MD ^ 2 := by
      rw [← sq_abs (Φ_inv x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_Φ_inv_le_MD_u hx) 2
    gcongr
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Φ_inv) (f' := fun x => (φ (Φ_inv x))⁻¹) (s := Set.Icc (u₀ - rDisk) (u₀ + rDisk))
    (fun x hx => (hasDerivAt_Φ_inv (hsub x hx)).hasDerivWithinAt)
    hbound (convex_Icc _ _) hb ha
  simpa only [Real.norm_eq_abs] using hmvt

lemma lipschitz_Φ_inv_Icc_v {a b : ℝ}
    (ha : a ∈ Set.Icc (v₀ - rDisk) (v₀ + rDisk)) (hb : b ∈ Set.Icc (v₀ - rDisk) (v₀ + rDisk)) :
    |Φ_inv a - Φ_inv b| ≤ (φ MD)⁻¹ * |a - b| := by
  have hsub : ∀ x ∈ Set.Icc (v₀ - rDisk) (v₀ + rDisk), x ∈ Set.Ioo (0 : ℝ) 1 := fun x hx => by
    have h1 := Icc_v_subset_Ioo hx
    exact ⟨by linarith [Φ_pos 0, h1.1], by linarith [Φ_lt_one 1, h1.2]⟩
  have hbound : ∀ x ∈ Set.Icc (v₀ - rDisk) (v₀ + rDisk), ‖(φ (Φ_inv x))⁻¹‖ ≤ (φ MD)⁻¹ := by
    intro x hx
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (φ_nonneg _))]
    apply inv_anti₀ (φ_pos MD)
    rw [φ_eq, φ_eq]
    have hsq : (Φ_inv x) ^ 2 ≤ MD ^ 2 := by
      rw [← sq_abs (Φ_inv x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_Φ_inv_le_MD_v hx) 2
    gcongr
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Φ_inv) (f' := fun x => (φ (Φ_inv x))⁻¹) (s := Set.Icc (v₀ - rDisk) (v₀ + rDisk))
    (fun x hx => (hasDerivAt_Φ_inv (hsub x hx)).hasDerivWithinAt)
    hbound (convex_Icc _ _) hb ha
  simpa only [Real.norm_eq_abs] using hmvt

lemma abs_cos_sub_one_le (x : ℝ) : |Real.cos x - 1| ≤ |x| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.cos) (f' := fun t => -Real.sin t) (s := Set.univ)
    (fun t _ => (Real.hasDerivAt_cos t).hasDerivWithinAt)
    (fun t _ => by rw [norm_neg, Real.norm_eq_abs]; exact Real.abs_sin_le_one t)
    convex_univ (Set.mem_univ 0) (Set.mem_univ x)
  simpa [Real.cos_zero, Real.norm_eq_abs] using hmvt

lemma rotAff_sub_le (θ : ℝ) {p : ℝ × ℝ} (hp : p ∈ diskSet) :
    |(rotAff θ p).1 - p.1| ≤ 2 * |θ| * rDisk ∧ |(rotAff θ p).2 - p.2| ≤ 2 * |θ| * rDisk := by
  have hIcc := diskSet_subset_Icc hp
  have hp1 : |p.1 - u₀| ≤ rDisk := abs_le.mpr ⟨by linarith [hIcc.1.1], by linarith [hIcc.1.2]⟩
  have hp2 : |p.2 - v₀| ≤ rDisk := abs_le.mpr ⟨by linarith [hIcc.2.1], by linarith [hIcc.2.2]⟩
  have hcos := abs_cos_sub_one_le θ
  have hsin : |Real.sin θ| ≤ |θ| := Real.abs_sin_le_abs
  constructor
  · have h1 : (rotAff θ p).1 - p.1 = (Real.cos θ - 1) * (p.1 - u₀) - Real.sin θ * (p.2 - v₀) := by
      simp only [rotAff]; ring
    rw [h1]
    calc |(Real.cos θ - 1) * (p.1 - u₀) - Real.sin θ * (p.2 - v₀)|
        ≤ |(Real.cos θ - 1) * (p.1 - u₀)| + |Real.sin θ * (p.2 - v₀)| := abs_sub _ _
      _ = |Real.cos θ - 1| * |p.1 - u₀| + |Real.sin θ| * |p.2 - v₀| := by rw [abs_mul, abs_mul]
      _ ≤ |θ| * rDisk + |θ| * rDisk := add_le_add
          (mul_le_mul hcos hp1 (abs_nonneg _) (abs_nonneg _))
          (mul_le_mul hsin hp2 (abs_nonneg _) (abs_nonneg _))
      _ = 2 * |θ| * rDisk := by ring
  · have h2 : (rotAff θ p).2 - p.2 = Real.sin θ * (p.1 - u₀) + (Real.cos θ - 1) * (p.2 - v₀) := by
      simp only [rotAff]; ring
    rw [h2]
    calc |Real.sin θ * (p.1 - u₀) + (Real.cos θ - 1) * (p.2 - v₀)|
        ≤ |Real.sin θ * (p.1 - u₀)| + |(Real.cos θ - 1) * (p.2 - v₀)| := abs_add_le _ _
      _ = |Real.sin θ| * |p.1 - u₀| + |Real.cos θ - 1| * |p.2 - v₀| := by rw [abs_mul, abs_mul]
      _ ≤ |θ| * rDisk + |θ| * rDisk := add_le_add
          (mul_le_mul hsin hp1 (abs_nonneg _) (abs_nonneg _))
          (mul_le_mul hcos hp2 (abs_nonneg _) (abs_nonneg _))
      _ = 2 * |θ| * rDisk := by ring

lemma fn_Ψ_inv_eq {n : ℕ} {p : ℝ × ℝ} (hp : p ∈ diskSet) :
    let q := rotAff (θ₀ / Real.sqrt (n : ℝ)) p
    fn n (Ψ_inv p) =
      ((Real.sqrt (n : ℝ) * (Tn n (Φ_inv q.1) - Φ_inv p.1)) ^ 2 +
        (Real.sqrt (n : ℝ) * (Tn n (Φ_inv q.2) - Φ_inv p.2)) ^ 2) ^ 2 := by
  intro q
  have hsq_mem := diskSet_subset_unitSquare hp
  have hΨ : Ψ (Ψ_inv p) = p := Ψ_Ψ_inv hsq_mem
  have hrot : rotD (θ₀ / Real.sqrt (n : ℝ)) p = q := by
    simp [rotD, hp, q]
  have hS : Sn n (Ψ_inv p) = Ψ_inv q := by simp [Sn, S, hΨ, hrot]
  have hvec : Real.sqrt (n : ℝ) • (Gn n (Ψ_inv p) - Ψ_inv p) =
      toVec2 (Real.sqrt (n : ℝ) * (Tn n (Φ_inv q.1) - Φ_inv p.1),
        Real.sqrt (n : ℝ) * (Tn n (Φ_inv q.2) - Φ_inv p.2)) := by
    rw [Gn, hS]
    ext i; fin_cases i <;> simp [G0n, Ψ_inv, toVec2_apply_zero, toVec2_apply_one]
  unfold fn
  rw [hvec]
  calc ‖toVec2 (Real.sqrt (n : ℝ) * (Tn n (Φ_inv q.1) - Φ_inv p.1),
        Real.sqrt (n : ℝ) * (Tn n (Φ_inv q.2) - Φ_inv p.2))‖ ^ 4
      = (‖toVec2 (Real.sqrt (n : ℝ) * (Tn n (Φ_inv q.1) - Φ_inv p.1),
          Real.sqrt (n : ℝ) * (Tn n (Φ_inv q.2) - Φ_inv p.2))‖ ^ 2) ^ 2 := by ring
    _ = _ := by rw [norm_sq_toVec2]

/-- Uniform constant bound on `|fn n (Ψ_inv p) - f0n n (Ψ_inv p)|` on `diskSet`. -/
noncomputable def CDisk : ℝ :=
  8 * (8 * (1 + MD ^ 2) + 2 * (φ MD)⁻¹ * θ₀ * rDisk) ^ 4

lemma fn_sub_f0n_bound_diskSet :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ diskSet,
      ‖fn n (Ψ_inv p) - f0n n (Ψ_inv p)‖ ≤ CDisk := by
  filter_upwards [Tn_global_bound, eventually_ge_atTop 1] with n hbd hn
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  intro p hp
  set q := rotAff (θ₀ / Real.sqrt (n : ℝ)) p
  have hq : q ∈ diskSet := (rotAff_mem_diskSet_iff _ p).mpr hp
  have hpIcc := diskSet_subset_Icc hp
  have hqIcc := diskSet_subset_Icc hq
  have hrot := rotAff_sub_le (θ₀ / Real.sqrt (n : ℝ)) hp
  have habs_θ : |θ₀ / Real.sqrt (n : ℝ)| = θ₀ / Real.sqrt (n : ℝ) :=
    abs_of_pos (div_pos θ₀_pos hsn)
  have hlip1 : Real.sqrt (n : ℝ) * |Φ_inv q.1 - Φ_inv p.1| ≤ 2 * (φ MD)⁻¹ * θ₀ * rDisk := by
    have h1 := lipschitz_Φ_inv_Icc_u hqIcc.1 hpIcc.1
    have h2 : |q.1 - p.1| ≤ 2 * (θ₀ / Real.sqrt (n : ℝ)) * rDisk := by simpa [q, habs_θ] using hrot.1
    calc Real.sqrt (n : ℝ) * |Φ_inv q.1 - Φ_inv p.1|
        ≤ Real.sqrt (n : ℝ) * ((φ MD)⁻¹ * (2 * (θ₀ / Real.sqrt (n : ℝ)) * rDisk)) :=
          mul_le_mul_of_nonneg_left (le_trans h1 (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (φ_nonneg _)))) hsn.le
      _ = 2 * (φ MD)⁻¹ * θ₀ * rDisk := by field_simp [ne_of_gt hsn]
  have hlip2 : Real.sqrt (n : ℝ) * |Φ_inv q.2 - Φ_inv p.2| ≤ 2 * (φ MD)⁻¹ * θ₀ * rDisk := by
    have h1 := lipschitz_Φ_inv_Icc_v hqIcc.2 hpIcc.2
    have h2 : |q.2 - p.2| ≤ 2 * (θ₀ / Real.sqrt (n : ℝ)) * rDisk := by simpa [q, habs_θ] using hrot.2
    calc Real.sqrt (n : ℝ) * |Φ_inv q.2 - Φ_inv p.2|
        ≤ Real.sqrt (n : ℝ) * ((φ MD)⁻¹ * (2 * (θ₀ / Real.sqrt (n : ℝ)) * rDisk)) :=
          mul_le_mul_of_nonneg_left (le_trans h1 (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (φ_nonneg _)))) hsn.le
      _ = 2 * (φ MD)⁻¹ * θ₀ * rDisk := by field_simp [ne_of_gt hsn]
  set B := 8 * (1 + MD ^ 2) + 2 * (φ MD)⁻¹ * θ₀ * rDisk
  have hB_nn : 0 ≤ B := by
    have h1 := θ₀_pos.le; have h2 := rDisk_pos.le; have h3 := (φ_pos MD).le; positivity
  have hT_bound : ∀ w : ℝ, |w| ≤ MD → |Real.sqrt (n : ℝ) * (Tn n w - w)| ≤ 8 * (1 + MD ^ 2) := by
    intro w hw
    have hsq : w ^ 2 ≤ MD ^ 2 := by rw [← sq_abs w]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2
    linarith [hbd w]
  have hdx : |Real.sqrt (n : ℝ) * (Tn n (Φ_inv q.1) - Φ_inv p.1)| ≤ B := by
    have hsplit : Real.sqrt (n : ℝ) * (Tn n (Φ_inv q.1) - Φ_inv p.1) =
        Real.sqrt (n : ℝ) * (Tn n (Φ_inv q.1) - Φ_inv q.1) +
        Real.sqrt (n : ℝ) * (Φ_inv q.1 - Φ_inv p.1) := by ring
    rw [hsplit]
    calc _ ≤ |Real.sqrt (n : ℝ) * (Tn n (Φ_inv q.1) - Φ_inv q.1)| +
            |Real.sqrt (n : ℝ) * (Φ_inv q.1 - Φ_inv p.1)| := abs_add_le _ _
      _ = |Real.sqrt (n : ℝ) * (Tn n (Φ_inv q.1) - Φ_inv q.1)| +
            Real.sqrt (n : ℝ) * |Φ_inv q.1 - Φ_inv p.1| := by
              rw [abs_mul (Real.sqrt (n : ℝ)) (Φ_inv q.1 - Φ_inv p.1), abs_of_pos hsn]
      _ ≤ B := by linarith [hT_bound _ (abs_Φ_inv_le_MD_u hqIcc.1), hlip1]
  have hdy : |Real.sqrt (n : ℝ) * (Tn n (Φ_inv q.2) - Φ_inv p.2)| ≤ B := by
    have hsplit : Real.sqrt (n : ℝ) * (Tn n (Φ_inv q.2) - Φ_inv p.2) =
        Real.sqrt (n : ℝ) * (Tn n (Φ_inv q.2) - Φ_inv q.2) +
        Real.sqrt (n : ℝ) * (Φ_inv q.2 - Φ_inv p.2) := by ring
    rw [hsplit]
    calc _ ≤ |Real.sqrt (n : ℝ) * (Tn n (Φ_inv q.2) - Φ_inv q.2)| +
            |Real.sqrt (n : ℝ) * (Φ_inv q.2 - Φ_inv p.2)| := abs_add_le _ _
      _ = |Real.sqrt (n : ℝ) * (Tn n (Φ_inv q.2) - Φ_inv q.2)| +
            Real.sqrt (n : ℝ) * |Φ_inv q.2 - Φ_inv p.2| := by
              rw [abs_mul (Real.sqrt (n : ℝ)) (Φ_inv q.2 - Φ_inv p.2), abs_of_pos hsn]
      _ ≤ B := by linarith [hT_bound _ (abs_Φ_inv_le_MD_v hqIcc.2), hlip2]
  have hfn_le : fn n (Ψ_inv p) ≤ 4 * B ^ 4 := by
    rw [fn_Ψ_inv_eq hp]
    have h1 : (Real.sqrt (n : ℝ) * (Tn n (Φ_inv q.1) - Φ_inv p.1)) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdx 2
    have h2 : (Real.sqrt (n : ℝ) * (Tn n (Φ_inv q.2) - Φ_inv p.2)) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdy 2
    calc _ ≤ (B ^ 2 + B ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) (add_le_add h1 h2) 2
      _ = 4 * B ^ 4 := by ring
  have hf0n_le : f0n n (Ψ_inv p) ≤ 4 * B ^ 4 := by
    rw [Ψ_inv, f0n_toVec2]
    have h1 : (Real.sqrt (n : ℝ) * (Tn n (Φ_inv p.1) - Φ_inv p.1)) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]
      have hle : |Real.sqrt (n : ℝ) * (Tn n (Φ_inv p.1) - Φ_inv p.1)| ≤ B := by
        have := hT_bound _ (abs_Φ_inv_le_MD_u hpIcc.1)
        have hnn : 0 ≤ 2 * (φ MD)⁻¹ * θ₀ * rDisk := by
          have := θ₀_pos.le; have := rDisk_pos.le; have := (φ_pos MD).le; positivity
        linarith
      exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    have h2 : (Real.sqrt (n : ℝ) * (Tn n (Φ_inv p.2) - Φ_inv p.2)) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]
      have hle : |Real.sqrt (n : ℝ) * (Tn n (Φ_inv p.2) - Φ_inv p.2)| ≤ B := by
        have := hT_bound _ (abs_Φ_inv_le_MD_v hpIcc.2)
        have hnn : 0 ≤ 2 * (φ MD)⁻¹ * θ₀ * rDisk := by
          have := θ₀_pos.le; have := rDisk_pos.le; have := (φ_pos MD).le; positivity
        linarith
      exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    calc _ ≤ (B ^ 2 + B ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) (add_le_add h1 h2) 2
      _ = 4 * B ^ 4 := by ring
  rw [Real.norm_eq_abs]
  have hnn1 : 0 ≤ fn n (Ψ_inv p) := by unfold fn; positivity
  have hnn2 : 0 ≤ f0n n (Ψ_inv p) := by unfold f0n; positivity
  have habs : |fn n (Ψ_inv p) - f0n n (Ψ_inv p)| ≤ fn n (Ψ_inv p) + f0n n (Ψ_inv p) := by
    rw [abs_le]; constructor <;> linarith
  simp only [CDisk]
  linarith

/-- Pointwise convergence of `fn n (Ψ_inv p) - f0n n (Ψ_inv p)` for every `p ∈ diskSet`. -/
lemma fn_sub_f0n_tendsto_pt {p : ℝ × ℝ} (hp : p ∈ diskSet) :
    Tendsto (fun n : ℕ => fn n (Ψ_inv p) - f0n n (Ψ_inv p)) atTop
      (nhds (((v1D p.1 + θ₀ * w1D_x p) ^ 2 + (v1D p.2 + θ₀ * w1D_y p) ^ 2) ^ 2 -
        ((v1D p.1) ^ 2 + (v1D p.2) ^ 2) ^ 2)) := by
  have hsq := diskSet_subset_unitSquare hp
  have hθ_zero : Tendsto (fun n : ℕ => θ₀ / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hθ_ne : ∀ᶠ n : ℕ in atTop, θ₀ / Real.sqrt (n : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    exact div_ne_zero (ne_of_gt θ₀_pos) (ne_of_gt hsn)
  -- Derivative of `θ ↦ Φ_inv (rotAff θ p).1` and `.2` at `θ = 0`.
  have hd_rot1 : HasDerivAt (fun θ : ℝ => (rotAff θ p).1) (-(p.2 - v₀)) 0 := by
    have h1 : HasDerivAt (fun θ : ℝ => Real.cos θ * (p.1 - u₀)) (0 : ℝ) 0 := by
      have := (Real.hasDerivAt_cos 0).mul_const (p.1 - u₀)
      simpa [Real.sin_zero] using this
    have h2 : HasDerivAt (fun θ : ℝ => Real.sin θ * (p.2 - v₀)) (p.2 - v₀) 0 := by
      have := (Real.hasDerivAt_sin 0).mul_const (p.2 - v₀)
      simpa [Real.cos_zero] using this
    exact ((h1.const_add u₀).sub h2).congr_deriv (by ring)
  have hd_rot2 : HasDerivAt (fun θ : ℝ => (rotAff θ p).2) (p.1 - u₀) 0 := by
    have h1 : HasDerivAt (fun θ : ℝ => Real.sin θ * (p.1 - u₀)) (p.1 - u₀) 0 := by
      have := (Real.hasDerivAt_sin 0).mul_const (p.1 - u₀)
      simpa [Real.cos_zero] using this
    have h2 : HasDerivAt (fun θ : ℝ => Real.cos θ * (p.2 - v₀)) (0 : ℝ) 0 := by
      have := (Real.hasDerivAt_cos 0).mul_const (p.2 - v₀)
      simpa [Real.sin_zero] using this
    exact ((h1.const_add v₀).add h2).congr_deriv (by ring)
  have hrot0 : rotAff 0 p = p := by ext <;> simp [rotAff, Real.cos_zero, Real.sin_zero]
  have hd1 : HasDerivAt (fun θ : ℝ => Φ_inv (rotAff θ p).1) (w1D_x p) 0 := by
    have hΦ : HasDerivAt Φ_inv (φ (Φ_inv p.1))⁻¹ ((rotAff 0 p).1) := by
      simpa [hrot0] using hasDerivAt_Φ_inv hsq.1
    have hcomp := hΦ.comp (0 : ℝ) hd_rot1
    exact hcomp.congr_deriv (by simp [w1D_x, div_eq_mul_inv, mul_comm])
  have hd2 : HasDerivAt (fun θ : ℝ => Φ_inv (rotAff θ p).2) (w1D_y p) 0 := by
    have hΦ : HasDerivAt Φ_inv (φ (Φ_inv p.2))⁻¹ ((rotAff 0 p).2) := by
      simpa [hrot0] using hasDerivAt_Φ_inv hsq.2
    have hcomp := hΦ.comp (0 : ℝ) hd_rot2
    exact hcomp.congr_deriv (by simp [w1D_y, div_eq_mul_inv, mul_comm])
  -- Slope convergence `√n * (Φ_inv q_n.1 - Φ_inv p.1) → θ₀ * w1D_x p`.
  have hslope1 : Tendsto (fun n : ℕ =>
      Real.sqrt (n : ℝ) * (Φ_inv (rotAff (θ₀ / Real.sqrt (n : ℝ)) p).1 - Φ_inv p.1))
      atTop (nhds (θ₀ * w1D_x p)) := by
    have hnhds : Tendsto (fun n : ℕ => θ₀ / Real.sqrt (n : ℝ)) atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) :=
      tendsto_nhdsWithin_iff.mpr ⟨hθ_zero, hθ_ne⟩
    have hlim := ((hasDerivAt_iff_tendsto_slope_zero.mp hd1).comp hnhds).const_mul θ₀
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    simp only [Function.comp_apply, zero_add, hrot0, smul_eq_mul]
    field_simp [ne_of_gt hsn, ne_of_gt θ₀_pos]
  have hslope2 : Tendsto (fun n : ℕ =>
      Real.sqrt (n : ℝ) * (Φ_inv (rotAff (θ₀ / Real.sqrt (n : ℝ)) p).2 - Φ_inv p.2))
      atTop (nhds (θ₀ * w1D_y p)) := by
    have hnhds : Tendsto (fun n : ℕ => θ₀ / Real.sqrt (n : ℝ)) atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) :=
      tendsto_nhdsWithin_iff.mpr ⟨hθ_zero, hθ_ne⟩
    have hlim := ((hasDerivAt_iff_tendsto_slope_zero.mp hd2).comp hnhds).const_mul θ₀
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    simp only [Function.comp_apply, zero_add, hrot0, smul_eq_mul]
    field_simp [ne_of_gt hsn, ne_of_gt θ₀_pos]
  -- Uniform convergence of `√n (Tn n w_n - w_n) → (w^2 - 1)/3` along `w_n → w` in `[-MD, MD]`.
  have hT_along : ∀ (w : ℕ → ℝ) (w0 : ℝ), (∀ n, w n ∈ Set.Icc (-MD) MD) →
      Tendsto w atTop (nhds w0) →
      Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * (Tn n (w n) - w n)) atTop (nhds ((w0 ^ 2 - 1) / 3)) := by
    intro w w0 hw_mem hw_lim
    have hpoly : Tendsto (fun n : ℕ => ((w n) ^ 2 - 1) / 3) atTop (nhds ((w0 ^ 2 - 1) / 3)) :=
      ((hw_lim.pow 2).sub tendsto_const_nhds).div_const 3
    rw [Metric.tendsto_atTop] at hpoly ⊢
    intro ε hε
    obtain ⟨N1, hN1⟩ := eventually_atTop.mp (uniform_tendsto_Tn_sub_id MD one_le_MD (ε / 2) (by linarith))
    obtain ⟨N2, hN2⟩ := hpoly (ε / 2) (by linarith)
    refine ⟨max N1 N2, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have h1 := hN1 n (le_trans (le_max_left _ _) hn) (w n) (hw_mem n)
    have h2 := hN2 n (le_trans (le_max_right _ _) hn)
    rw [Real.dist_eq] at h2
    have htri := abs_add_le
      (Real.sqrt (n : ℝ) * (Tn n (w n) - w n) - ((w n) ^ 2 - 1) / 3)
      (((w n) ^ 2 - 1) / 3 - (w0 ^ 2 - 1) / 3)
    have heq : (Real.sqrt (n : ℝ) * (Tn n (w n) - w n) - ((w n) ^ 2 - 1) / 3) +
        (((w n) ^ 2 - 1) / 3 - (w0 ^ 2 - 1) / 3) =
        Real.sqrt (n : ℝ) * (Tn n (w n) - w n) - (w0 ^ 2 - 1) / 3 := by ring
    rw [heq] at htri
    linarith
  have hw1_lim : Tendsto (fun n : ℕ => Φ_inv (rotAff (θ₀ / Real.sqrt (n : ℝ)) p).1)
      atTop (nhds (Φ_inv p.1)) := by
    simpa [Function.comp_def, hrot0] using hd1.continuousAt.tendsto.comp hθ_zero
  have hw2_lim : Tendsto (fun n : ℕ => Φ_inv (rotAff (θ₀ / Real.sqrt (n : ℝ)) p).2)
      atTop (nhds (Φ_inv p.2)) := by
    simpa [Function.comp_def, hrot0] using hd2.continuousAt.tendsto.comp hθ_zero
  have hT1 := hT_along (fun n => Φ_inv (rotAff (θ₀ / Real.sqrt (n : ℝ)) p).1) (Φ_inv p.1)
    (fun n => abs_le.mp (abs_Φ_inv_le_MD_u (diskSet_subset_Icc ((rotAff_mem_diskSet_iff _ p).mpr hp)).1))
    hw1_lim
  have hT2 := hT_along (fun n => Φ_inv (rotAff (θ₀ / Real.sqrt (n : ℝ)) p).2) (Φ_inv p.2)
    (fun n => abs_le.mp (abs_Φ_inv_le_MD_v (diskSet_subset_Icc ((rotAff_mem_diskSet_iff _ p).mpr hp)).2))
    hw2_lim
  have hT01 := hT_along (fun _ => Φ_inv p.1) (Φ_inv p.1)
    (fun _ => abs_le.mp (abs_Φ_inv_le_MD_u (diskSet_subset_Icc hp).1)) tendsto_const_nhds
  have hT02 := hT_along (fun _ => Φ_inv p.2) (Φ_inv p.2)
    (fun _ => abs_le.mp (abs_Φ_inv_le_MD_v (diskSet_subset_Icc hp).2)) tendsto_const_nhds
  have hsum1 : Tendsto (fun n : ℕ =>
      Real.sqrt (n : ℝ) * (Tn n (Φ_inv (rotAff (θ₀ / Real.sqrt (n : ℝ)) p).1) - Φ_inv p.1))
      atTop (nhds (v1D p.1 + θ₀ * w1D_x p)) := by
    refine (hT1.add hslope1).congr fun n => ?_
    ring
  have hsum2 : Tendsto (fun n : ℕ =>
      Real.sqrt (n : ℝ) * (Tn n (Φ_inv (rotAff (θ₀ / Real.sqrt (n : ℝ)) p).2) - Φ_inv p.2))
      atTop (nhds (v1D p.2 + θ₀ * w1D_y p)) := by
    refine (hT2.add hslope2).congr fun n => ?_
    ring
  have hfn_lim : Tendsto (fun n : ℕ => fn n (Ψ_inv p)) atTop
      (nhds (((v1D p.1 + θ₀ * w1D_x p) ^ 2 + (v1D p.2 + θ₀ * w1D_y p) ^ 2) ^ 2)) := by
    refine (((hsum1.pow 2).add (hsum2.pow 2)).pow 2).congr fun n => ?_
    exact (fn_Ψ_inv_eq hp).symm
  have hf0n_lim : Tendsto (fun n : ℕ => f0n n (Ψ_inv p)) atTop
      (nhds (((v1D p.1) ^ 2 + (v1D p.2) ^ 2) ^ 2)) := by
    refine (((hT01.pow 2).add (hT02.pow 2)).pow 2).congr fun n => ?_
    exact (f0n_toVec2 n (Φ_inv p.1, Φ_inv p.2)).symm
  exact hfn_lim.sub hf0n_lim

lemma volume_diskSet_lt_top : volume diskSet < ⊤ := by
  refine lt_of_le_of_lt (measure_mono diskSet_subset_Icc) ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Convergence of the disk perturbation `B_n → JDisk θ₀ - JDisk 0`. -/
lemma tendsto_Bn :
    Tendsto (fun n : ℕ => ∫ p in diskSet, (fn n (Ψ_inv p) - f0n n (Ψ_inv p)))
      atTop (nhds (JDisk θ₀ - JDisk 0)) := by
  have hJ_sub : JDisk θ₀ - JDisk 0 =
      ∫ p in diskSet, (((v1D p.1 + θ₀ * w1D_x p) ^ 2 + (v1D p.2 + θ₀ * w1D_y p) ^ 2) ^ 2 -
        ((v1D p.1) ^ 2 + (v1D p.2) ^ 2) ^ 2) := by
    have hcθ : ContinuousOn (fun p : ℝ × ℝ =>
        ((v1D p.1 + θ₀ * w1D_x p) ^ 2 + (v1D p.2 + θ₀ * w1D_y p) ^ 2) ^ 2) diskSet :=
      (((continuousOn_v1D_fst.add (continuousOn_const.mul continuousOn_w1D_x)).pow 2).add
        ((continuousOn_v1D_snd.add (continuousOn_const.mul continuousOn_w1D_y)).pow 2)).pow 2
    have hc0 : ContinuousOn (fun p : ℝ × ℝ => ((v1D p.1) ^ 2 + (v1D p.2) ^ 2) ^ 2) diskSet :=
      ((continuousOn_v1D_fst.pow 2).add (continuousOn_v1D_snd.pow 2)).pow 2
    rw [JDisk, JDisk]
    have h0_eq : (fun p : ℝ × ℝ => ((v1D p.1 + 0 * w1D_x p) ^ 2 + (v1D p.2 + 0 * w1D_y p) ^ 2) ^ 2) =
        fun p => ((v1D p.1) ^ 2 + (v1D p.2) ^ 2) ^ 2 := by ext p; ring
    rw [h0_eq, ← integral_sub (hcθ.integrableOn_compact isCompact_diskSet)
      (hc0.integrableOn_compact isCompact_diskSet)]
  rw [hJ_sub]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => CDisk)
    (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (((measurable_fn n hn).comp measurable_Ψ_inv).sub
        ((measurable_f0n n hn).comp measurable_Ψ_inv)).aestronglyMeasurable)
    (by
      filter_upwards [fn_sub_f0n_bound_diskSet] with n hbd
      filter_upwards [ae_restrict_mem measurableSet_diskSet] with p hp
      exact hbd p hp)
    (integrableOn_const volume_diskSet_lt_top.ne)
    (by
      filter_upwards [ae_restrict_mem measurableSet_diskSet] with p hp
      exact fn_sub_f0n_tendsto_pt hp)

/-- Decomposition `∫ fn n dγ = (∫ f0n n dγ) + ∫ p in diskSet, (fn n (Ψ_inv p) - f0n n (Ψ_inv p))`. -/
lemma integrable_and_split_fn :
    ∀ᶠ n : ℕ in atTop,
      Integrable (fn n) (stdGaussian (Vec 2)) ∧
      (∫ z : Vec 2, fn n z ∂(stdGaussian (Vec 2))) =
        (∫ z : Vec 2, f0n n z ∂(stdGaussian (Vec 2))) +
        ∫ p in diskSet, (fn n (Ψ_inv p) - f0n n (Ψ_inv p)) := by
  let K : Set (Vec 2) := Ψ ⁻¹' diskSet
  have hK_meas : MeasurableSet K := measurableSet_diskSet.preimage measurable_Ψ
  filter_upwards [integrable_f0n_eventually, fn_sub_f0n_bound_diskSet, eventually_ge_atTop 1]
    with n hf0n hbd hn
  have hdiff_zero : ∀ z : Vec 2, z ∉ K → fn n z = f0n n z := by
    intro z hz
    have hnot : Ψ z ∉ diskSet := hz
    have hrot : rotD (θ₀ / Real.sqrt (n : ℝ)) (Ψ z) = Ψ z := by
      simp [rotD, hnot]
    have hS : Sn n z = z := by simp [Sn, S, hrot, Ψ_inv_Ψ]
    simp [fn, f0n, Gn, hS]
  have hfn_eq : fn n = fun z => f0n n z + K.indicator (fun z => fn n z - f0n n z) z := by
    ext z
    by_cases hz : z ∈ K
    · simp [Set.indicator_of_mem hz]
    · simp [Set.indicator_of_notMem hz, hdiff_zero z hz]
  have hind_comp : ∀ p : ℝ × ℝ, p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 →
      K.indicator (fun z => fn n z - f0n n z) (Ψ_inv p) =
      diskSet.indicator (fun p => fn n (Ψ_inv p) - f0n n (Ψ_inv p)) p := by
    intro p hp
    have hΨ : Ψ (Ψ_inv p) = p := Ψ_Ψ_inv hp
    by_cases hpd : p ∈ diskSet
    · have hK : Ψ_inv p ∈ K := by simp [K, hΨ, hpd]
      simp [Set.indicator_of_mem hK, Set.indicator_of_mem hpd]
    · have hK : Ψ_inv p ∉ K := by simp [K, hΨ, hpd]
      simp [Set.indicator_of_notMem hK, Set.indicator_of_notMem hpd]
  have hu_eq : uMeas.prod uMeas = volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
    rw [uMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hint_disk : IntegrableOn (fun p : ℝ × ℝ => fn n (Ψ_inv p) - f0n n (Ψ_inv p)) diskSet := by
    refine (integrableOn_const volume_diskSet_lt_top.ne : IntegrableOn (fun _ : ℝ × ℝ => CDisk) diskSet).mono'
      ((((measurable_fn n hn).comp measurable_Ψ_inv).sub
        ((measurable_f0n n hn).comp measurable_Ψ_inv)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_diskSet] with p hp
    exact hbd p hp
  have hint_ind_u : Integrable (fun p : ℝ × ℝ => K.indicator (fun z => fn n z - f0n n z) (Ψ_inv p))
      (uMeas.prod uMeas) := by
    rw [hu_eq]
    have hint_disk_sq : Integrable (diskSet.indicator (fun p : ℝ × ℝ => fn n (Ψ_inv p) - f0n n (Ψ_inv p)))
        (volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) :=
      ((integrable_indicator_iff measurableSet_diskSet).mpr hint_disk).integrableOn
    refine hint_disk_sq.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    exact (hind_comp p hp).symm
  have hmeas_ind : Measurable (K.indicator fun z : Vec 2 => fn n z - f0n n z) :=
    ((measurable_fn n hn).sub (measurable_f0n n hn)).indicator hK_meas
  have hint_ind_γ : Integrable (K.indicator (fun z => fn n z - f0n n z)) (stdGaussian (Vec 2)) := by
    rw [← map_Ψ_inv_uMeas]
    exact (integrable_map_measure hmeas_ind.aestronglyMeasurable
      measurable_Ψ_inv.aemeasurable).mpr hint_ind_u
  have hint_fn : Integrable (fn n) (stdGaussian (Vec 2)) := by
    rw [hfn_eq]; exact hf0n.add hint_ind_γ
  refine ⟨hint_fn, ?_⟩
  conv_lhs => rw [hfn_eq]
  rw [integral_add hf0n hint_ind_γ]
  congr 1
  rw [← map_Ψ_inv_uMeas, integral_map measurable_Ψ_inv.aemeasurable
    hmeas_ind.aestronglyMeasurable, hu_eq]
  have hcongr : (∫ p : ℝ × ℝ, K.indicator (fun z => fn n z - f0n n z) (Ψ_inv p)
        ∂(volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1))) =
      ∫ p : ℝ × ℝ, diskSet.indicator (fun p => fn n (Ψ_inv p) - f0n n (Ψ_inv p)) p
        ∂(volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    exact hind_comp p hp
  rw [hcongr, integral_indicator measurableSet_diskSet, Measure.restrict_restrict measurableSet_diskSet,
    Set.inter_eq_left.mpr diskSet_subset_unitSquare]

/-- Upper bound `(√n * wasserstein 4 (normalizedSum μ2 n) γ) ^ 4 ≤ ∫ fn n dγ`. -/
lemma wasserstein_upper_pow4 :
    ∀ᶠ n : ℕ in atTop,
      (Real.sqrt (n : ℝ) * wasserstein 4 (normalizedSum μ2 n) (stdGaussian (Vec 2))) ^ 4 ≤
        ∫ z : Vec 2, fn n z ∂(stdGaussian (Vec 2)) := by
  filter_upwards [integrable_and_split_fn, eventually_ge_atTop 1] with n ⟨hfn_int, _⟩ hn
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hgn_int : Integrable (fun z : Vec 2 => ‖Gn n z - z‖ ^ 4) (stdGaussian (Vec 2)) := by
    have heq : (fun z : Vec 2 => ‖Gn n z - z‖ ^ 4) =
        fun z => (Real.sqrt (n : ℝ))⁻¹ ^ 4 * fn n z := by
      ext z
      simp only [fn, norm_smul, Real.norm_of_nonneg hsn.le, mul_pow]
      field_simp [ne_of_gt hsn]
    rw [heq]; exact hfn_int.const_mul _
  have heLp_eq : eLpNorm (fun z : Vec 2 × Vec 2 => z.1 - z.2) (ENNReal.ofReal 4) (πn n) =
      ENNReal.ofReal ((∫ z : Vec 2, ‖Gn n z - z‖ ^ 4 ∂(stdGaussian (Vec 2))) ^ (1 / 4 : ℝ)) := by
    have h4 : ENNReal.ofReal (4 : ℝ) = (4 : ℝ≥0∞) := by norm_num
    rw [h4, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    unfold πn
    have hm_pair : Measurable (fun z : Vec 2 => (Gn n z, z)) := (measurable_Gn n hn).prodMk measurable_id
    rw [lintegral_map (by
      have hm : Measurable (fun p : Vec 2 × Vec 2 => ‖p.1 - p.2‖ₑ ^ (4 : ℝ)) :=
        ((measurable_fst.sub measurable_snd).enorm).pow_const (4 : ℝ)
      exact hm) hm_pair]
    have hlin : (∫⁻ z : Vec 2, ‖Gn n z - z‖ₑ ^ (4 : ℝ) ∂(stdGaussian (Vec 2))) =
        ENNReal.ofReal (∫ z : Vec 2, ‖Gn n z - z‖ ^ 4 ∂(stdGaussian (Vec 2))) := by
      rw [ofReal_integral_eq_lintegral_ofReal hgn_int (ae_of_all _ fun _ => by positivity)]
      refine lintegral_congr fun z => ?_
      rw [← ofReal_norm, show (4 : ℝ) = (4 : ℕ) by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (norm_nonneg _) 4]
    rw [hlin, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num)]
  have hmem : eLpNorm (fun z : Vec 2 × Vec 2 => z.1 - z.2) (ENNReal.ofReal 4) (πn n) ∈
      {a : ℝ≥0∞ | ∃ γπ : Measure (Vec 2 × Vec 2),
        Measure.map Prod.fst γπ = normalizedSum μ2 n ∧
        Measure.map Prod.snd γπ = stdGaussian (Vec 2) ∧
        a = eLpNorm (fun z : Vec 2 × Vec 2 => z.1 - z.2) (ENNReal.ofReal 4) γπ} :=
    ⟨πn n, map_fst_πn n hn, map_snd_πn n hn, rfl⟩
  have hW_le : wasserstein 4 (normalizedSum μ2 n) (stdGaussian (Vec 2)) ≤
      (∫ z : Vec 2, ‖Gn n z - z‖ ^ 4 ∂(stdGaussian (Vec 2))) ^ (1 / 4 : ℝ) := by
    unfold wasserstein
    have hsInf_le : sInf {a : ℝ≥0∞ | ∃ γπ : Measure (Vec 2 × Vec 2),
        Measure.map Prod.fst γπ = normalizedSum μ2 n ∧
        Measure.map Prod.snd γπ = stdGaussian (Vec 2) ∧
        a = eLpNorm (fun z : Vec 2 × Vec 2 => z.1 - z.2) (ENNReal.ofReal 4) γπ} ≤
        ENNReal.ofReal ((∫ z : Vec 2, ‖Gn n z - z‖ ^ 4 ∂(stdGaussian (Vec 2))) ^ (1 / 4 : ℝ)) := by
      rw [← heLp_eq]; exact sInf_le hmem
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsInf_le).trans_eq
      (ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _))
  have hW_nn : 0 ≤ wasserstein 4 (normalizedSum μ2 n) (stdGaussian (Vec 2)) := ENNReal.toReal_nonneg
  have hint_nn : 0 ≤ ∫ z : Vec 2, ‖Gn n z - z‖ ^ 4 ∂(stdGaussian (Vec 2)) :=
    integral_nonneg fun _ => by positivity
  calc (Real.sqrt (n : ℝ) * wasserstein 4 (normalizedSum μ2 n) (stdGaussian (Vec 2))) ^ 4
      ≤ (Real.sqrt (n : ℝ) *
          (∫ z : Vec 2, ‖Gn n z - z‖ ^ 4 ∂(stdGaussian (Vec 2))) ^ (1 / 4 : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (mul_nonneg hsn.le hW_nn) (mul_le_mul_of_nonneg_left hW_le hsn.le) 4
    _ = (Real.sqrt (n : ℝ)) ^ 4 *
          (((∫ z : Vec 2, ‖Gn n z - z‖ ^ 4 ∂(stdGaussian (Vec 2))) ^ (1 / 4 : ℝ)) ^ 4) := mul_pow _ _ 4
    _ = (Real.sqrt (n : ℝ)) ^ 4 * ∫ z : Vec 2, ‖Gn n z - z‖ ^ 4 ∂(stdGaussian (Vec 2)) := by
        congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hint_nn]; norm_num
    _ = ∫ z : Vec 2, fn n z ∂(stdGaussian (Vec 2)) := by
        rw [← integral_const_mul]
        congr 1; ext z
        simp only [fn, norm_smul, Real.norm_of_nonneg hsn.le, mul_pow]

/-- Main refutation of `OMA.S_arxiv_2305_14248.main` at `d = 2, p = 4, μ = μ2`. -/
lemma disproof_main : ¬ (type_of% @OMA.S_arxiv_2305_14248.main) := by
  intro hmain
  have hlim := hmain 2 4 (by norm_num) (by norm_num) μ2
    memLp_μ2_six integral_μ2_zero cov_μ2 exists_ac_component_μ2 exists_thirdMoment_ne_zero
  have hlim4 : Tendsto (fun n : ℕ =>
      (Real.sqrt (n : ℝ) * wasserstein 4 (normalizedSum μ2 n) (stdGaussian (Vec 2))) ^ 4)
      atTop (nhds L4) := by
    rw [← eLpNorm_correction_div_six_pow4]
    exact hlim.pow 4
  have hupper_lim : Tendsto (fun n : ℕ => ∫ z : Vec 2, fn n z ∂(stdGaussian (Vec 2)))
      atTop (nhds (L4 + (JDisk θ₀ - JDisk 0))) := by
    refine (tendsto_An.add tendsto_Bn).congr' ?_
    filter_upwards [integrable_and_split_fn] with n ⟨_, hsplit⟩
    exact hsplit.symm
  have hineq : L4 ≤ L4 + (JDisk θ₀ - JDisk 0) :=
    le_of_tendsto_of_tendsto hlim4 hupper_lim wasserstein_upper_pow4
  linarith [JDisk_θ₀_lt]

end OMA.P_arxiv_2305_14248

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2305_14248.main) :=
  OMA.P_arxiv_2305_14248.disproof_main

