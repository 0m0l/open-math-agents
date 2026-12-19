import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1
import Mathlib






open Filter MeasureTheory Set
open scoped ENNReal Topology


















open MeasureTheory
open scoped ENNReal NNReal FourierTransform

namespace AbsorptionCutoff

namespace Renewal

variable {M : Type*} [AddMonoid M] [MeasurableSpace M]


noncomputable def convPow (μ : Measure M) : ℕ → Measure M
  | 0 => Measure.dirac 0
  | n + 1 => convPow μ n ∗ μ

@[simp]
lemma convPow_zero (μ : Measure M) : convPow μ 0 = Measure.dirac 0 := rfl

lemma convPow_succ (μ : Measure M) (n : ℕ) : convPow μ (n + 1) = convPow μ n ∗ μ := rfl

instance instSFiniteConvPow (μ : Measure M) [SFinite μ] (n : ℕ) : SFinite (convPow μ n) := by
  induction n with
  | zero => rw [convPow_zero]; infer_instance
  | succ n ih => rw [convPow_succ]; exact Measure.sfinite_conv_of_sfinite _ _

instance instIsProbabilityMeasureConvPow [MeasurableAdd₂ M] (μ : Measure M)
    [IsProbabilityMeasure μ] (n : ℕ) : IsProbabilityMeasure (convPow μ n) := by
  induction n with
  | zero => rw [convPow_zero]; infer_instance
  | succ n ih => rw [convPow_succ]; exact Measure.probabilitymeasure_of_probabilitymeasures_conv _ _

@[simp]
lemma convPow_one [MeasurableAdd₂ M] (μ : Measure M) [SFinite μ] : convPow μ 1 = μ := by
  rw [convPow_succ, convPow_zero, Measure.dirac_zero_conv]


noncomputable def renewalMeasure (μ : Measure M) : Measure M := Measure.sum (convPow μ)

lemma renewalMeasure_apply (μ : Measure M) {s : Set M} (hs : MeasurableSet s) :
    renewalMeasure μ s = ∑' n, convPow μ n s := Measure.sum_apply _ hs


lemma lintegral_renewalMeasure (μ : Measure M) (f : M → ℝ≥0∞) :
    ∫⁻ x, f x ∂(renewalMeasure μ) = ∑' n, ∫⁻ x, f x ∂(convPow μ n) :=
  lintegral_sum_measure _ _


noncomputable def abelRenewalMeasure (r : ℝ≥0∞) (μ : Measure M) : Measure M :=
  Measure.sum fun n => r ^ n • convPow μ n


lemma abelRenewalMeasure_apply (r : ℝ≥0∞) (μ : Measure M) {s : Set M} (hs : MeasurableSet s) :
    abelRenewalMeasure r μ s = ∑' n, r ^ n * convPow μ n s := by
  rw [abelRenewalMeasure, Measure.sum_apply _ hs]
  exact tsum_congr fun n => by rw [Measure.smul_apply, smul_eq_mul]

@[simp]
lemma abelRenewalMeasure_one (μ : Measure M) : abelRenewalMeasure 1 μ = renewalMeasure μ := by
  simp [abelRenewalMeasure, renewalMeasure]


@[simp]
lemma abelRenewalMeasure_univ [MeasurableAdd₂ M] (r : ℝ≥0∞) (μ : Measure M)
    [IsProbabilityMeasure μ] : abelRenewalMeasure r μ Set.univ = (1 - r)⁻¹ := by
  rw [abelRenewalMeasure_apply _ _ MeasurableSet.univ]
  simp [ENNReal.tsum_geometric]


noncomputable def expTransform (θ : ℝ) (μ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (Real.exp (-(θ * z))) ∂μ

lemma expTransform_def (θ : ℝ) (μ : Measure ℝ) :
    expTransform θ μ = ∫⁻ z, ENNReal.ofReal (Real.exp (-(θ * z))) ∂μ := rfl

@[simp]
lemma expTransform_dirac_zero (θ : ℝ) : expTransform θ (Measure.dirac 0) = 1 := by
  rw [expTransform_def, lintegral_dirac' _ (by fun_prop)]
  simp


lemma expTransform_conv (θ : ℝ) (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] :
    expTransform θ (ν ∗ μ) = expTransform θ ν * expTransform θ μ := by
  rw [expTransform_def, Measure.lintegral_conv (by fun_prop)]
  have key : ∀ x y : ℝ, ENNReal.ofReal (Real.exp (-(θ * (x + y))))
      = ENNReal.ofReal (Real.exp (-(θ * x))) * ENNReal.ofReal (Real.exp (-(θ * y))) := by
    intro x y
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    ring_nf
  have inner : ∀ x : ℝ, ∫⁻ y, ENNReal.ofReal (Real.exp (-(θ * (x + y)))) ∂μ
      = ENNReal.ofReal (Real.exp (-(θ * x))) * expTransform θ μ := by
    intro x
    simp_rw [key x]
    exact lintegral_const_mul _ (by fun_prop)
  simp_rw [inner]
  exact lintegral_mul_const _ (by fun_prop)


lemma expTransform_convPow (θ : ℝ) (μ : Measure ℝ) [SFinite μ] (n : ℕ) :
    expTransform θ (convPow μ n) = expTransform θ μ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [convPow_succ, expTransform_conv, ih, pow_succ]


lemma measure_le_expTransform {θ b : ℝ} (hθ : 0 < θ) (ν : Measure ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) (hsb : s ⊆ Set.Iic b) :
    ν s ≤ ENNReal.ofReal (Real.exp (θ * b)) * expTransform θ ν := by
  calc ν s = ∫⁻ _x in s, 1 ∂ν := by simp
    _ ≤ ∫⁻ x in s, ENNReal.ofReal (Real.exp (θ * b))
          * ENNReal.ofReal (Real.exp (-(θ * x))) ∂ν := by
        refine lintegral_mono_ae ((ae_restrict_iff' hs).2 (.of_forall fun x hx => ?_))
        have hxb : x ≤ b := hsb hx
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by nlinarith))
    _ ≤ ENNReal.ofReal (Real.exp (θ * b)) * expTransform θ ν := by
        rw [lintegral_const_mul _ (by fun_prop)]
        exact mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)


theorem renewalMeasure_le_of_expTransform {μ : Measure ℝ} [SFinite μ] {θ : ℝ}
    (hθ : 0 < θ) {s : Set ℝ} (hs : MeasurableSet s) {b : ℝ}
    (hsb : s ⊆ Set.Iic b) :
    renewalMeasure μ s ≤ ENNReal.ofReal (Real.exp (θ * b)) * (1 - expTransform θ μ)⁻¹ := by
  have hbound : ∀ n : ℕ, convPow μ n s
      ≤ ENNReal.ofReal (Real.exp (θ * b)) * expTransform θ μ ^ n := fun n => by
    calc convPow μ n s ≤ ENNReal.ofReal (Real.exp (θ * b)) * expTransform θ (convPow μ n) :=
          measure_le_expTransform hθ _ hs hsb
      _ = ENNReal.ofReal (Real.exp (θ * b)) * expTransform θ μ ^ n := by rw [expTransform_convPow]
  rw [renewalMeasure_apply _ hs]
  refine le_trans (ENNReal.tsum_le_tsum hbound) ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]


theorem renewalMeasure_le_ofReal_tsum_integral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {v : ℝ → ℝ} (hv0 : ∀ x, 0 ≤ v x) (hvc : Continuous v) {B : ℝ} (hB : ∀ x, v x ≤ B)
    {I : Set ℝ} (hI : MeasurableSet I) {y c : ℝ} (hc : 0 < c)
    (hvI : ∀ z ∈ I, c ≤ v (y - z))
    (hsum : Summable fun n => ∫ z, v (y - z) ∂(convPow μ n)) :
    renewalMeasure μ I ≤ ENNReal.ofReal ((∑' n, ∫ z, v (y - z) ∂(convPow μ n)) / c) := by
  have hterm : ∀ n : ℕ, (convPow μ n) I
      ≤ ENNReal.ofReal ((∫ z, v (y - z) ∂(convPow μ n)) / c) := by
    intro n
    have hint : Integrable (fun z : ℝ => v (y - z)) (convPow μ n) := by
      refine (integrable_const B).mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
      · exact (hvc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (hv0 _)]
        exact hB _
    have h1 : ∫ z in I, c ∂(convPow μ n) ≤ ∫ z in I, v (y - z) ∂(convPow μ n) :=
      setIntegral_mono_on (integrable_const c).integrableOn hint.integrableOn hI hvI
    have h2 : ∫ z in I, v (y - z) ∂(convPow μ n) ≤ ∫ z, v (y - z) ∂(convPow μ n) :=
      setIntegral_le_integral hint (Filter.Eventually.of_forall fun z => hv0 _)
    rw [setIntegral_const, smul_eq_mul] at h1
    have hle : ((convPow μ n) I).toReal ≤ (∫ z, v (y - z) ∂(convPow μ n)) / c := by
      rw [le_div_iff₀ hc]
      calc ((convPow μ n) I).toReal * c = c * ((convPow μ n) I).toReal := by ring
        _ ≤ ∫ z, v (y - z) ∂(convPow μ n) := by
            rw [Measure.real] at h1
            linarith
    calc (convPow μ n) I = ENNReal.ofReal ((convPow μ n) I).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal ((∫ z, v (y - z) ∂(convPow μ n)) / c) := ENNReal.ofReal_le_ofReal hle
  have hnn : ∀ n : ℕ, 0 ≤ (∫ z, v (y - z) ∂(convPow μ n)) / c :=
    fun n => div_nonneg (integral_nonneg fun z => hv0 _) hc.le
  calc renewalMeasure μ I = ∑' n, (convPow μ n) I := renewalMeasure_apply _ hI
    _ ≤ ∑' n, ENNReal.ofReal ((∫ z, v (y - z) ∂(convPow μ n)) / c) :=
        ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal ((∑' n, ∫ z, v (y - z) ∂(convPow μ n)) / c) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg hnn (hsum.div_const c), tsum_div_const]


def Nonlattice (μ : Measure ℝ) : Prop :=
  ∀ a r : ℝ, μ {x : ℝ | ∃ k : ℤ, x = a + k * r} ≠ 1


theorem charFun_ne_one_of_nonlattice {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Nonlattice μ) {t : ℝ} (ht : t ≠ 0) : charFun μ t ≠ 1 := by
  intro h
  have hint : Integrable (fun x : ℝ => Complex.exp (t * x * Complex.I)) μ := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x => ?_)
    have : ((t : ℂ) * x * Complex.I) = ((t * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hcos : Integrable (fun x : ℝ => Real.cos (t * x)) μ := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x => ?_)
    simpa using Real.abs_cos_le_one (t * x)
  
  have hre : ∫ x, Real.cos (t * x) ∂μ = 1 := by
    have h1 : ∫ x, ((Complex.exp ((t : ℂ) * x * Complex.I)).re) ∂μ = (charFun μ t).re := by
      rw [charFun_apply_real, ← Complex.reCLM_apply,
        ← ContinuousLinearMap.integral_comp_comm _ hint]
      rfl
    have h2 : ∀ x : ℝ, (Complex.exp ((t : ℂ) * x * Complex.I)).re = Real.cos (t * x) := by
      intro x
      have : ((t : ℂ) * x * Complex.I) = ((t * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_ofReal_mul_I_re]
    simp only [h2] at h1
    rw [h1, h]
    simp
  have key : ∫ x, (1 - Real.cos (t * x)) ∂μ = 0 := by
    rw [integral_sub (integrable_const 1) hcos, hre]
    simp
  have hae : ∀ᵐ x ∂μ, Real.cos (t * x) = 1 := by
    have hnn : 0 ≤ᵐ[μ] fun x => 1 - Real.cos (t * x) :=
      Filter.Eventually.of_forall fun x => by simpa using Real.cos_le_one (t * x)
    have := (integral_eq_zero_iff_of_nonneg_ae hnn ((integrable_const 1).sub hcos)).mp key
    filter_upwards [this] with x hx
    simp only [Pi.zero_apply] at hx
    linarith
  
  set S : Set ℝ := {x : ℝ | ∃ k : ℤ, x = 0 + k * (2 * Real.pi / t)} with hS
  have hsub : ∀ᵐ x ∂μ, x ∈ S := by
    filter_upwards [hae] with x hx
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff (t * x)).mp hx
    exact ⟨n, by field_simp; linarith [hn]⟩
  have hcount : S.Countable := by
    have : S = Set.range (fun k : ℤ => (0 : ℝ) + k * (2 * Real.pi / t)) := by
      ext x; simp [hS, eq_comm]
    rw [this]; exact Set.countable_range _
  exact hμ 0 (2 * Real.pi / t)
    ((prob_compl_eq_zero_iff hcount.measurableSet).mp (ae_iff.mp hsub))


theorem exists_pos_le_norm_one_sub_charFun {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Nonlattice μ) {δ : ℝ} (hδ : 0 < δ) (T : ℝ) :
    ∃ c > 0, ∀ t : ℝ, |t| ≤ T → δ ≤ |t| → c ≤ ‖1 - charFun μ t‖ := by
  set K : Set ℝ := Set.Icc (-T) T ∩ {t : ℝ | δ ≤ |t|} with hK
  have hKc : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have hcont : Continuous fun t : ℝ => ‖1 - charFun μ t‖ :=
    (continuous_const.sub continuous_charFun).norm
  rcases K.eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, one_pos, fun t htT htδ => ?_⟩
    exact absurd (show t ∈ K from ⟨abs_le.mp htT, htδ⟩) (by rw [hemp]; exact Set.notMem_empty t)
  · obtain ⟨t₀, ht₀K, ht₀min⟩ := hKc.exists_isMinOn hne hcont.continuousOn
    have ht₀ne : t₀ ≠ 0 := by
      intro h
      have h' := ht₀K.2
      simp only [Set.mem_ofPred_eq, h, abs_zero] at h'
      linarith
    have hpos : 0 < ‖1 - charFun μ t₀‖ := by
      rw [norm_pos_iff, sub_ne_zero]
      exact fun h => charFun_ne_one_of_nonlattice hμ ht₀ne h.symm
    exact ⟨‖1 - charFun μ t₀‖, hpos,
      fun t htT htδ => ht₀min (show t ∈ K from ⟨abs_le.mp htT, htδ⟩)⟩


lemma charFun_convPow (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (t : ℝ) :
    charFun (convPow μ n) t = (charFun μ t) ^ n := by
  induction n with
  | zero => simp [convPow_zero, charFun_dirac]
  | succ n ih => rw [convPow_succ, charFun_conv, ih, pow_succ]




theorem charFun_taylor {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : MemLp id 2 μ) :
    (fun t : ℝ => charFun μ t - (1 + ((∫ x, x ∂μ : ℝ) : ℂ) * t * Complex.I
        - ((∫ x, x ^ 2 ∂μ : ℝ) : ℂ) * t ^ 2 / 2)) =o[nhds 0] fun t : ℝ => t ^ 2 := by
  have h := taylor_isLittleO_univ (f := charFun μ) (x₀ := (0 : ℝ)) (n := 2)
    (contDiff_charFun hint)
  simp only [sub_zero] at h
  refine h.congr' ?_ (Filter.EventuallyEq.refl _ _)
  filter_upwards with t
  rw [taylorWithinEval_charFun_zero hint t]
  simp [Finset.sum_range_succ]
  linear_combination (↑t ^ 2 * ↑(∫ x : ℝ, x ^ 2 ∂μ) * (1 / 2) : ℂ) * Complex.I_sq


theorem exists_norm_one_sub_charFun_add_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : MemLp id 2 μ) :
    ∃ δ > 0, ∃ K ≥ (0 : ℝ), ∀ t : ℝ, |t| ≤ δ →
      ‖1 - charFun μ t + ((∫ x, x ∂μ : ℝ) : ℂ) * t * Complex.I‖ ≤ K * t ^ 2 := by
  set m : ℝ := ∫ x, x ∂μ with hmdef
  set c : ℝ := ∫ x, x ^ 2 ∂μ with hcdef
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp ((charFun_taylor hint).def one_pos)
  refine ⟨ε / 2, by linarith, 1 + |c| / 2, by positivity, fun t ht => ?_⟩
  have hd : dist t 0 < ε := by
    rw [Real.dist_eq, sub_zero]; linarith [abs_nonneg t]
  have hsmall : ‖charFun μ t - (1 + (m : ℂ) * t * Complex.I - (c : ℂ) * t ^ 2 / 2)‖
      ≤ 1 * ‖t ^ 2‖ := hball hd
  have hkey : (1 : ℂ) - charFun μ t + (m : ℂ) * t * Complex.I
      = -(charFun μ t - (1 + (m : ℂ) * t * Complex.I - (c : ℂ) * t ^ 2 / 2))
        + (c : ℂ) * t ^ 2 / 2 := by ring
  rw [hkey]
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_neg]
  have h1 : ‖charFun μ t - (1 + (m : ℂ) * t * Complex.I - (c : ℂ) * t ^ 2 / 2)‖ ≤ t ^ 2 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)] using hsmall
  have h2 : ‖(c : ℂ) * (t : ℂ) ^ 2 / 2‖ = |c| / 2 * t ^ 2 := by
    rw [norm_div, norm_mul]
    simp only [Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
    rw [← Complex.ofReal_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
    ring
  rw [h2]
  linarith


theorem exists_le_norm_one_sub_charFun {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : MemLp id 2 μ) (hm : 0 < ∫ x, x ∂μ) :
    ∃ δ > 0, ∀ t : ℝ, |t| ≤ δ → (∫ x, x ∂μ) / 2 * |t| ≤ ‖1 - charFun μ t‖ := by
  set m : ℝ := ∫ x, x ∂μ with hmdef
  obtain ⟨δ, hδ, K, hK, hbound⟩ := exists_norm_one_sub_charFun_add_le hint
  have hK1 : (0 : ℝ) < K + 1 := by linarith
  refine ⟨min δ (m / (2 * (K + 1))), lt_min hδ (by positivity), fun t ht => ?_⟩
  have ht1 : |t| ≤ δ := le_trans ht (min_le_left _ _)
  have ht2 : |t| ≤ m / (2 * (K + 1)) := le_trans ht (min_le_right _ _)
  have hb := hbound t ht1
  have hmt : ‖(m : ℂ) * (t : ℂ) * Complex.I‖ = m * |t| := by simp [abs_of_pos hm]
  have hB : ‖(m : ℂ) * (t : ℂ) * Complex.I‖
      ≤ ‖(1 : ℂ) - charFun μ t + (m : ℂ) * t * Complex.I‖ + ‖(1 : ℂ) - charFun μ t‖ := by
    calc ‖(m : ℂ) * (t : ℂ) * Complex.I‖
        = ‖((1 : ℂ) - charFun μ t + (m : ℂ) * t * Complex.I) - ((1 : ℂ) - charFun μ t)‖ := by
          congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  rw [hmt] at hB
  have habs : K * t ^ 2 ≤ m / 2 * |t| := by
    have hsq : t ^ 2 = |t| * |t| := by rw [← sq_abs t, sq]
    have hmul := mul_le_mul_of_nonneg_left ht2 hK1.le
    have hval : (K + 1) * (m / (2 * (K + 1))) = m / 2 := by field_simp
    rw [hval] at hmul
    calc K * t ^ 2 ≤ (K + 1) * t ^ 2 := by nlinarith [sq_nonneg t]
      _ = ((K + 1) * |t|) * |t| := by rw [hsq]; ring
      _ ≤ (m / 2) * |t| := mul_le_mul_of_nonneg_right hmul (abs_nonneg t)
  linarith


theorem norm_charFun_lt_one_of_nonlattice {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Nonlattice μ) {t : ℝ} (ht : t ≠ 0) : ‖charFun μ t‖ < 1 := by
  rcases lt_or_eq_of_le (norm_charFun_le_one (μ := μ) t) with h | h
  · exact h
  exfalso
  obtain ⟨θ, hchi⟩ : ∃ θ : ℝ, charFun μ t = Complex.exp ((θ : ℂ) * Complex.I) := by
    refine ⟨Complex.arg (charFun μ t), ?_⟩
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (charFun μ t)]
    rw [h]; simp
  have hint : Integrable (fun x : ℝ => Complex.exp (((t * x - θ : ℝ) : ℂ) * Complex.I)) μ := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have hcos : Integrable (fun x : ℝ => Real.cos (t * x - θ)) μ := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x => ?_)
    simpa using Real.abs_cos_le_one (t * x - θ)
  have hrot : ∫ x, Complex.exp (((t * x - θ : ℝ) : ℂ) * Complex.I) ∂μ = 1 := by
    have hsplit : ∀ x : ℝ, Complex.exp (((t * x - θ : ℝ) : ℂ) * Complex.I)
        = Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp (((t : ℂ)) * x * Complex.I) := by
      intro x
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only [hsplit]
    rw [integral_const_mul, ← charFun_apply_real, hchi, ← Complex.exp_add]
    norm_num
  have hre : ∫ x, Real.cos (t * x - θ) ∂μ = 1 := by
    have h1 : ∫ x, ((Complex.exp (((t * x - θ : ℝ) : ℂ) * Complex.I)).re) ∂μ
        = (∫ x, Complex.exp (((t * x - θ : ℝ) : ℂ) * Complex.I) ∂μ).re := by
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint]
      rfl
    simp only [Complex.exp_ofReal_mul_I_re] at h1
    rw [h1, hrot]
    simp
  have key : ∫ x, (1 - Real.cos (t * x - θ)) ∂μ = 0 := by
    rw [integral_sub (integrable_const 1) hcos, hre]
    simp
  have hae : ∀ᵐ x ∂μ, Real.cos (t * x - θ) = 1 := by
    have hnn : 0 ≤ᵐ[μ] fun x => 1 - Real.cos (t * x - θ) :=
      Filter.Eventually.of_forall fun x => by simpa using Real.cos_le_one (t * x - θ)
    have h2 := (integral_eq_zero_iff_of_nonneg_ae hnn ((integrable_const 1).sub hcos)).mp key
    filter_upwards [h2] with x hx
    simp only [Pi.zero_apply] at hx
    linarith
  have hcount : {x : ℝ | ∃ k : ℤ, x = θ / t + k * (2 * Real.pi / t)}.Countable := by
    have hrange : {x : ℝ | ∃ k : ℤ, x = θ / t + k * (2 * Real.pi / t)}
        = Set.range (fun k : ℤ => θ / t + k * (2 * Real.pi / t)) := by
      ext x; simp [eq_comm]
    rw [hrange]; exact Set.countable_range _
  have hsub : ∀ᵐ x ∂μ, x ∈ {x : ℝ | ∃ k : ℤ, x = θ / t + k * (2 * Real.pi / t)} := by
    filter_upwards [hae] with x hx
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff (t * x - θ)).mp hx
    exact ⟨n, by field_simp; linarith [hn]⟩
  exact hμ (θ / t) (2 * Real.pi / t)
    ((prob_compl_eq_zero_iff hcount.measurableSet).mp (ae_iff.mp hsub))


theorem exists_norm_fourier_le_norm_one_sub_charFun {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Nonlattice μ) (hint : MemLp id 2 μ) (hm : 0 < ∫ x, x ∂μ) {w : ℝ → ℂ} {T L : ℝ}
    (hL0 : 0 ≤ L) (hT : ∀ t : ℝ, T < |t| → 𝓕 w t = 0) (hL : ∀ t : ℝ, ‖𝓕 w t‖ ≤ L * |t|) :
    ∃ C ≥ (0 : ℝ), ∀ t : ℝ, ‖𝓕 w t‖ ≤ C * ‖1 - charFun μ (-(2 * Real.pi * t))‖ := by
  set m : ℝ := ∫ x, x ∂μ with hmdef
  obtain ⟨δ, hδ, hnear⟩ := exists_le_norm_one_sub_charFun hint hm
  obtain ⟨c, hc, hann⟩ := exists_pos_le_norm_one_sub_charFun hμ hδ (2 * Real.pi * T)
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  refine ⟨max (2 * L / (Real.pi * m)) (L * T / c), le_max_of_le_left (by positivity), fun t => ?_⟩
  have habs : |(-(2 * Real.pi * t))| = 2 * Real.pi * |t| := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hπ]
  rcases le_or_gt (2 * Real.pi * |t|) δ with hsmall | hbig
  · 
    have h1 : m / 2 * (2 * Real.pi * |t|) ≤ ‖1 - charFun μ (-(2 * Real.pi * t))‖ := by
      have h := hnear (-(2 * Real.pi * t)) (by rw [habs]; exact hsmall)
      rwa [habs] at h
    have hval : (2 * L / (Real.pi * m)) * (m / 2 * (2 * Real.pi * |t|)) = 2 * L * |t| := by
      field_simp
    calc ‖𝓕 w t‖ ≤ L * |t| := hL t
      _ ≤ (2 * L / (Real.pi * m)) * (m / 2 * (2 * Real.pi * |t|)) := by
          rw [hval]; nlinarith [abs_nonneg t]
      _ ≤ max (2 * L / (Real.pi * m)) (L * T / c) * (m / 2 * (2 * Real.pi * |t|)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max (2 * L / (Real.pi * m)) (L * T / c)
            * ‖1 - charFun μ (-(2 * Real.pi * t))‖ :=
          mul_le_mul_of_nonneg_left h1 (le_max_of_le_left (by positivity))
  · rcases le_or_gt |t| T with hin | hout
    · 
      have h1 : c ≤ ‖1 - charFun μ (-(2 * Real.pi * t))‖ := by
        refine hann (-(2 * Real.pi * t)) ?_ ?_
        · rw [habs]; exact mul_le_mul_of_nonneg_left hin (by positivity)
        · rw [habs]; exact hbig.le
      calc ‖𝓕 w t‖ ≤ L * T := le_trans (hL t) (mul_le_mul_of_nonneg_left hin hL0)
        _ = (L * T / c) * c := by field_simp
        _ ≤ max (2 * L / (Real.pi * m)) (L * T / c) * c :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hc.le
        _ ≤ max (2 * L / (Real.pi * m)) (L * T / c)
              * ‖1 - charFun μ (-(2 * Real.pi * t))‖ :=
            mul_le_mul_of_nonneg_left h1 (le_max_of_le_left (by positivity))
    · 
      rw [hT t hout, norm_zero]
      positivity




theorem integral_comp_sub_eq_integral_charFun {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {w : ℝ → ℂ} (hwc : Continuous w) (hw : Integrable w) (hFw : Integrable (𝓕 w)) (y : ℝ) :
    ∫ z, w (y - z) ∂ν
      = ∫ t : ℝ, 𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I)
          * charFun ν (-(2 * Real.pi * t)) := by
  have hinv : ∀ x : ℝ,
      w x = ∫ t : ℝ, Complex.exp ((2 * Real.pi * (t * x) : ℝ) * Complex.I) • 𝓕 w t := by
    intro x
    conv_lhs => rw [← congrFun (hwc.fourierInv_fourier_eq hw hFw) x]
    rw [Real.fourierInv_eq']
    simp only [Real.inner_apply]
  have hprod : Integrable (Function.uncurry
      (fun (z : ℝ) (t : ℝ) =>
        Complex.exp ((2 * Real.pi * (t * (y - z)) : ℝ) * Complex.I) • 𝓕 w t))
      (ν.prod volume) := by
    have hsnd : Integrable (fun p : ℝ × ℝ => 𝓕 w p.2) (ν.prod volume) := hFw.comp_snd ν
    refine (hsnd.norm).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · exact ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).mul
        hsnd.aestronglyMeasurable
    · obtain ⟨z, t⟩ := p
      change ‖Complex.exp ((2 * Real.pi * (t * (y - z)) : ℝ) * Complex.I) * 𝓕 w t‖ ≤ ‖𝓕 w t‖
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  calc ∫ z, w (y - z) ∂ν
      = ∫ z, ∫ t : ℝ,
          Complex.exp ((2 * Real.pi * (t * (y - z)) : ℝ) * Complex.I) • 𝓕 w t ∂volume ∂ν :=
        integral_congr_ae (Filter.Eventually.of_forall fun z => hinv (y - z))
    _ = ∫ t : ℝ, ∫ z, Complex.exp ((2 * Real.pi * (t * (y - z)) : ℝ) * Complex.I) • 𝓕 w t ∂ν :=
        integral_integral_swap hprod
    _ = ∫ t : ℝ, 𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I)
          * charFun ν (-(2 * Real.pi * t)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        simp only [charFun_apply_real, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        
        beta_reduce
        rw [smul_eq_mul, mul_assoc (𝓕 w t), ← Complex.exp_add, mul_comm]
        congr 1
        push_cast
        ring_nf


lemma integrable_fourier_mul_charFun_pow {μ : Measure ℝ} [IsProbabilityMeasure μ] {w : ℝ → ℂ}
    (hw : Integrable w) (hFw : Integrable (𝓕 w)) (n : ℕ) (y : ℝ) :
    Integrable (fun t : ℝ => 𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I)
        * (charFun μ (-(2 * Real.pi * t))) ^ n) := by
  have hFwc : Continuous (𝓕 w) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hw
  refine hFw.norm.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
  · exact ((hFwc.mul (Complex.continuous_exp.comp (by fun_prop))).mul
      ((continuous_charFun.comp (by fun_prop)).pow n)).aestronglyMeasurable
  · rw [norm_mul, norm_mul, norm_pow]
    have h1 : ‖Complex.exp ((2 : ℂ) * Real.pi * t * y * Complex.I)‖ = 1 := by
      have hcast : ((2 : ℂ) * Real.pi * t * y * Complex.I)
          = ((2 * Real.pi * t * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hcast, Complex.norm_exp_ofReal_mul_I]
    rw [h1, mul_one]
    have h2 : ‖charFun μ (-(2 * Real.pi * t))‖ ^ n ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _)
    calc ‖𝓕 w t‖ * ‖charFun μ (-(2 * Real.pi * t))‖ ^ n ≤ ‖𝓕 w t‖ * 1 :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = ‖𝓕 w t‖ := mul_one _


theorem sum_integral_comp_sub_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] {w : ℝ → ℂ}
    (hwc : Continuous w) (hw : Integrable w) (hFw : Integrable (𝓕 w)) (N : ℕ) (y : ℝ) :
    ∑ n ∈ Finset.range N, ∫ z, w (y - z) ∂(convPow μ n)
      = ∫ t : ℝ, 𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I)
          * ∑ n ∈ Finset.range N, (charFun μ (-(2 * Real.pi * t))) ^ n := by
  have hterm : ∀ n ∈ Finset.range N, ∫ z, w (y - z) ∂(convPow μ n)
      = ∫ t : ℝ, 𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I)
          * (charFun μ (-(2 * Real.pi * t))) ^ n := by
    intro n _
    rw [integral_comp_sub_eq_integral_charFun hwc hw hFw y]
    simp only [charFun_convPow]
  rw [Finset.sum_congr rfl hterm,
    ← integral_finsetSum _ (fun n _ => integrable_fourier_mul_charFun_pow hw hFw n y)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  beta_reduce
  rw [Finset.mul_sum]


theorem tendsto_sum_integral_comp_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Nonlattice μ) (hint : MemLp id 2 μ) (hm : 0 < ∫ x, x ∂μ) {w : ℝ → ℂ} {T L : ℝ}
    (hwc : Continuous w) (hw : Integrable w) (hFw : Integrable (𝓕 w)) (hL0 : 0 ≤ L)
    (hT : ∀ t : ℝ, T < |t| → 𝓕 w t = 0) (hL : ∀ t : ℝ, ‖𝓕 w t‖ ≤ L * |t|) (y : ℝ) :
    Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ∫ z, w (y - z) ∂(convPow μ n))
      Filter.atTop
      (nhds (∫ t : ℝ, 𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I)
        * (1 - charFun μ (-(2 * Real.pi * t)))⁻¹)) := by
  obtain ⟨C, hC0, hCb⟩ := exists_norm_fourier_le_norm_one_sub_charFun hμ hint hm hL0 hT hL
  have hFwc : Continuous (𝓕 w) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hw
  have hexp : ∀ t : ℝ, ‖Complex.exp ((2 : ℂ) * Real.pi * t * y * Complex.I)‖ = 1 := by
    intro t
    have hcast : ((2 : ℂ) * Real.pi * t * y * Complex.I)
        = ((2 * Real.pi * t * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hcast, Complex.norm_exp_ofReal_mul_I]
  simp only [sum_integral_comp_sub_eq hwc hw hFw]
  refine tendsto_integral_of_dominated_convergence
    ((Set.Icc (-T) T).indicator (fun _ => 2 * C)) (fun N => ?_) ?_ (fun N => ?_) ?_
  · exact ((hFwc.mul (Complex.continuous_exp.comp (by fun_prop))).mul
      (continuous_finsetSum _ fun n _ =>
        (continuous_charFun.comp (by fun_prop)).pow n)).aestronglyMeasurable
  · exact IntegrableOn.integrable_indicator
      (integrableOn_const measure_Icc_lt_top.ne (by finiteness)) measurableSet_Icc
  · refine Filter.Eventually.of_forall fun t => ?_
    
    have hbound : ‖𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I)
        * ∑ n ∈ Finset.range N, (charFun μ (-(2 * Real.pi * t))) ^ n‖ ≤ 2 * C := by
      set χ : ℂ := charFun μ (-(2 * Real.pi * t)) with hχ
      rw [norm_mul, norm_mul, hexp t, mul_one]
      by_cases h1 : χ = 1
      · have hz : ‖𝓕 w t‖ ≤ C * ‖1 - χ‖ := hCb t
        rw [h1, sub_self, norm_zero, mul_zero] at hz
        have h0 : ‖𝓕 w t‖ = 0 := le_antisymm hz (norm_nonneg _)
        rw [h0, zero_mul]
        positivity
      · have hd0 : 0 < ‖1 - χ‖ := by
          rw [norm_pos_iff]
          exact fun h => h1 (by linear_combination -h)
        have hnum : ‖χ ^ N - 1‖ ≤ 2 :=
          calc ‖χ ^ N - 1‖ ≤ ‖χ ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := by
                gcongr
                · rw [norm_pow]
                  exact pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _)
                · simp
            _ = 2 := by norm_num
        rw [geom_sum_eq h1, norm_div, norm_sub_rev χ 1]
        calc ‖𝓕 w t‖ * (‖χ ^ N - 1‖ / ‖1 - χ‖)
            ≤ (C * ‖1 - χ‖) * (2 / ‖1 - χ‖) :=
              mul_le_mul (hCb t) (by gcongr) (by positivity) (by positivity)
          _ = 2 * C := by field_simp
    by_cases hin : t ∈ Set.Icc (-T) T
    · rw [Set.indicator_of_mem hin]
      exact hbound
    · have hout : T < |t| := lt_of_not_ge fun h => hin (Set.mem_Icc.2 (abs_le.1 h))
      rw [Set.indicator_of_notMem hin, hT t hout]
      simp
  · have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
    filter_upwards [h0] with t ht
    have hne : -(2 * Real.pi * t) ≠ 0 := by
      simp [ht, Real.pi_ne_zero]
    exact ((hasSum_geometric_of_norm_lt_one
      (norm_charFun_lt_one_of_nonlattice hμ hne)).tendsto_sum_nat).const_mul _


theorem tendsto_integral_fourier_resolvent (μ : Measure ℝ) [IsProbabilityMeasure μ] (w : ℝ → ℂ) :
    Filter.Tendsto (fun y : ℝ => ∫ t : ℝ, 𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I)
        * (1 - charFun μ (-(2 * Real.pi * t)))⁻¹)
      (Filter.cocompact ℝ) (nhds 0) := by
  have hrw : ∀ y : ℝ, (∫ t : ℝ, 𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I)
      * (1 - charFun μ (-(2 * Real.pi * t)))⁻¹)
      = 𝓕 (fun t : ℝ => 𝓕 w t * (1 - charFun μ (-(2 * Real.pi * t)))⁻¹) (-y) := by
    intro y
    rw [Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [Real.inner_apply, smul_eq_mul]
    have hce : Complex.exp (((-2 * Real.pi * (t * -y) : ℝ) : ℂ) * Complex.I)
        = Complex.exp (2 * Real.pi * t * y * Complex.I) := by
      congr 1; push_cast; ring
    rw [hce]; ring
  have hneg : Filter.Tendsto (fun y : ℝ => -y) (Filter.cocompact ℝ) (Filter.cocompact ℝ) := by
    rw [cocompact_eq_atBot_atTop]
    exact Filter.tendsto_sup.2 ⟨Filter.tendsto_neg_atBot_atTop.mono_right le_sup_right,
      Filter.tendsto_neg_atTop_atBot.mono_right le_sup_left⟩
  simp only [hrw]
  exact (Real.zero_at_infty_fourier _).comp hneg


theorem tendsto_zero_of_tendsto_sum_integral_comp_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Nonlattice μ) (hint : MemLp id 2 μ) (hm : 0 < ∫ x, x ∂μ) {w : ℝ → ℂ} {T L : ℝ}
    (hwc : Continuous w) (hw : Integrable w) (hFw : Integrable (𝓕 w)) (hL0 : 0 ≤ L)
    (hT : ∀ t : ℝ, T < |t| → 𝓕 w t = 0) (hL : ∀ t : ℝ, ‖𝓕 w t‖ ≤ L * |t|) {S : ℝ → ℂ}
    (hS : ∀ y : ℝ, Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range N, ∫ z, w (y - z) ∂(convPow μ n))
      Filter.atTop (nhds (S y))) :
    Filter.Tendsto S Filter.atTop (nhds 0) := by
  have hval : ∀ y : ℝ, S y = ∫ t : ℝ, 𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I)
      * (1 - charFun μ (-(2 * Real.pi * t)))⁻¹ := fun y =>
    tendsto_nhds_unique (hS y)
      (tendsto_sum_integral_comp_sub hμ hint hm hwc hw hFw hL0 hT hL y)
  rw [funext hval]
  exact (tendsto_integral_fourier_resolvent μ w).mono_left
    (by rw [cocompact_eq_atBot_atTop]; exact le_sup_right)




noncomputable def cellSup (g : ℝ → ℝ≥0∞) (k : ℤ) : ℝ≥0∞ := ⨆ x ∈ Set.Icc (k : ℝ) (k + 1), g x

lemma le_cellSup {g : ℝ → ℝ≥0∞} {k : ℤ} {x : ℝ} (hx : x ∈ Set.Icc (k : ℝ) (k + 1)) :
    g x ≤ cellSup g k :=
  le_iSup₂ (f := fun x (_ : x ∈ Set.Icc (k : ℝ) (k + 1)) => g x) x hx


noncomputable def driNorm (g : ℝ → ℝ≥0∞) : ℝ≥0∞ := ∑' k : ℤ, cellSup g k

lemma driNorm_def (g : ℝ → ℝ≥0∞) : driNorm g = ∑' k : ℤ, cellSup g k := rfl

lemma cellSup_mono {g h : ℝ → ℝ≥0∞} (hgh : ∀ x, g x ≤ h x) (k : ℤ) :
    cellSup g k ≤ cellSup h k :=
  iSup₂_mono fun x _ => hgh x

lemma driNorm_mono {g h : ℝ → ℝ≥0∞} (hgh : ∀ x, g x ≤ h x) : driNorm g ≤ driNorm h :=
  ENNReal.tsum_le_tsum (cellSup_mono hgh)

lemma cellSup_add_le (g h : ℝ → ℝ≥0∞) (k : ℤ) :
    cellSup (fun x => g x + h x) k ≤ cellSup g k + cellSup h k :=
  iSup₂_le fun _ hx => add_le_add (le_cellSup hx) (le_cellSup hx)


lemma driNorm_add_le (g h : ℝ → ℝ≥0∞) : driNorm (fun x => g x + h x) ≤ driNorm g + driNorm h := by
  rw [driNorm_def, driNorm_def, driNorm_def, ← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum (cellSup_add_le g h)


lemma driNorm_enorm_le_add_sub (z v : ℝ → ℂ) :
    driNorm (fun x => ‖v x‖ₑ)
      ≤ driNorm (fun x => ‖z x‖ₑ) + driNorm (fun x => ‖z x - v x‖ₑ) := by
  refine le_trans (driNorm_mono fun x => ?_) (driNorm_add_le _ _)
  have h : ‖z x - (z x - v x)‖ₑ ≤ ‖z x‖ₑ + ‖z x - v x‖ₑ := enorm_sub_le
  rwa [sub_sub_cancel] at h


lemma driNorm_enorm_sub_le_add (z w v : ℝ → ℂ) :
    driNorm (fun x => ‖z x - v x‖ₑ)
      ≤ driNorm (fun x => ‖z x - w x‖ₑ) + driNorm (fun x => ‖w x - v x‖ₑ) := by
  refine le_trans (driNorm_mono fun x => ?_) (driNorm_add_le _ _)
  have h : ‖(z x - w x) + (w x - v x)‖ₑ ≤ ‖z x - w x‖ₑ + ‖w x - v x‖ₑ := enorm_add_le _ _
  rwa [sub_add_sub_cancel] at h


theorem tendsto_driNorm_tail {g : ℝ → ℝ≥0∞} (hg : driNorm g ≠ ∞) :
    Filter.Tendsto (fun N : ℕ => ∑' k : ℤ, Set.indicator {k : ℤ | (N : ℤ) < |k|} (cellSup g) k)
      Filter.atTop (nhds 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have h := ENNReal.tendsto_nhds_zero.1 (ENNReal.tendsto_tsum_compl_atTop_zero hg) ε hε
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.1 h
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, S ⊆ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ) := by
    refine ⟨S.sup Int.natAbs, fun k hk => ?_⟩
    have hk' : k.natAbs ≤ S.sup Int.natAbs := Finset.le_sup hk
    rw [Finset.mem_Icc]
    omega
  refine Filter.eventually_atTop.2 ⟨N₀, fun N hN => ?_⟩
  have hsub : S ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    refine hN₀.trans (Finset.Icc_subset_Icc ?_ ?_) <;> [skip; skip] <;>
      exact_mod_cast by omega
  have hkey := hS (Finset.Icc (-(N : ℤ)) (N : ℤ)) hsub
  have hset : {k : ℤ | (N : ℤ) < |k|} = ((Finset.Icc (-(N : ℤ)) (N : ℤ) : Finset ℤ) : Set ℤ)ᶜ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Finset.coe_Icc, Set.mem_Icc]
    rw [← not_le, abs_le]
  rw [hset, ← tsum_subtype]
  exact hkey


private lemma iUnion_shiftedCell (y : ℝ) : (⋃ k : ℤ, Set.Ico (y - k - 1) (y - k)) = Set.univ := by
  refine Set.eq_univ_of_forall fun s => ?_
  refine Set.mem_iUnion.2 ⟨⌈y - s⌉ - 1, ?_⟩
  have h1 : y - s ≤ (⌈y - s⌉ : ℝ) := Int.le_ceil _
  have h2 : (⌈y - s⌉ : ℝ) < y - s + 1 := Int.ceil_lt_add_one _
  simp only [Set.mem_Ico]
  push_cast
  constructor <;> linarith

private lemma pairwise_disjoint_shiftedCell (y : ℝ) :
    Pairwise (Function.onFun Disjoint fun k : ℤ => Set.Ico (y - k - 1) (y - k)) := by
  have key : ∀ k l : ℤ, k < l →
      Disjoint (Set.Ico (y - k - 1) (y - k)) (Set.Ico (y - l - 1) (y - l)) := by
    intro k l hkl
    have hle : (k : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hkl
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    simp only [Set.mem_Ico] at hx hx'
    linarith [hx.1, hx'.2]
  intro k l hkl
  rcases hkl.lt_or_gt with h | h
  · exact key k l h
  · exact (key l k h).symm



lemma summable_inv_one_add_sq_int : Summable fun k : ℤ => (1 + ((k : ℝ)) ^ 2)⁻¹ := by
  have hnat : Summable fun n : ℕ => (1 + ((n : ℝ)) ^ 2)⁻¹ := by
    have h0 : Summable fun n : ℕ => 1 / ((n : ℝ)) ^ 2 :=
      Real.summable_one_div_nat_pow.2 one_lt_two
    have h1 : Summable fun n : ℕ => 2 * (1 / (((n : ℝ)) + 1) ^ 2) := by
      refine Summable.mul_left 2 ?_
      have := (summable_nat_add_iff 1).2 h0
      simpa using this
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h1
    rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((n : ℝ) - 1), Nat.cast_nonneg (α := ℝ) n]
  exact Summable.of_nat_of_neg (by simpa using hnat) (by simpa using hnat)


theorem driNorm_ofReal_inv_one_add_sq_ne_top :
    driNorm (fun x : ℝ => ENNReal.ofReal (1 + x ^ 2)⁻¹) ≠ ∞ := by
  have hcell : ∀ k : ℤ, cellSup (fun x : ℝ => ENNReal.ofReal (1 + x ^ 2)⁻¹) k
      ≤ ENNReal.ofReal (8 * (1 + ((k : ℝ)) ^ 2)⁻¹) := by
    intro k
    refine iSup₂_le fun x hx => ENNReal.ofReal_le_ofReal ?_
    rw [Set.mem_Icc] at hx
    have hx2 : 1 + ((k : ℝ)) ^ 2 ≤ 8 * (1 + x ^ 2) := by
      rcases le_or_gt 0 ((k : ℝ)) with hk | hk
      · nlinarith [hx.1, sq_nonneg x]
      · nlinarith [hx.2, sq_nonneg (x + 1)]
    rw [show (8 : ℝ) * (1 + ((k : ℝ)) ^ 2)⁻¹ = 8 / (1 + ((k : ℝ)) ^ 2) by ring,
      show ((1 : ℝ) + x ^ 2)⁻¹ = 1 / (1 + x ^ 2) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hcell)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    (summable_inv_one_add_sq_int.mul_left 8)]
  exact ENNReal.ofReal_ne_top



private lemma iUnion_cell : (⋃ k : ℤ, Set.Ico (k : ℝ) (k + 1)) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  refine Set.mem_iUnion.2 ⟨⌊x⌋, ?_⟩
  simp only [Set.mem_Ico]
  exact ⟨Int.floor_le x, Int.lt_floor_add_one x⟩

private lemma pairwise_disjoint_cell :
    Pairwise (Function.onFun Disjoint fun k : ℤ => Set.Ico (k : ℝ) (k + 1)) := by
  have key : ∀ k l : ℤ, k < l → Disjoint (Set.Ico (k : ℝ) (k + 1)) (Set.Ico (l : ℝ) (l + 1)) := by
    intro k l hkl
    have hle : (k : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hkl
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    simp only [Set.mem_Ico] at hx hx'
    linarith [hx.2, hx'.1]
  intro k l hkl
  rcases hkl.lt_or_gt with h | h
  · exact key k l h
  · exact (key l k h).symm


theorem lintegral_le_driNorm (g : ℝ → ℝ≥0∞) : ∫⁻ x, g x ≤ driNorm g := by
  calc ∫⁻ x, g x = ∫⁻ x in ⋃ k : ℤ, Set.Ico (k : ℝ) (k + 1), g x := by
        rw [iUnion_cell, Measure.restrict_univ]
    _ = ∑' k : ℤ, ∫⁻ x in Set.Ico (k : ℝ) (k + 1), g x :=
        lintegral_iUnion (fun _ => measurableSet_Ico) pairwise_disjoint_cell _
    _ ≤ ∑' k : ℤ, cellSup g k := ENNReal.tsum_le_tsum fun k => ?_
    _ = driNorm g := rfl
  calc ∫⁻ x in Set.Ico (k : ℝ) (k + 1), g x
      ≤ ∫⁻ _x in Set.Ico (k : ℝ) (k + 1), cellSup g k :=
        lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ico).2 (.of_forall fun x hx =>
          le_cellSup ⟨hx.1, hx.2.le⟩))
    _ = cellSup g k * volume (Set.Ico (k : ℝ) (k + 1)) := setLIntegral_const _ _
    _ = cellSup g k := by rw [Real.volume_Ico, add_sub_cancel_left]; simp


theorem integrable_of_driNorm {z : ℝ → ℂ} (hz : Continuous z)
    (hdri : driNorm (fun x => ‖z x‖ₑ) ≠ ∞) : Integrable z :=
  ⟨hz.aestronglyMeasurable, lt_of_le_of_lt (lintegral_le_driNorm _) (lt_top_iff_ne_top.2 hdri)⟩


theorem norm_integral_sub_le_driNorm {z w : ℝ → ℂ} (hz : Integrable z) (hw : Integrable w)
    (hdri : driNorm (fun x => ‖z x - w x‖ₑ) ≠ ∞) :
    ‖(∫ x, z x) - ∫ x, w x‖ ≤ (driNorm (fun x => ‖z x - w x‖ₑ)).toReal := by
  rw [← integral_sub hz hw]
  refine (ENNReal.ofReal_le_iff_le_toReal hdri).1 ?_
  rw [ofReal_norm]
  exact (enorm_integral_le_lintegral_enorm _).trans (lintegral_le_driNorm _)




noncomputable def cutoff (M x : ℝ) : ℝ := max 0 (min 1 (M + 1 - |x|))

lemma continuous_cutoff (M : ℝ) : Continuous (cutoff M) :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))

lemma cutoff_nonneg (M x : ℝ) : 0 ≤ cutoff M x := le_max_left _ _

lemma cutoff_le_one (M x : ℝ) : cutoff M x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma cutoff_eq_one {M x : ℝ} (hx : |x| ≤ M) : cutoff M x = 1 := by
  rw [cutoff, min_eq_left (by linarith), max_eq_right zero_le_one]

lemma cutoff_eq_zero {M x : ℝ} (hx : M + 1 ≤ |x|) : cutoff M x = 0 := by
  rw [cutoff, min_eq_right (by linarith), max_eq_left (by linarith)]


theorem exists_hasCompactSupport_driNorm_sub_lt {z : ℝ → ℂ} (hz : Continuous z)
    (hdri : driNorm (fun x => ‖z x‖ₑ) ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ w : ℝ → ℂ, Continuous w ∧ HasCompactSupport w ∧ (∀ x, ‖w x‖ₑ ≤ ‖z x‖ₑ) ∧
      driNorm (fun x => ‖z x - w x‖ₑ) < ε := by
  obtain ⟨N, hN⟩ := ((tendsto_driNorm_tail hdri).eventually_lt_const hε).exists
  set M : ℝ := (N : ℝ) + 1 with hM
  refine ⟨fun x => (cutoff M x : ℂ) * z x, ?_, ?_, ?_, ?_⟩
  · exact (Complex.continuous_ofReal.comp (continuous_cutoff M)).mul hz
  · refine HasCompactSupport.intro (isCompact_Icc (a := -(M + 1)) (b := M + 1)) fun x hx => ?_
    have habs : M + 1 ≤ |x| := by
      rcases abs_cases x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [Set.mem_Icc, not_and_or] at hx <;>
        rcases hx with h | h <;> [linarith; linarith; linarith; linarith]
    rw [cutoff_eq_zero habs]
    simp
  · intro x
    rw [enorm_mul]
    refine mul_le_of_le_one_left' ?_
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cutoff_nonneg M x)]
    exact ENNReal.ofReal_le_one.2 (cutoff_le_one M x)
  · refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun k => ?_) hN
    by_cases hk : (N : ℤ) < |k|
    · rw [Set.indicator_apply, if_pos (show k ∈ {k : ℤ | (N : ℤ) < |k|} from hk)]
      refine cellSup_mono (fun x => ?_) k
      rw [show z x - (cutoff M x : ℂ) * z x = ((1 - cutoff M x : ℝ) : ℂ) * z x by push_cast; ring,
        enorm_mul]
      refine mul_le_of_le_one_left' ?_
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [cutoff_le_one M x])]
      exact ENNReal.ofReal_le_one.2 (by linarith [cutoff_nonneg M x])
    · rw [Set.indicator_apply, if_neg (show k ∉ {k : ℤ | (N : ℤ) < |k|} from hk),
        nonpos_iff_eq_zero]
      refine iSup₂_eq_bot.2 fun x hx => ?_
      obtain ⟨h1, h2⟩ := abs_le.1 (not_lt.1 hk)
      have habs : |x| ≤ M := by
        rw [Set.mem_Icc] at hx
        have h1' : -(N : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
        have h2' : ((k : ℝ)) ≤ (N : ℝ) := by exact_mod_cast h2
        rw [abs_le]
        constructor <;> [linarith [hx.1]; linarith [hx.2]]
      have hzero : z x - ((cutoff M x : ℝ) : ℂ) * z x = 0 := by
        rw [cutoff_eq_one habs]; push_cast; ring
      simp [hzero]


theorem lintegral_comp_sub_renewalMeasure_le {μ : Measure ℝ} [SFinite μ] {C : ℝ≥0∞}
    (hC : ∀ y : ℝ, renewalMeasure μ (Set.Icc y (y + 1)) ≤ C) (g : ℝ → ℝ≥0∞) (y : ℝ) :
    ∫⁻ s, g (y - s) ∂(renewalMeasure μ) ≤ C * driNorm g := by
  have hcell : ∀ k : ℤ,
      ∫⁻ s in Set.Ico (y - k - 1) (y - k), g (y - s) ∂(renewalMeasure μ)
        ≤ cellSup g k * C := by
    intro k
    have hmem : ∀ s ∈ Set.Ico (y - (k : ℝ) - 1) (y - k), y - s ∈ Set.Icc (k : ℝ) (k + 1) := by
      intro s hs
      simp only [Set.mem_Ico] at hs
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    calc ∫⁻ s in Set.Ico (y - (k : ℝ) - 1) (y - k), g (y - s) ∂(renewalMeasure μ)
        ≤ ∫⁻ _s in Set.Ico (y - (k : ℝ) - 1) (y - k), cellSup g k ∂(renewalMeasure μ) :=
          lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ico).2
            (.of_forall fun s hs => le_cellSup (hmem s hs)))
      _ = cellSup g k * renewalMeasure μ (Set.Ico (y - (k : ℝ) - 1) (y - k)) :=
          setLIntegral_const _ _
      _ ≤ cellSup g k * C := by
          refine mul_le_mul' le_rfl ((measure_mono ?_).trans (hC (y - (k : ℝ) - 1)))
          exact Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl (by linarith))
  calc ∫⁻ s, g (y - s) ∂(renewalMeasure μ)
      = ∫⁻ s in ⋃ k : ℤ, Set.Ico (y - (k : ℝ) - 1) (y - k), g (y - s) ∂(renewalMeasure μ) := by
        rw [iUnion_shiftedCell, Measure.restrict_univ]
    _ = ∑' k : ℤ, ∫⁻ s in Set.Ico (y - (k : ℝ) - 1) (y - k), g (y - s) ∂(renewalMeasure μ) :=
        lintegral_iUnion (fun _ => measurableSet_Ico) (pairwise_disjoint_shiftedCell y) _
    _ ≤ ∑' k : ℤ, cellSup g k * C := ENNReal.tsum_le_tsum hcell
    _ = (∑' k : ℤ, cellSup g k) * C := ENNReal.tsum_mul_right
    _ = C * driNorm g := by rw [driNorm_def, mul_comm]


theorem tsum_lintegral_comp_sub_le {μ : Measure ℝ} [SFinite μ] {C : ℝ≥0∞}
    (hC : ∀ y : ℝ, renewalMeasure μ (Set.Icc y (y + 1)) ≤ C) (g : ℝ → ℝ≥0∞) (y : ℝ) :
    ∑' n, ∫⁻ s, g (y - s) ∂(convPow μ n) ≤ C * driNorm g := by
  rw [← lintegral_renewalMeasure]
  exact lintegral_comp_sub_renewalMeasure_le hC g y


theorem integrable_comp_sub_of_driNorm {μ : Measure ℝ} [SFinite μ] {C : ℝ≥0∞}
    (hC : ∀ y : ℝ, renewalMeasure μ (Set.Icc y (y + 1)) ≤ C) (hCfin : C ≠ ∞)
    {z : ℝ → ℂ} (hz : Continuous z) (hdri : driNorm (fun x => ‖z x‖ₑ) ≠ ∞) (y : ℝ) (n : ℕ) :
    Integrable (fun s => z (y - s)) (convPow μ n) := by
  refine ⟨(hz.comp (continuous_const.sub continuous_id)).aestronglyMeasurable, ?_⟩
  have hser : ∑' k, ∫⁻ s, ‖z (y - s)‖ₑ ∂(convPow μ k) ≤ C * driNorm (fun x => ‖z x‖ₑ) :=
    tsum_lintegral_comp_sub_le hC (fun x => ‖z x‖ₑ) y
  refine lt_of_le_of_lt ((ENNReal.le_tsum n).trans hser) ?_
  exact lt_top_iff_ne_top.2 (ENNReal.mul_ne_top hCfin hdri)


theorem enorm_tsum_integral_comp_sub_le {μ : Measure ℝ} [SFinite μ] {C : ℝ≥0∞}
    (hC : ∀ y : ℝ, renewalMeasure μ (Set.Icc y (y + 1)) ≤ C) {z : ℝ → ℂ} (y : ℝ) :
    ∑' n, ‖∫ s, z (y - s) ∂(convPow μ n)‖ₑ ≤ C * driNorm (fun x => ‖z x‖ₑ) :=
  le_trans (ENNReal.tsum_le_tsum fun _ => enorm_integral_le_lintegral_enorm _)
    (tsum_lintegral_comp_sub_le hC (fun x => ‖z x‖ₑ) y)


theorem summable_norm_integral_comp_sub_of_driNorm {μ : Measure ℝ} [SFinite μ] {C : ℝ≥0∞}
    (hC : ∀ y : ℝ, renewalMeasure μ (Set.Icc y (y + 1)) ≤ C) (hCfin : C ≠ ∞)
    {z : ℝ → ℂ} (hdri : driNorm (fun x => ‖z x‖ₑ) ≠ ∞) (y : ℝ) :
    Summable fun n => ‖∫ s, z (y - s) ∂(convPow μ n)‖ := by
  have hne : ∑' n, ‖∫ s, z (y - s) ∂(convPow μ n)‖ₑ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hCfin hdri)
      (enorm_tsum_integral_comp_sub_le hC y)
  have hnn : Summable fun n => ‖∫ s, z (y - s) ∂(convPow μ n)‖₊ := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]
    simpa [enorm_eq_nnnorm] using hne
  simpa using NNReal.summable_coe.2 hnn

theorem summable_integral_comp_sub_of_driNorm {μ : Measure ℝ} [SFinite μ] {C : ℝ≥0∞}
    (hC : ∀ y : ℝ, renewalMeasure μ (Set.Icc y (y + 1)) ≤ C) (hCfin : C ≠ ∞)
    {z : ℝ → ℂ} (hdri : driNorm (fun x => ‖z x‖ₑ) ≠ ∞) (y : ℝ) :
    Summable fun n => ∫ s, z (y - s) ∂(convPow μ n) :=
  Summable.of_norm (summable_norm_integral_comp_sub_of_driNorm hC hCfin hdri y)


theorem tsum_norm_integral_comp_sub_le {μ : Measure ℝ} [SFinite μ] {C : ℝ≥0∞}
    (hC : ∀ y : ℝ, renewalMeasure μ (Set.Icc y (y + 1)) ≤ C) (hCfin : C ≠ ∞)
    {z : ℝ → ℂ} (hdri : driNorm (fun x => ‖z x‖ₑ) ≠ ∞) (y : ℝ) :
    ∑' n, ‖∫ s, z (y - s) ∂(convPow μ n)‖ ≤ (C * driNorm (fun x => ‖z x‖ₑ)).toReal := by
  refine (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top hCfin hdri)).1 ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _)
    (summable_norm_integral_comp_sub_of_driNorm hC hCfin hdri y)]
  refine le_trans (le_of_eq (tsum_congr fun n => ?_)) (enorm_tsum_integral_comp_sub_le hC y)
  exact ofReal_norm _


theorem norm_tsum_integral_comp_sub_sub_le {μ : Measure ℝ} [SFinite μ] {C : ℝ≥0∞}
    (hC : ∀ y : ℝ, renewalMeasure μ (Set.Icc y (y + 1)) ≤ C) (hCfin : C ≠ ∞)
    {z w : ℝ → ℂ} (hz : Continuous z) (hw : Continuous w)
    (hdz : driNorm (fun x => ‖z x‖ₑ) ≠ ∞) (hdw : driNorm (fun x => ‖w x‖ₑ) ≠ ∞)
    (hdzw : driNorm (fun x => ‖z x - w x‖ₑ) ≠ ∞) (y : ℝ) :
    ‖(∑' n, ∫ s, z (y - s) ∂(convPow μ n)) - ∑' n, ∫ s, w (y - s) ∂(convPow μ n)‖
      ≤ (C * driNorm (fun x => ‖z x - w x‖ₑ)).toReal := by
  
  have hdiff : (∑' n, ∫ s, z (y - s) ∂(convPow μ n)) - ∑' n, ∫ s, w (y - s) ∂(convPow μ n)
      = ∑' n, ∫ s, ((fun x => z x - w x) (y - s)) ∂(convPow μ n) := by
    rw [← (summable_integral_comp_sub_of_driNorm hC hCfin hdz y).tsum_sub
      (summable_integral_comp_sub_of_driNorm hC hCfin hdw y)]
    exact tsum_congr fun n => (integral_sub (integrable_comp_sub_of_driNorm hC hCfin hz hdz y n)
      (integrable_comp_sub_of_driNorm hC hCfin hw hdw y n)).symm
  rw [hdiff]
  refine le_trans (norm_tsum_le_tsum_norm
    (summable_norm_integral_comp_sub_of_driNorm hC hCfin hdzw y)) ?_
  exact tsum_norm_integral_comp_sub_le hC hCfin hdzw y

end Renewal

end AbsorptionCutoff






open MeasureTheory
open scoped ENNReal NNReal FourierTransform

namespace AbsorptionCutoff

namespace Renewal




theorem sum_pow_integral_comp_sub_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] {w : ℝ → ℂ}
    (hwc : Continuous w) (hw : Integrable w) (hFw : Integrable (𝓕 w)) (r : ℝ) (N : ℕ) (y : ℝ) :
    ∑ n ∈ Finset.range N, (r : ℂ) ^ n * ∫ z, w (y - z) ∂(convPow μ n)
      = ∫ t : ℝ, 𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I)
          * ∑ n ∈ Finset.range N, ((r : ℂ) * charFun μ (-(2 * Real.pi * t))) ^ n := by
  have hterm : ∀ n ∈ Finset.range N, (r : ℂ) ^ n * ∫ z, w (y - z) ∂(convPow μ n)
      = ∫ t : ℝ, (r : ℂ) ^ n * (𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I)
          * (charFun μ (-(2 * Real.pi * t))) ^ n) := by
    intro n _
    rw [integral_comp_sub_eq_integral_charFun hwc hw hFw y]
    simp only [charFun_convPow]
    rw [← integral_const_mul]
  rw [Finset.sum_congr rfl hterm,
    ← integral_finsetSum _ (fun n _ => (integrable_fourier_mul_charFun_pow hw hFw n y).const_mul
      ((r : ℂ) ^ n))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  beta_reduce
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_pow]
  ring


theorem tendsto_sum_pow_integral_comp_sub {μ : Measure ℝ} [IsProbabilityMeasure μ] {w : ℝ → ℂ}
    (hwc : Continuous w) (hw : Integrable w) (hFw : Integrable (𝓕 w)) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (y : ℝ) :
    Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range N, (r : ℂ) ^ n * ∫ z, w (y - z) ∂(convPow μ n))
      Filter.atTop
      (nhds (∫ t : ℝ, 𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I)
        * (1 - (r : ℂ) * charFun μ (-(2 * Real.pi * t)))⁻¹)) := by
  have hFwc : Continuous (𝓕 w) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hw
  have hexp : ∀ t : ℝ, ‖Complex.exp ((2 : ℂ) * Real.pi * t * y * Complex.I)‖ = 1 := by
    intro t
    have hcast : ((2 : ℂ) * Real.pi * t * y * Complex.I)
        = ((2 * Real.pi * t * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hcast, Complex.norm_exp_ofReal_mul_I]
  
  have hnorm : ∀ t : ℝ, ‖(r : ℂ) * charFun μ (-(2 * Real.pi * t))‖ ≤ r := by
    intro t
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    calc r * ‖charFun μ (-(2 * Real.pi * t))‖ ≤ r * 1 :=
          mul_le_mul_of_nonneg_left (norm_charFun_le_one _) hr0
      _ = r := mul_one r
  simp only [sum_pow_integral_comp_sub_eq hwc hw hFw]
  refine tendsto_integral_of_dominated_convergence
    (fun t => ‖𝓕 w t‖ * (1 - r)⁻¹) (fun N => ?_) (hFw.norm.mul_const _) (fun N => ?_) ?_
  · exact ((hFwc.mul (Complex.continuous_exp.comp (by fun_prop))).mul
      (continuous_finsetSum _ fun n _ =>
        (continuous_const.mul (continuous_charFun.comp (by fun_prop))).pow n)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => ?_
    rw [norm_mul, norm_mul, hexp t, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖∑ n ∈ Finset.range N, ((r : ℂ) * charFun μ (-(2 * Real.pi * t))) ^ n‖
        ≤ ∑ n ∈ Finset.range N, r ^ n := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hnorm t) n
      _ ≤ (1 - r)⁻¹ := by
          rw [← tsum_geometric_of_lt_one hr0 hr1]
          exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun i _ => pow_nonneg hr0 i)
  · refine Filter.Eventually.of_forall fun t => ?_
    exact ((hasSum_geometric_of_norm_lt_one
      (lt_of_le_of_lt (hnorm t) hr1)).tendsto_sum_nat).const_mul _




theorem integral_Ioi_cexp_neg_mul {b : ℂ} (hb : 0 < b.re) :
    ∫ s : ℝ in Set.Ioi (0 : ℝ), Complex.exp (-(b * s)) = b⁻¹ := by
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  set f : ℝ → ℂ := fun s => -b⁻¹ * Complex.exp (-(b * s)) with hf
  have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt f (Complex.exp (-(b * s))) s := by
    intro s _
    have h0 : HasDerivAt (fun s : ℝ => b * (s : ℂ)) b s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul b
    have h1 : HasDerivAt (fun s : ℝ => -(b * (s : ℂ))) (-b) s := h0.neg
    have h2 := (h1.cexp).const_mul (-b⁻¹)
    have h3 : -b⁻¹ * (Complex.exp (-(b * s)) * -b) = Complex.exp (-(b * s)) := by field_simp
    rw [← h3]
    exact h2
  have hint : IntegrableOn (fun s : ℝ => Complex.exp (-(b * s))) (Set.Ioi 0) := by
    have := integrableOn_exp_mul_complex_Ioi (a := -b) (by simpa using hb) 0
    simpa [neg_mul] using this
  have hcont : ContinuousWithinAt f (Set.Ici (0 : ℝ)) 0 := by
    apply Continuous.continuousWithinAt
    fun_prop
  have htend : Filter.Tendsto f Filter.atTop (nhds 0) := by
    have hnorm : Filter.Tendsto (fun s : ℝ => ‖f s‖) Filter.atTop (nhds 0) := by
      have hval : ∀ s : ℝ, ‖f s‖ = ‖b⁻¹‖ * Real.exp (-(b.re * s)) := by
        intro s
        rw [hf]
        simp [Complex.norm_exp]
      simp only [hval]
      have h1 : Filter.Tendsto (fun s : ℝ => Real.exp (-(b.re * s))) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          (Filter.tendsto_neg_atTop_atBot.comp
            (Filter.Tendsto.const_mul_atTop hb Filter.tendsto_id))
      simpa using h1.const_mul ‖b⁻¹‖
    exact tendsto_zero_iff_norm_tendsto_zero.2 hnorm
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend]
  simp [hf]


lemma eq_integral_fourier_mul_exp {w : ℝ → ℂ} (hwc : Continuous w) (hw : Integrable w)
    (hFw : Integrable (𝓕 w)) (x : ℝ) :
    w x = ∫ t : ℝ, 𝓕 w t * Complex.exp (2 * Real.pi * t * x * Complex.I) := by
  conv_lhs => rw [← congrFun (hwc.fourierInv_fourier_eq hw hFw) x]
  rw [Real.fourierInv_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [Real.inner_apply, smul_eq_mul]
  rw [mul_comm]
  congr 1
  push_cast
  ring_nf


theorem integral_fourier_model_pole {w : ℝ → ℂ} (hwc : Continuous w) (hw : Integrable w)
    (hFw : Integrable (𝓕 w)) {a : ℝ} (ha : 0 < a) (c y : ℝ) :
    ∫ t : ℝ, 𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I)
        * ((a : ℂ) + 2 * Real.pi * c * t * Complex.I)⁻¹
      = ∫ s in Set.Ioi (0 : ℝ), (Real.exp (-(a * s)) : ℂ) * w (y - c * s) := by
  have hFwc : Continuous (𝓕 w) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hw
  set d : ℝ → ℂ := fun t => (a : ℂ) + 2 * Real.pi * c * t * Complex.I with hd
  have hre : ∀ t : ℝ, 0 < (d t).re := by intro t; simpa [hd] using ha
  set G : ℝ → ℝ → ℂ := fun t s => (Real.exp (-(a * s)) : ℂ) *
    (𝓕 w t * Complex.exp (2 * Real.pi * t * (y - c * s) * Complex.I)) with hG
  have hkey : ∀ t s : ℝ, 𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I)
      * Complex.exp (-(d t * s)) = G t s := by
    intro t s
    calc 𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I) * Complex.exp (-(d t * s))
        = 𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I + -(d t * s)) := by
          rw [mul_assoc, ← Complex.exp_add]
      _ = 𝓕 w t * Complex.exp (((-(a * s) : ℝ) : ℂ)
            + 2 * Real.pi * t * (y - c * s) * Complex.I) := by
          congr 2
          rw [hd]
          push_cast
          ring
      _ = G t s := by
          rw [hG, Complex.exp_add, ← Complex.ofReal_exp]
          ring
  have hstep : ∀ t : ℝ, 𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I) * (d t)⁻¹
      = ∫ s in Set.Ioi (0 : ℝ), G t s := by
    intro t
    rw [← integral_Ioi_cexp_neg_mul (hre t), ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ => hkey t s
  have hexpint : IntegrableOn (fun s : ℝ => Real.exp (-(a * s))) (Set.Ioi 0) := by
    have := integrableOn_exp_mul_Ioi (a := -a) (by simpa using ha) 0
    simpa [neg_mul] using this
  have hprod : Integrable (Function.uncurry G)
      (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hdom : Integrable (fun p : ℝ × ℝ => ‖𝓕 w p.1‖ * Real.exp (-(a * p.2)))
        (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := Integrable.mul_prod hFw.norm hexpint
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · exact Continuous.aestronglyMeasurable (by rw [hG]; fun_prop)
    · obtain ⟨t, s⟩ := p
      simp only [Function.uncurry_apply_pair, hG, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      rw [Complex.norm_exp]
      have hz : (2 * (Real.pi : ℂ) * (t : ℂ)
          * ((y : ℂ) - (c : ℂ) * (s : ℂ)) * Complex.I).re = 0 := by simp
      rw [hz]
      simp [mul_comm]
  calc ∫ t : ℝ, 𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I) * (d t)⁻¹
      = ∫ t : ℝ, ∫ s in Set.Ioi (0 : ℝ), G t s :=
        integral_congr_ae (Filter.Eventually.of_forall hstep)
    _ = ∫ s in Set.Ioi (0 : ℝ), ∫ t : ℝ, G t s := integral_integral_swap hprod
    _ = ∫ s in Set.Ioi (0 : ℝ), (Real.exp (-(a * s)) : ℂ) * w (y - c * s) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
        rw [hG, integral_const_mul]
        congr 1
        rw [eq_integral_fourier_mul_exp hwc hw hFw (y - c * s)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        push_cast
        ring_nf


theorem integral_comp_sub_mul_left (F : ℝ → ℂ) (y : ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ s : ℝ, F (y - c * s) = c⁻¹ • ∫ x : ℝ, F x := by
  have h1 : ∀ s : ℝ, F (y - c * s) = (fun u : ℝ => F (y + u)) ((-c) * s) := by
    intro s; simp only; congr 1; ring
  have h2 : (∫ s : ℝ, F (y - c * s)) = ∫ s : ℝ, (fun u : ℝ => F (y + u)) ((-c) * s) :=
    integral_congr_ae (Filter.Eventually.of_forall h1)
  have h3 := Measure.integral_comp_mul_left (fun u : ℝ => F (y + u)) (-c)
  have h4 : (∫ u : ℝ, F (y + u)) = ∫ x : ℝ, F x := integral_add_left_eq_self F y
  have h5 : |(-c)⁻¹| = c⁻¹ := by rw [abs_inv, abs_neg, abs_of_pos hc]
  rw [h2, h3, h4, h5]


theorem integral_Ioi_exp_comp_sub_eq (w : ℝ → ℂ) {a c : ℝ} (hc : 0 < c) (y : ℝ) :
    ∫ s in Set.Ioi (0 : ℝ), (Real.exp (-(a * s)) : ℂ) * w (y - c * s)
      = c⁻¹ • ∫ x in Set.Iio y, (Real.exp (-(a * (y - x) / c)) : ℂ) * w x := by
  set F : ℝ → ℂ :=
    (Set.Iio y).indicator (fun x => (Real.exp (-(a * (y - x) / c)) : ℂ) * w x) with hF
  have hpt : ∀ s : ℝ, (Set.Ioi (0 : ℝ)).indicator
      (fun s => (Real.exp (-(a * s)) : ℂ) * w (y - c * s)) s = F (y - c * s) := by
    intro s
    by_cases hs : (0 : ℝ) < s
    · have hmem : y - c * s ∈ Set.Iio y := Set.mem_Iio.2 (by nlinarith)
      rw [Set.indicator_of_mem (Set.mem_Ioi.2 hs), hF, Set.indicator_of_mem hmem]
      congr 2
      congr 1
      field_simp
      ring
    · have hmem : y - c * s ∉ Set.Iio y := by
        simp only [Set.mem_Iio, not_lt] at *
        nlinarith
      rw [Set.indicator_of_notMem (by simpa using hs), hF, Set.indicator_of_notMem hmem]
  rw [← integral_indicator measurableSet_Ioi,
    integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_comp_sub_mul_left F y hc, hF, integral_indicator measurableSet_Iio]


theorem integral_fourier_model_pole_Iio {w : ℝ → ℂ} (hwc : Continuous w) (hw : Integrable w)
    (hFw : Integrable (𝓕 w)) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (y : ℝ) :
    ∫ t : ℝ, 𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I)
        * ((a : ℂ) + 2 * Real.pi * c * t * Complex.I)⁻¹
      = c⁻¹ • ∫ x in Set.Iio y, (Real.exp (-(a * (y - x) / c)) : ℂ) * w x := by
  rw [integral_fourier_model_pole hwc hw hFw ha c y, integral_Ioi_exp_comp_sub_eq w hc y]


theorem tendsto_integral_Iio_exp_weight {w : ℝ → ℂ} (hw : Integrable w) {m : ℝ} (hm : 0 < m)
    (y : ℝ) :
    Filter.Tendsto
      (fun r : ℝ => ∫ x in Set.Iio y, (Real.exp (-((1 - r) * (y - x) / (r * m))) : ℂ) * w x)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (∫ x in Set.Iio y, w x)) := by
  have hpos : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio (1 : ℝ)), 0 < r :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hlt : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio (1 : ℝ)), r < 1 := eventually_mem_nhdsWithin
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖w x‖) ?_ ?_
    hw.norm.restrict ?_
  · filter_upwards with r
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hw.1.restrict
  · filter_upwards [hpos, hlt] with r hr0 hr1
    filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
    have hxy : x < y := hx
    have hexp : Real.exp (-((1 - r) * (y - x) / (r * m))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have h0 : 0 ≤ (1 - r) * (y - x) / (r * m) := by
        apply div_nonneg
        · nlinarith
        · positivity
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc Real.exp (-((1 - r) * (y - x) / (r * m))) * ‖w x‖ ≤ 1 * ‖w x‖ :=
          mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
      _ = ‖w x‖ := one_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Iio] with x _
    have hcont : ContinuousAt (fun r : ℝ => (Real.exp (-((1 - r) * (y - x) / (r * m))) : ℂ)) 1 := by
      apply Complex.continuous_ofReal.continuousAt.comp
      apply Real.continuous_exp.continuousAt.comp
      apply ContinuousAt.neg
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      simpa using hm.ne'
    have h0 := hcont.tendsto
    have hval : (Real.exp (-((1 - (1 : ℝ)) * (y - x) / (1 * m))) : ℂ) = 1 := by norm_num
    rw [hval] at h0
    have h1 := h0.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    simpa using h1.mul_const (w x)


theorem tendsto_integral_fourier_model_pole {w : ℝ → ℂ} (hwc : Continuous w) (hw : Integrable w)
    (hFw : Integrable (𝓕 w)) {m : ℝ} (hm : 0 < m) (y : ℝ) :
    Filter.Tendsto (fun r : ℝ => ∫ t : ℝ, 𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I)
        * (((1 - r : ℝ) : ℂ) + 2 * Real.pi * ((r * m : ℝ) : ℂ) * t * Complex.I)⁻¹)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (m⁻¹ • ∫ x in Set.Iio y, w x)) := by
  have hpos : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio (1 : ℝ)), 0 < r :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hlt : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio (1 : ℝ)), r < 1 := eventually_mem_nhdsWithin
  have hscal : Filter.Tendsto (fun r : ℝ => ((r * m)⁻¹ : ℝ))
      (nhdsWithin 1 (Set.Iio (1 : ℝ))) (nhds m⁻¹) := by
    have hc : ContinuousAt (fun r : ℝ => (r * m)⁻¹) 1 := by
      apply ContinuousAt.inv₀ (by fun_prop)
      simpa using hm.ne'
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
  have heq : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio (1 : ℝ)),
      (∫ t : ℝ, 𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I)
        * (((1 - r : ℝ) : ℂ) + 2 * Real.pi * ((r * m : ℝ) : ℂ) * t * Complex.I)⁻¹)
      = (r * m)⁻¹ • ∫ x in Set.Iio y, (Real.exp (-((1 - r) * (y - x) / (r * m))) : ℂ) * w x := by
    filter_upwards [hpos, hlt] with r hr0 hr1
    exact integral_fourier_model_pole_Iio hwc hw hFw (by linarith) (by positivity) y
  refine (Filter.tendsto_congr' heq).mpr ?_
  exact hscal.smul (tendsto_integral_Iio_exp_weight hw hm y)




theorem exists_le_abs_im_one_sub_charFun {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : MemLp id 2 μ) (hm : 0 < ∫ x, x ∂μ) :
    ∃ δ > 0, ∀ u : ℝ, |u| ≤ δ →
      (∫ x, x ∂μ) / 2 * |u| ≤ |((1 : ℂ) - charFun μ u).im| := by
  set m : ℝ := ∫ x, x ∂μ with hmdef
  obtain ⟨δ, hδ, K, hK, hbound⟩ := exists_norm_one_sub_charFun_add_le hint
  have hK1 : (0 : ℝ) < K + 1 := by linarith
  refine ⟨min δ (m / (2 * (K + 1))), lt_min hδ (by positivity), fun u hu => ?_⟩
  have hu1 : |u| ≤ δ := le_trans hu (min_le_left _ _)
  have hu2 : |u| ≤ m / (2 * (K + 1)) := le_trans hu (min_le_right _ _)
  have hb := hbound u hu1
  have him : |((1 : ℂ) - charFun μ u).im + m * u| ≤ K * u ^ 2 := by
    have h1 : ((1 : ℂ) - charFun μ u + (m : ℂ) * (u : ℂ) * Complex.I).im
        = ((1 : ℂ) - charFun μ u).im + m * u := by simp
    calc |((1 : ℂ) - charFun μ u).im + m * u|
        = |((1 : ℂ) - charFun μ u + (m : ℂ) * (u : ℂ) * Complex.I).im| := by rw [h1]
      _ ≤ ‖(1 : ℂ) - charFun μ u + (m : ℂ) * (u : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
      _ ≤ K * u ^ 2 := hb
  have habs : K * u ^ 2 ≤ m / 2 * |u| := by
    have hsq : u ^ 2 = |u| * |u| := by rw [← sq_abs u, sq]
    have hmul := mul_le_mul_of_nonneg_left hu2 hK1.le
    have hval : (K + 1) * (m / (2 * (K + 1))) = m / 2 := by field_simp
    rw [hval] at hmul
    calc K * u ^ 2 ≤ (K + 1) * u ^ 2 := by nlinarith [sq_nonneg u]
      _ = ((K + 1) * |u|) * |u| := by rw [hsq]; ring
      _ ≤ (m / 2) * |u| := mul_le_mul_of_nonneg_right hmul (abs_nonneg u)
  have hmu : |m * u| = m * |u| := by rw [abs_mul, abs_of_pos hm]
  have h2 : |m * u| - |((1 : ℂ) - charFun μ u).im| ≤ |((1 : ℂ) - charFun μ u).im + m * u| := by
    calc |m * u| - |((1 : ℂ) - charFun μ u).im|
        = |m * u| - |-((1 : ℂ) - charFun μ u).im| := by rw [abs_neg]
      _ ≤ |m * u - -((1 : ℂ) - charFun μ u).im| := abs_sub_abs_le_abs_sub _ _
      _ = |((1 : ℂ) - charFun μ u).im + m * u| := by rw [sub_neg_eq_add, add_comm]
  rw [hmu] at h2
  linarith


theorem exists_le_norm_one_sub_smul_charFun {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : MemLp id 2 μ) (hm : 0 < ∫ x, x ∂μ) :
    ∃ δ > 0, ∀ r : ℝ, 1 / 2 ≤ r → r ≤ 1 → ∀ u : ℝ, |u| ≤ δ →
      min 1 ((∫ x, x ∂μ) / 4) / 2 * ((1 - r) + |u|) ≤ ‖1 - (r : ℂ) * charFun μ u‖ := by
  set m : ℝ := ∫ x, x ∂μ with hmdef
  obtain ⟨δ, hδ, him⟩ := exists_le_abs_im_one_sub_charFun hint hm
  refine ⟨δ, hδ, fun r hr hr1 u hu => ?_⟩
  have hr0 : (0 : ℝ) ≤ r := by linarith
  set z : ℂ := 1 - (r : ℂ) * charFun μ u with hz
  have hrec : (1 - r) ≤ z.re := by
    have h1 : (charFun μ u).re ≤ 1 := le_trans (Complex.re_le_norm _) (norm_charFun_le_one _)
    have h2 : z.re = 1 - r * (charFun μ u).re := by simp [hz]
    rw [h2]
    nlinarith
  have hrez : (1 - r) ≤ ‖z‖ := le_trans hrec (Complex.re_le_norm _)
  have himz : m / 4 * |u| ≤ ‖z‖ := by
    have h3 : z.im = r * ((1 : ℂ) - charFun μ u).im := by simp [hz]
    have h4 : |z.im| = r * |((1 : ℂ) - charFun μ u).im| := by
      rw [h3, abs_mul, abs_of_nonneg hr0]
    have h5 : m / 2 * |u| ≤ |((1 : ℂ) - charFun μ u).im| := by
      rw [hmdef]; exact him u hu
    have h6 : m / 4 * |u| ≤ r * (m / 2 * |u|) := by
      have h7 := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ r - 1 / 2) hm.le) (abs_nonneg u)
      nlinarith
    calc m / 4 * |u| ≤ r * (m / 2 * |u|) := h6
      _ ≤ r * |((1 : ℂ) - charFun μ u).im| := mul_le_mul_of_nonneg_left h5 hr0
      _ = |z.im| := h4.symm
      _ ≤ ‖z‖ := Complex.abs_im_le_norm _
  have hmin1 : min 1 (m / 4) ≤ 1 := min_le_left _ _
  have hmin2 : min 1 (m / 4) ≤ m / 4 := min_le_right _ _
  have h1r : 0 ≤ 1 - r := by linarith
  calc min 1 (m / 4) / 2 * ((1 - r) + |u|)
      = (min 1 (m / 4) * (1 - r) + min 1 (m / 4) * |u|) / 2 := by ring
    _ ≤ ((1 - r) + m / 4 * |u|) / 2 := by
        have ha : min 1 (m / 4) * (1 - r) ≤ 1 * (1 - r) :=
          mul_le_mul_of_nonneg_right hmin1 h1r
        have hb : min 1 (m / 4) * |u| ≤ m / 4 * |u| :=
          mul_le_mul_of_nonneg_right hmin2 (abs_nonneg u)
        rw [one_mul] at ha
        linarith
    _ ≤ ‖z‖ := by linarith


theorem le_norm_model_denominator {m : ℝ} (hm : 0 < m) {r : ℝ} (hr : 1 / 2 ≤ r) (hr1 : r ≤ 1)
    (t : ℝ) :
    min 1 (Real.pi * m) / 2 * ((1 - r) + |t|)
      ≤ ‖((1 - r : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * ((r * m : ℝ) : ℂ) * (t : ℂ) * Complex.I‖ := by
  set z : ℂ := ((1 - r : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * ((r * m : ℝ) : ℂ) * (t : ℂ) * Complex.I
    with hz
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hre : z.re = 1 - r := by simp [hz]
  have him : z.im = 2 * Real.pi * (r * m) * t := by simp [hz]
  have hrez : (1 - r) ≤ ‖z‖ := by rw [← hre]; exact Complex.re_le_norm _
  have himz : Real.pi * m * |t| ≤ ‖z‖ := by
    have h4 : |z.im| = 2 * Real.pi * (r * m) * |t| := by
      rw [him, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi * (r * m))]
    have h6 : Real.pi * m * |t| ≤ 2 * Real.pi * (r * m) * |t| := by
      have h7 := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ r - 1 / 2)
        (mul_nonneg Real.pi_pos.le hm.le)) (abs_nonneg t)
      nlinarith
    calc Real.pi * m * |t| ≤ 2 * Real.pi * (r * m) * |t| := h6
      _ = |z.im| := h4.symm
      _ ≤ ‖z‖ := Complex.abs_im_le_norm _
  have hmin1 : min 1 (Real.pi * m) ≤ 1 := min_le_left _ _
  have hmin2 : min 1 (Real.pi * m) ≤ Real.pi * m := min_le_right _ _
  have h1r : 0 ≤ 1 - r := by linarith
  calc min 1 (Real.pi * m) / 2 * ((1 - r) + |t|)
      = (min 1 (Real.pi * m) * (1 - r) + min 1 (Real.pi * m) * |t|) / 2 := by ring
    _ ≤ ((1 - r) + Real.pi * m * |t|) / 2 := by
        have ha : min 1 (Real.pi * m) * (1 - r) ≤ 1 * (1 - r) :=
          mul_le_mul_of_nonneg_right hmin1 h1r
        have hb : min 1 (Real.pi * m) * |t| ≤ Real.pi * m * |t| :=
          mul_le_mul_of_nonneg_right hmin2 (abs_nonneg t)
        rw [one_mul] at ha
        linarith
    _ ≤ ‖z‖ := by linarith


theorem exists_bound_pole_correction_near {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : MemLp id 2 μ) (hm : 0 < ∫ x, x ∂μ) :
    ∃ δ > 0, ∃ C : ℝ, ∀ r : ℝ, 1 / 2 ≤ r → r < 1 → ∀ t : ℝ, |t| ≤ δ →
      ‖(1 - (r : ℂ) * charFun μ (-(2 * Real.pi * t)))⁻¹
        - (((1 - r : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * (((r * (∫ x, x ∂μ)) : ℝ) : ℂ)
            * (t : ℂ) * Complex.I)⁻¹‖ ≤ C := by
  set m : ℝ := ∫ x, x ∂μ with hmdef
  obtain ⟨δ₁, hδ₁, K, hK, hq⟩ := exists_norm_one_sub_charFun_add_le hint
  obtain ⟨δ₂, hδ₂, hlow1⟩ := exists_le_norm_one_sub_smul_charFun hint hm
  set c₁ : ℝ := min 1 (m / 4) / 2 with hc₁def
  set c₂ : ℝ := min 1 (Real.pi * m) / 2 with hc₂def
  have hc₁ : 0 < c₁ := by
    rw [hc₁def]
    have h : 0 < min 1 (m / 4) := lt_min one_pos (by positivity)
    linarith
  have hc₂ : 0 < c₂ := by
    rw [hc₂def]
    have h : 0 < min 1 (Real.pi * m) := lt_min one_pos (by positivity)
    linarith
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨min δ₁ δ₂ / (2 * Real.pi), by positivity, 4 * Real.pi ^ 2 * K / (c₁ * c₂),
    fun r hr hr1 t ht => ?_⟩
  have hr0 : (0 : ℝ) ≤ r := by linarith
  set u : ℝ := -(2 * Real.pi * t) with hu_def
  have habsu : |u| = 2 * Real.pi * |t| := by
    rw [hu_def, abs_neg, abs_mul, abs_of_pos h2π]
  have hu : |u| ≤ min δ₁ δ₂ := by
    rw [habsu]
    calc 2 * Real.pi * |t| ≤ 2 * Real.pi * (min δ₁ δ₂ / (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left ht h2π.le
      _ = min δ₁ δ₂ := by field_simp
  have hu1 : |u| ≤ δ₁ := le_trans hu (min_le_left _ _)
  have hu2 : |u| ≤ δ₂ := le_trans hu (min_le_right _ _)
  set d₁ : ℂ := 1 - (r : ℂ) * charFun μ u with hd₁def
  set d₂ : ℂ := ((1 - r : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * ((r * m : ℝ) : ℂ) * (t : ℂ) * Complex.I
    with hd₂def
  have hn1 : c₁ * ((1 - r) + |t|) ≤ ‖d₁‖ := by
    have habs : |t| ≤ |u| := by
      rw [habsu]; nlinarith [abs_nonneg t, Real.pi_gt_three]
    have hstep : c₁ * ((1 - r) + |t|) ≤ c₁ * ((1 - r) + |u|) :=
      mul_le_mul_of_nonneg_left (by linarith) hc₁.le
    exact le_trans hstep (hlow1 r hr hr1.le u hu2)
  have hn2 : c₂ * ((1 - r) + |t|) ≤ ‖d₂‖ := le_norm_model_denominator hm hr hr1.le t
  have hsum : 0 < (1 - r) + |t| := by
    have h0 : 0 < 1 - r := by linarith
    linarith [abs_nonneg t]
  have hd₁ne : d₁ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn1
    nlinarith
  have hd₂ne : d₂ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn2
    nlinarith
  have hdiff : d₂ - d₁ = -((r : ℂ) * (1 - charFun μ u + (m : ℂ) * (u : ℂ) * Complex.I)) := by
    rw [hd₁def, hd₂def, hu_def]
    push_cast
    ring
  have hnq : ‖d₂ - d₁‖ ≤ 4 * Real.pi ^ 2 * K * t ^ 2 := by
    rw [hdiff, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    have h1 : ‖1 - charFun μ u + (m : ℂ) * (u : ℂ) * Complex.I‖ ≤ K * u ^ 2 := hq u hu1
    have h2 : u ^ 2 = 4 * Real.pi ^ 2 * t ^ 2 := by rw [hu_def]; ring
    calc r * ‖1 - charFun μ u + (m : ℂ) * (u : ℂ) * Complex.I‖
        ≤ 1 * (K * u ^ 2) := mul_le_mul hr1.le h1 (norm_nonneg _) zero_le_one
      _ = 4 * Real.pi ^ 2 * K * t ^ 2 := by rw [one_mul, h2]; ring
  have hprod : c₁ * c₂ * t ^ 2 ≤ ‖d₁ * d₂‖ := by
    rw [norm_mul]
    have hle : t ^ 2 ≤ ((1 - r) + |t|) ^ 2 := by
      calc t ^ 2 = |t| ^ 2 := (sq_abs t).symm
        _ ≤ ((1 - r) + |t|) ^ 2 := pow_le_pow_left₀ (abs_nonneg t) (by linarith) 2
    calc c₁ * c₂ * t ^ 2 ≤ c₁ * c₂ * ((1 - r) + |t|) ^ 2 :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (c₁ * ((1 - r) + |t|)) * (c₂ * ((1 - r) + |t|)) := by ring
      _ ≤ ‖d₁‖ * ‖d₂‖ := mul_le_mul hn1 hn2 (by positivity) (norm_nonneg _)
  have hprodpos : 0 < ‖d₁ * d₂‖ := by
    rw [norm_mul]
    have h1 : 0 < ‖d₁‖ := by rw [norm_pos_iff]; exact hd₁ne
    have h2 : 0 < ‖d₂‖ := by rw [norm_pos_iff]; exact hd₂ne
    positivity
  rw [inv_sub_inv hd₁ne hd₂ne, norm_div, div_le_iff₀ hprodpos]
  calc ‖d₂ - d₁‖ ≤ 4 * Real.pi ^ 2 * K * t ^ 2 := hnq
    _ = 4 * Real.pi ^ 2 * K / (c₁ * c₂) * (c₁ * c₂ * t ^ 2) := by field_simp
    _ ≤ 4 * Real.pi ^ 2 * K / (c₁ * c₂) * ‖d₁ * d₂‖ :=
        mul_le_mul_of_nonneg_left hprod (by positivity)


theorem exists_bound_pole_correction_uniform {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Nonlattice μ) (hint : MemLp id 2 μ) (hm : 0 < ∫ x, x ∂μ) (T : ℝ) :
    ∃ r₀ : ℝ, 1 / 2 ≤ r₀ ∧ r₀ < 1 ∧ ∃ C : ℝ, ∀ r : ℝ, r₀ ≤ r → r < 1 → ∀ t : ℝ, |t| ≤ T →
      ‖(1 - (r : ℂ) * charFun μ (-(2 * Real.pi * t)))⁻¹
        - (((1 - r : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * (((r * (∫ x, x ∂μ)) : ℝ) : ℂ)
            * (t : ℂ) * Complex.I)⁻¹‖ ≤ C := by
  set m : ℝ := ∫ x, x ∂μ with hmdef
  obtain ⟨δ, hδ, C₁, hnear⟩ := exists_bound_pole_correction_near hint hm
  obtain ⟨c, hc, hann⟩ :=
    exists_pos_le_norm_one_sub_charFun hμ (show (0 : ℝ) < 2 * Real.pi * δ by positivity)
      (2 * Real.pi * T)
  set c₂ : ℝ := min 1 (Real.pi * m) / 2 with hc₂def
  have hc₂ : 0 < c₂ := by
    rw [hc₂def]
    have h : 0 < min 1 (Real.pi * m) := lt_min one_pos (by positivity)
    linarith
  have hcδ : (0 : ℝ) < c₂ * δ := by positivity
  refine ⟨max (1 / 2) (1 - c / 2), le_max_left _ _, max_lt (by norm_num) (by linarith),
    max C₁ (2 / c + 1 / (c₂ * δ)), fun r hr hr1 t ht => ?_⟩
  have hr12 : 1 / 2 ≤ r := le_trans (le_max_left _ _) hr
  by_cases hcase : |t| ≤ δ
  · exact le_trans (hnear r hr12 hr1 t hcase) (le_max_left _ _)
  · rw [not_le] at hcase
    have h1r : 1 - r ≤ c / 2 := by
      have h := le_trans (le_max_right _ _) hr
      linarith
    have h1r0 : (0 : ℝ) ≤ 1 - r := by linarith
    set u : ℝ := -(2 * Real.pi * t) with hu_def
    have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
    have habsu : |u| = 2 * Real.pi * |t| := by
      rw [hu_def, abs_neg, abs_mul, abs_of_pos h2π]
    have hcu : c ≤ ‖1 - charFun μ u‖ := by
      refine hann u ?_ ?_
      · rw [habsu]; exact mul_le_mul_of_nonneg_left ht h2π.le
      · rw [habsu]; exact mul_le_mul_of_nonneg_left hcase.le h2π.le
    set d₁ : ℂ := 1 - (r : ℂ) * charFun μ u with hd₁def
    set d₂ : ℂ := ((1 - r : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * ((r * m : ℝ) : ℂ) * (t : ℂ) * Complex.I
      with hd₂def
    have hn1 : c / 2 ≤ ‖d₁‖ := by
      have hAB : (1 : ℂ) - charFun μ u = d₁ - ((1 - r : ℝ) : ℂ) * charFun μ u := by
        rw [hd₁def]; push_cast; ring
      have hnc : ‖((1 - r : ℝ) : ℂ) * charFun μ u‖ ≤ 1 - r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1r0]
        calc (1 - r) * ‖charFun μ u‖ ≤ (1 - r) * 1 :=
              mul_le_mul_of_nonneg_left (norm_charFun_le_one _) h1r0
          _ = 1 - r := mul_one _
      have h := norm_sub_le d₁ (((1 - r : ℝ) : ℂ) * charFun μ u)
      rw [← hAB] at h
      linarith
    have hn2 : c₂ * δ ≤ ‖d₂‖ := by
      have h := le_norm_model_denominator hm hr12 hr1.le t
      have hstep : c₂ * δ ≤ c₂ * ((1 - r) + |t|) :=
        mul_le_mul_of_nonneg_left (by linarith) hc₂.le
      exact le_trans hstep h
    have hb1 : ‖d₁⁻¹‖ ≤ 2 / c := by
      rw [norm_inv]
      have hval : (c / 2)⁻¹ = 2 / c := by field_simp
      rw [← hval]
      exact inv_anti₀ (by positivity) hn1
    have hb2 : ‖d₂⁻¹‖ ≤ 1 / (c₂ * δ) := by
      rw [norm_inv]
      have hval : (c₂ * δ)⁻¹ = 1 / (c₂ * δ) := by field_simp
      rw [← hval]
      exact inv_anti₀ hcδ hn2
    calc ‖d₁⁻¹ - d₂⁻¹‖ ≤ ‖d₁⁻¹‖ + ‖d₂⁻¹‖ := norm_sub_le _ _
      _ ≤ 2 / c + 1 / (c₂ * δ) := add_le_add hb1 hb2
      _ ≤ max C₁ (2 / c + 1 / (c₂ * δ)) := le_max_right _ _


theorem tendsto_pole_correction {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Nonlattice μ)
    (hm : 0 < ∫ x, x ∂μ) {t : ℝ} (ht : t ≠ 0) :
    Filter.Tendsto (fun r : ℝ => (1 - (r : ℂ) * charFun μ (-(2 * Real.pi * t)))⁻¹
        - (((1 - r : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * (((r * (∫ x, x ∂μ)) : ℝ) : ℂ)
            * (t : ℂ) * Complex.I)⁻¹)
      (nhdsWithin 1 (Set.Iio 1))
      (nhds ((1 - charFun μ (-(2 * Real.pi * t)))⁻¹
        - (2 * (Real.pi : ℂ) * ((∫ x, x ∂μ : ℝ) : ℂ) * (t : ℂ) * Complex.I)⁻¹)) := by
  set m : ℝ := ∫ x, x ∂μ with hmdef
  have htne : -(2 * Real.pi * t) ≠ 0 := by simp [Real.pi_ne_zero, ht]
  have hd1 : (1 : ℂ) - charFun μ (-(2 * Real.pi * t)) ≠ 0 := by
    rw [sub_ne_zero]
    exact fun h => charFun_ne_one_of_nonlattice hμ htne h.symm
  have hd2 : 2 * (Real.pi : ℂ) * (m : ℂ) * (t : ℂ) * Complex.I ≠ 0 := by
    have h1 : (Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have h2 : (m : ℂ) ≠ 0 := by simpa using hm.ne'
    have h3 : (t : ℂ) ≠ 0 := by simpa using ht
    simp [h1, h2, h3, Complex.I_ne_zero]
  have hcont : ContinuousAt (fun r : ℝ => (1 - (r : ℂ) * charFun μ (-(2 * Real.pi * t)))⁻¹
      - (((1 - r : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * ((r * m : ℝ) : ℂ)
          * (t : ℂ) * Complex.I)⁻¹) 1 := by
    refine ContinuousAt.sub (ContinuousAt.inv₀ (by fun_prop) ?_)
      (ContinuousAt.inv₀ (by fun_prop) ?_)
    · simpa using hd1
    · push_cast
      simpa using hd2
  have h0 := hcont.tendsto
  have hval : (1 - ((1 : ℝ) : ℂ) * charFun μ (-(2 * Real.pi * t)))⁻¹
      - ((((1 : ℝ) - (1 : ℝ) : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * (((1 : ℝ) * m : ℝ) : ℂ)
          * (t : ℂ) * Complex.I)⁻¹
      = (1 - charFun μ (-(2 * Real.pi * t)))⁻¹
        - (2 * (Real.pi : ℂ) * (m : ℂ) * (t : ℂ) * Complex.I)⁻¹ := by
    push_cast
    norm_num
  rw [hval] at h0
  exact h0.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))




theorem le_norm_one_sub_smul_charFun (μ : Measure ℝ) [IsProbabilityMeasure μ] {r : ℝ}
    (hr0 : 0 ≤ r) (u : ℝ) : 1 - r ≤ ‖1 - (r : ℂ) * charFun μ u‖ := by
  have h1 : ‖(r : ℂ) * charFun μ u‖ ≤ r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    calc r * ‖charFun μ u‖ ≤ r * 1 := mul_le_mul_of_nonneg_left (norm_charFun_le_one _) hr0
      _ = r := mul_one r
  have h2 := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * charFun μ u)
  simp only [norm_one] at h2
  linarith


theorem le_norm_model_denominator_re {m : ℝ} (r : ℝ) (t : ℝ) :
    1 - r ≤ ‖((1 - r : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * ((r * m : ℝ) : ℂ) * (t : ℂ)
      * Complex.I‖ := by
  set z : ℂ := ((1 - r : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * ((r * m : ℝ) : ℂ) * (t : ℂ) * Complex.I
    with hz
  have hre : z.re = 1 - r := by simp [hz]
  rw [← hre]
  exact Complex.re_le_norm _


theorem integrable_fourier_mul_discounted_resolvent {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {w : ℝ → ℂ} (hw : Integrable w) (hFw : Integrable (𝓕 w)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (y : ℝ) :
    Integrable (fun t : ℝ => 𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I)
      * (1 - (r : ℂ) * charFun μ (-(2 * Real.pi * t)))⁻¹) := by
  have hFwc : Continuous (𝓕 w) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hw
  have h1r : (0 : ℝ) < 1 - r := by linarith
  have hne : ∀ t : ℝ, (1 : ℂ) - (r : ℂ) * charFun μ (-(2 * Real.pi * t)) ≠ 0 := by
    intro t h
    have hb := le_norm_one_sub_smul_charFun μ hr0 (-(2 * Real.pi * t))
    rw [h, norm_zero] at hb
    linarith
  have hexp : ∀ t : ℝ, ‖Complex.exp ((2 : ℂ) * Real.pi * t * y * Complex.I)‖ = 1 := by
    intro t
    have hcast : ((2 : ℂ) * Real.pi * t * y * Complex.I)
        = ((2 * Real.pi * t * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hcast, Complex.norm_exp_ofReal_mul_I]
  refine (hFw.norm.const_mul ((1 - r)⁻¹)).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
  · refine ((hFwc.mul (Complex.continuous_exp.comp (by fun_prop))).mul ?_).aestronglyMeasurable
    exact (continuous_const.sub (continuous_const.mul
      (continuous_charFun.comp (by fun_prop)))).inv₀ hne
  · rw [norm_mul, norm_mul, hexp t, mul_one, norm_inv]
    have hb : (‖(1 : ℂ) - (r : ℂ) * charFun μ (-(2 * Real.pi * t))‖)⁻¹ ≤ (1 - r)⁻¹ :=
      inv_anti₀ h1r (le_norm_one_sub_smul_charFun μ hr0 _)
    calc ‖𝓕 w t‖ * (‖(1 : ℂ) - (r : ℂ) * charFun μ (-(2 * Real.pi * t))‖)⁻¹
        ≤ ‖𝓕 w t‖ * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = (1 - r)⁻¹ * ‖𝓕 w t‖ := by ring


theorem integrable_fourier_mul_model_pole {w : ℝ → ℂ} (hw : Integrable w)
    (hFw : Integrable (𝓕 w)) {r : ℝ} (hr1 : r < 1) (m y : ℝ) :
    Integrable (fun t : ℝ => 𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I)
      * (((1 - r : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * ((r * m : ℝ) : ℂ) * (t : ℂ) * Complex.I)⁻¹) := by
  have hFwc : Continuous (𝓕 w) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hw
  have h1r : (0 : ℝ) < 1 - r := by linarith
  have hne : ∀ t : ℝ, ((1 - r : ℝ) : ℂ)
      + 2 * (Real.pi : ℂ) * ((r * m : ℝ) : ℂ) * (t : ℂ) * Complex.I ≠ 0 := by
    intro t h
    have hb := le_norm_model_denominator_re (m := m) r t
    rw [h, norm_zero] at hb
    linarith
  have hexp : ∀ t : ℝ, ‖Complex.exp ((2 : ℂ) * Real.pi * t * y * Complex.I)‖ = 1 := by
    intro t
    have hcast : ((2 : ℂ) * Real.pi * t * y * Complex.I)
        = ((2 * Real.pi * t * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hcast, Complex.norm_exp_ofReal_mul_I]
  refine (hFw.norm.const_mul ((1 - r)⁻¹)).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
  · refine ((hFwc.mul (Complex.continuous_exp.comp (by fun_prop))).mul ?_).aestronglyMeasurable
    exact (by fun_prop : Continuous fun t : ℝ => ((1 - r : ℝ) : ℂ)
      + 2 * (Real.pi : ℂ) * ((r * m : ℝ) : ℂ) * (t : ℂ) * Complex.I).inv₀ hne
  · rw [norm_mul, norm_mul, hexp t, mul_one, norm_inv]
    have hb : (‖((1 - r : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * ((r * m : ℝ) : ℂ)
        * (t : ℂ) * Complex.I‖)⁻¹ ≤ (1 - r)⁻¹ :=
      inv_anti₀ h1r (le_norm_model_denominator_re r t)
    calc ‖𝓕 w t‖ * (‖((1 - r : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * ((r * m : ℝ) : ℂ)
          * (t : ℂ) * Complex.I‖)⁻¹
        ≤ ‖𝓕 w t‖ * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = (1 - r)⁻¹ * ‖𝓕 w t‖ := by ring


theorem integral_fourier_discounted_resolvent_eq_add {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {w : ℝ → ℂ} (hw : Integrable w) (hFw : Integrable (𝓕 w)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (m y : ℝ) :
    ∫ t : ℝ, 𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I)
        * (1 - (r : ℂ) * charFun μ (-(2 * Real.pi * t)))⁻¹
      = (∫ t : ℝ, 𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I)
          * ((1 - (r : ℂ) * charFun μ (-(2 * Real.pi * t)))⁻¹
            - (((1 - r : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * ((r * m : ℝ) : ℂ)
                * (t : ℂ) * Complex.I)⁻¹))
        + ∫ t : ℝ, 𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I)
            * (((1 - r : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * ((r * m : ℝ) : ℂ)
                * (t : ℂ) * Complex.I)⁻¹ := by
  have hA := integrable_fourier_mul_discounted_resolvent (μ := μ) hw hFw hr0 hr1 y
  have hB := integrable_fourier_mul_model_pole hw hFw hr1 m y
  have hpt : ∀ t : ℝ, 𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I)
      * ((1 - (r : ℂ) * charFun μ (-(2 * Real.pi * t)))⁻¹
        - (((1 - r : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * ((r * m : ℝ) : ℂ) * (t : ℂ) * Complex.I)⁻¹)
      = 𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I)
          * (1 - (r : ℂ) * charFun μ (-(2 * Real.pi * t)))⁻¹
        - 𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I)
          * (((1 - r : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * ((r * m : ℝ) : ℂ)
              * (t : ℂ) * Complex.I)⁻¹ := by
    intro t; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_sub hA hB]
  ring


theorem integrable_fourier_mul_pole_correction {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {w : ℝ → ℂ} (hw : Integrable w) (hFw : Integrable (𝓕 w)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (m y : ℝ) :
    Integrable (fun t : ℝ => 𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I)
      * ((1 - (r : ℂ) * charFun μ (-(2 * Real.pi * t)))⁻¹
        - (((1 - r : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * ((r * m : ℝ) : ℂ)
            * (t : ℂ) * Complex.I)⁻¹)) := by
  have hA := integrable_fourier_mul_discounted_resolvent (μ := μ) hw hFw hr0 hr1 y
  have hB := integrable_fourier_mul_model_pole hw hFw hr1 m y
  refine (hA.sub hB).congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [Pi.sub_apply]
  ring


theorem tendsto_integral_fourier_pole_correction {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Nonlattice μ) (hint : MemLp id 2 μ) (hm : 0 < ∫ x, x ∂μ)
    {w : ℝ → ℂ} {T : ℝ} (hw : Integrable w) (hFw : Integrable (𝓕 w))
    (hT : ∀ t : ℝ, T < |t| → 𝓕 w t = 0) (y : ℝ) :
    Filter.Tendsto (fun r : ℝ => ∫ t : ℝ, 𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I)
        * ((1 - (r : ℂ) * charFun μ (-(2 * Real.pi * t)))⁻¹
          - (((1 - r : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * (((r * (∫ x, x ∂μ)) : ℝ) : ℂ)
              * (t : ℂ) * Complex.I)⁻¹))
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (∫ t : ℝ, 𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I)
        * ((1 - charFun μ (-(2 * Real.pi * t)))⁻¹
          - (2 * (Real.pi : ℂ) * ((∫ x, x ∂μ : ℝ) : ℂ) * (t : ℂ) * Complex.I)⁻¹))) := by
  obtain ⟨r₀, hr₀half, hr₀one, C, hC⟩ := exists_bound_pole_correction_uniform hμ hint hm T
  have hev0 : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio (1 : ℝ)), r₀ ≤ r :=
    ((eventually_gt_nhds hr₀one).filter_mono nhdsWithin_le_nhds).mono fun r hr => hr.le
  have hev1 : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio (1 : ℝ)), r < 1 := eventually_mem_nhdsWithin
  have hevpos : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio (1 : ℝ)), 0 ≤ r :=
    ((eventually_gt_nhds (by linarith : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds).mono
      fun r hr => hr.le
  refine tendsto_integral_filter_of_dominated_convergence (fun t => |C| * ‖𝓕 w t‖) ?_ ?_
    (hFw.norm.const_mul _) ?_
  · filter_upwards [hevpos, hev1] with r hr0 hr1
    exact (integrable_fourier_mul_pole_correction (μ := μ) hw hFw hr0 hr1 _ y).1
  · filter_upwards [hev0, hev1] with r hr hr1
    refine Filter.Eventually.of_forall fun t => ?_
    by_cases hband : |t| ≤ T
    · have hb := hC r hr hr1 t hband
      have hexp : ‖Complex.exp ((2 : ℂ) * Real.pi * t * y * Complex.I)‖ = 1 := by
        have hcast : ((2 : ℂ) * Real.pi * t * y * Complex.I)
            = ((2 * Real.pi * t * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hcast, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, hexp, mul_one]
      calc ‖𝓕 w t‖ * ‖(1 - (r : ℂ) * charFun μ (-(2 * Real.pi * t)))⁻¹
            - (((1 - r : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * (((r * (∫ x, x ∂μ)) : ℝ) : ℂ)
                * (t : ℂ) * Complex.I)⁻¹‖
          ≤ ‖𝓕 w t‖ * |C| :=
            mul_le_mul_of_nonneg_left (hb.trans (le_abs_self C)) (norm_nonneg _)
        _ = |C| * ‖𝓕 w t‖ := by ring
    · rw [not_le] at hband
      rw [hT t hband]
      simp
  · have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
    filter_upwards [h0] with t ht
    exact (tendsto_pole_correction hμ hm ht).const_mul _




theorem summable_and_tsum_eq_of_tendsto_tsum_pow_mul {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hsum : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun n => r ^ n * a n)
    {L : ℝ} (hL : Filter.Tendsto (fun r : ℝ => ∑' n, r ^ n * a n)
      (nhdsWithin 1 (Set.Iio 1)) (nhds L)) :
    Summable a ∧ ∑' n, a n = L := by
  have hpos : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio (1 : ℝ)), 0 ≤ r :=
    ((eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds).mono
      fun r hr => hr.le
  have hlt : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio (1 : ℝ)), r < 1 := eventually_mem_nhdsWithin
  have hpartial : ∀ N : ℕ, ∑ n ∈ Finset.range N, a n ≤ L := by
    intro N
    have h1 : Filter.Tendsto (fun r : ℝ => ∑ n ∈ Finset.range N, r ^ n * a n)
        (nhdsWithin 1 (Set.Iio (1 : ℝ))) (nhds (∑ n ∈ Finset.range N, a n)) := by
      have hc : Continuous fun r : ℝ => ∑ n ∈ Finset.range N, r ^ n * a n := by fun_prop
      have h2 := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      simpa using h2
    refine le_of_tendsto_of_tendsto h1 hL ?_
    filter_upwards [hpos, hlt] with r hr0 hr1
    exact (hsum r hr0 hr1).sum_le_tsum _ (fun i _ => mul_nonneg (pow_nonneg hr0 i) (ha i))
  have hsa : Summable a := summable_of_sum_range_le ha hpartial
  refine ⟨hsa, le_antisymm (hsa.tsum_le_of_sum_range_le hpartial) ?_⟩
  refine le_of_tendsto hL ?_
  filter_upwards [hpos, hlt] with r hr0 hr1
  refine (hsum r hr0 hr1).tsum_le_tsum (fun n => ?_) hsa
  calc r ^ n * a n ≤ 1 * a n :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hr0 hr1.le) (ha n)
    _ = a n := one_mul _




theorem summable_pow_mul_integral_comp_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {v : ℝ → ℝ} {B : ℝ} (hv0 : ∀ x, 0 ≤ v x) (hB : ∀ x, v x ≤ B) (hvc : Continuous v)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (y : ℝ) :
    Summable fun n => r ^ n * ∫ z, v (y - z) ∂(convPow μ n) := by
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun z : ℝ => v (y - z)) (convPow μ n) := fun n =>
    (hvc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hint : ∀ n : ℕ, Integrable (fun z : ℝ => v (y - z)) (convPow μ n) := by
    intro n
    refine (integrable_const B).mono' (hmeas n) (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (hv0 _)]
    exact hB _
  have hle : ∀ n : ℕ, ∫ z, v (y - z) ∂(convPow μ n) ≤ B := by
    intro n
    have h1 := integral_mono (hint n) (integrable_const B) (fun z => hB (y - z))
    simpa using h1
  have hnn : ∀ n : ℕ, 0 ≤ ∫ z, v (y - z) ∂(convPow μ n) := fun n =>
    integral_nonneg fun z => hv0 _
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg hr0 n) (hnn n)) (fun n => ?_)
    ((summable_geometric_of_lt_one hr0 hr1).mul_left B)
  calc r ^ n * ∫ z, v (y - z) ∂(convPow μ n) ≤ r ^ n * B :=
        mul_le_mul_of_nonneg_left (hle n) (pow_nonneg hr0 n)
    _ = B * r ^ n := by ring


theorem ofReal_tsum_pow_mul_integral_comp_sub_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {v : ℝ → ℝ} {B : ℝ} (hv0 : ∀ x, 0 ≤ v x) (hB : ∀ x, v x ≤ B) (hvc : Continuous v)
    (hvi : Integrable v) (hFv : Integrable (𝓕 fun x => ((v x : ℝ) : ℂ)))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (y : ℝ) :
    ((∑' n, r ^ n * ∫ z, v (y - z) ∂(convPow μ n) : ℝ) : ℂ)
      = ∫ t : ℝ, 𝓕 (fun x => ((v x : ℝ) : ℂ)) t
          * Complex.exp (2 * Real.pi * t * y * Complex.I)
          * (1 - (r : ℂ) * charFun μ (-(2 * Real.pi * t)))⁻¹ := by
  have hwc : Continuous (fun x => ((v x : ℝ) : ℂ)) := Complex.continuous_ofReal.comp hvc
  have hwi : Integrable (fun x => ((v x : ℝ) : ℂ)) := hvi.ofReal
  have hsummable := summable_pow_mul_integral_comp_sub (μ := μ) hv0 hB hvc hr0 hr1 y
  have hpartial : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, (r : ℂ) ^ n * ∫ z, ((v (y - z) : ℝ) : ℂ) ∂(convPow μ n)
      = ((∑ n ∈ Finset.range N, r ^ n * ∫ z, v (y - z) ∂(convPow μ n) : ℝ) : ℂ) := by
    intro N
    push_cast
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    exact integral_ofReal
  have h1 := tendsto_sum_pow_integral_comp_sub (μ := μ) hwc hwi hFv hr0 hr1 y
  rw [funext hpartial] at h1
  have h2 : Filter.Tendsto
      (fun N : ℕ => ((∑ n ∈ Finset.range N, r ^ n * ∫ z, v (y - z) ∂(convPow μ n) : ℝ) : ℂ))
      Filter.atTop
      (nhds ((∑' n, r ^ n * ∫ z, v (y - z) ∂(convPow μ n) : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hsummable.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique h2 h1


theorem summable_integral_comp_sub_and_tsum_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Nonlattice μ) (hint : MemLp id 2 μ) (hm : 0 < ∫ x, x ∂μ)
    {v : ℝ → ℝ} {B T : ℝ} (hv0 : ∀ x, 0 ≤ v x) (hB : ∀ x, v x ≤ B) (hvc : Continuous v)
    (hvi : Integrable v) (hFv : Integrable (𝓕 fun x => ((v x : ℝ) : ℂ)))
    (hT : ∀ t : ℝ, T < |t| → 𝓕 (fun x => ((v x : ℝ) : ℂ)) t = 0) (y : ℝ) :
    Summable (fun n => ∫ z, v (y - z) ∂(convPow μ n)) ∧
      ∑' n, ∫ z, v (y - z) ∂(convPow μ n)
        = (∫ t : ℝ, 𝓕 (fun x => ((v x : ℝ) : ℂ)) t
            * Complex.exp (2 * Real.pi * t * y * Complex.I)
            * ((1 - charFun μ (-(2 * Real.pi * t)))⁻¹
              - (2 * (Real.pi : ℂ) * ((∫ x, x ∂μ : ℝ) : ℂ) * (t : ℂ) * Complex.I)⁻¹)).re
          + (∫ x in Set.Iio y, v x) / (∫ x, x ∂μ) := by
  set m : ℝ := ∫ x, x ∂μ with hmdef
  set w : ℝ → ℂ := fun x => ((v x : ℝ) : ℂ) with hwdef
  have hwc : Continuous w := Complex.continuous_ofReal.comp hvc
  have hwi : Integrable w := hvi.ofReal
  have hpos : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio (1 : ℝ)), 0 ≤ r :=
    ((eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds).mono
      fun r hr => hr.le
  have hlt : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio (1 : ℝ)), r < 1 := eventually_mem_nhdsWithin
  have hlimC := (tendsto_integral_fourier_pole_correction hμ hint hm hwi hFv hT y).add
    (tendsto_integral_fourier_model_pole hwc hwi hFv hm y)
  have heq : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio (1 : ℝ)),
      ((∑' n, r ^ n * ∫ z, v (y - z) ∂(convPow μ n) : ℝ) : ℂ)
        = (∫ t : ℝ, 𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I)
            * ((1 - (r : ℂ) * charFun μ (-(2 * Real.pi * t)))⁻¹
              - (((1 - r : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * ((r * m : ℝ) : ℂ)
                  * (t : ℂ) * Complex.I)⁻¹))
          + ∫ t : ℝ, 𝓕 w t * Complex.exp (2 * Real.pi * t * y * Complex.I)
              * (((1 - r : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * ((r * m : ℝ) : ℂ)
                  * (t : ℂ) * Complex.I)⁻¹ := by
    filter_upwards [hpos, hlt] with r hr0 hr1
    rw [ofReal_tsum_pow_mul_integral_comp_sub_eq hv0 hB hvc hvi hFv hr0 hr1 y,
      integral_fourier_discounted_resolvent_eq_add hwi hFv hr0 hr1 m y]
  have hlim : Filter.Tendsto
      (fun r : ℝ => ((∑' n, r ^ n * ∫ z, v (y - z) ∂(convPow μ n) : ℝ) : ℂ))
      (nhdsWithin 1 (Set.Iio (1 : ℝ))) (nhds _) := (Filter.tendsto_congr' heq).mpr hlimC
  have hlimR : Filter.Tendsto (fun r : ℝ => ∑' n, r ^ n * ∫ z, v (y - z) ∂(convPow μ n))
      (nhdsWithin 1 (Set.Iio (1 : ℝ))) (nhds _) :=
    ((Complex.continuous_re.tendsto _).comp hlim).congr fun r => by simp
  obtain ⟨hs, hval⟩ := summable_and_tsum_eq_of_tendsto_tsum_pow_mul
    (fun n => integral_nonneg fun z => hv0 _)
    (fun r hr0 hr1 => summable_pow_mul_integral_comp_sub (μ := μ) hv0 hB hvc hr0 hr1 y)
    hlimR
  refine ⟨hs, ?_⟩
  rw [hval]
  have hIio : (∫ x in Set.Iio y, w x) = ((∫ x in Set.Iio y, v x : ℝ) : ℂ) := integral_ofReal
  rw [Complex.add_re, hIio]
  congr 1
  simp
  ring




theorem tendsto_integral_mul_exp_cocompact (g : ℝ → ℂ) :
    Filter.Tendsto (fun y : ℝ => ∫ t : ℝ, g t * Complex.exp (2 * Real.pi * t * y * Complex.I))
      (Filter.cocompact ℝ) (nhds 0) := by
  have hrw : ∀ y : ℝ, (∫ t : ℝ, g t * Complex.exp (2 * Real.pi * t * y * Complex.I))
      = 𝓕 g (-y) := by
    intro y
    rw [Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [Real.inner_apply, smul_eq_mul]
    have hce : Complex.exp (((-2 * Real.pi * (t * -y) : ℝ) : ℂ) * Complex.I)
        = Complex.exp (2 * Real.pi * t * y * Complex.I) := by
      congr 1; push_cast; ring
    rw [hce]; ring
  have hneg : Filter.Tendsto (fun y : ℝ => -y) (Filter.cocompact ℝ) (Filter.cocompact ℝ) := by
    rw [cocompact_eq_atBot_atTop]
    exact Filter.tendsto_sup.2 ⟨Filter.tendsto_neg_atBot_atTop.mono_right le_sup_right,
      Filter.tendsto_neg_atTop_atBot.mono_right le_sup_left⟩
  simp only [hrw]
  exact (Real.zero_at_infty_fourier _).comp hneg


theorem tendsto_tsum_integral_comp_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Nonlattice μ) (hint : MemLp id 2 μ) (hm : 0 < ∫ x, x ∂μ)
    {v : ℝ → ℝ} {B T : ℝ} (hv0 : ∀ x, 0 ≤ v x) (hB : ∀ x, v x ≤ B) (hvc : Continuous v)
    (hvi : Integrable v) (hFv : Integrable (𝓕 fun x => ((v x : ℝ) : ℂ)))
    (hT : ∀ t : ℝ, T < |t| → 𝓕 (fun x => ((v x : ℝ) : ℂ)) t = 0) :
    Filter.Tendsto (fun y : ℝ => ∑' n, ∫ z, v (y - z) ∂(convPow μ n)) Filter.atTop
      (nhds ((∫ x, v x) / (∫ x, x ∂μ))) := by
  set m : ℝ := ∫ x, x ∂μ with hmdef
  set w : ℝ → ℂ := fun x => ((v x : ℝ) : ℂ) with hwdef
  set D : ℝ → ℂ := fun t => (1 - charFun μ (-(2 * Real.pi * t)))⁻¹
    - (2 * (Real.pi : ℂ) * (m : ℂ) * (t : ℂ) * Complex.I)⁻¹ with hD
  have hRL : Filter.Tendsto (fun y : ℝ => (∫ t : ℝ, 𝓕 w t
      * Complex.exp (2 * Real.pi * t * y * Complex.I) * D t).re) Filter.atTop (nhds 0) := by
    have hshape : ∀ y : ℝ, (∫ t : ℝ, 𝓕 w t
        * Complex.exp (2 * Real.pi * t * y * Complex.I) * D t)
        = ∫ t : ℝ, (𝓕 w t * D t) * Complex.exp (2 * Real.pi * t * y * Complex.I) := by
      intro y
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      ring
    have h1 : Filter.Tendsto (fun y : ℝ => ∫ t : ℝ, 𝓕 w t
        * Complex.exp (2 * Real.pi * t * y * Complex.I) * D t) Filter.atTop (nhds 0) := by
      simp only [hshape]
      exact (tendsto_integral_mul_exp_cocompact (fun t => 𝓕 w t * D t)).mono_left
        (by rw [cocompact_eq_atBot_atTop]; exact le_sup_right)
    have h2 := (Complex.continuous_re.tendsto _).comp h1
    simp only [Complex.zero_re] at h2
    exact h2
  have hmass : Filter.Tendsto (fun y : ℝ => (∫ x in Set.Iio y, v x) / m) Filter.atTop
      (nhds ((∫ x, v x) / m)) := by
    have h := (aecover_Iio (l := Filter.atTop) (b := id)
      Filter.tendsto_id).integral_tendsto_of_countably_generated hvi
    exact h.div_const m
  have hsum := hRL.add hmass
  rw [zero_add] at hsum
  refine hsum.congr fun y => ?_
  exact ((summable_integral_comp_sub_and_tsum_eq hμ hint hm hv0 hB hvc hvi hFv hT y).2).symm




theorem norm_le_integral_norm_fourier {w : ℝ → ℂ} (hwc : Continuous w) (hw : Integrable w)
    (hFw : Integrable (𝓕 w)) (x : ℝ) : ‖w x‖ ≤ ∫ t : ℝ, ‖𝓕 w t‖ := by
  have hexp : ∀ t : ℝ, ‖Complex.exp ((2 : ℂ) * Real.pi * t * x * Complex.I)‖ = 1 := by
    intro t
    have hcast : ((2 : ℂ) * Real.pi * t * x * Complex.I)
        = ((2 * Real.pi * t * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hcast, Complex.norm_exp_ofReal_mul_I]
  calc ‖w x‖ = ‖∫ t : ℝ, 𝓕 w t * Complex.exp (2 * Real.pi * t * x * Complex.I)‖ := by
        rw [eq_integral_fourier_mul_exp hwc hw hFw x]
    _ ≤ ∫ t : ℝ, ‖𝓕 w t * Complex.exp (2 * Real.pi * t * x * Complex.I)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ t : ℝ, ‖𝓕 w t‖ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        beta_reduce
        rw [norm_mul, hexp t, mul_one]


theorem integrable_comp_sub_of_bounded {ν : Measure ℝ} [IsFiniteMeasure ν] {w : ℝ → ℂ} {B : ℝ}
    (hwc : Continuous w) (hB : ∀ x, ‖w x‖ ≤ B) (y : ℝ) :
    Integrable (fun z : ℝ => w (y - z)) ν := by
  refine (integrable_const B).mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
  · exact (hwc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact hB _




theorem fourier_const_mul (c : ℂ) (f : ℝ → ℂ) (t : ℝ) :
    𝓕 (fun x => c * f x) t = c * 𝓕 f t := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [Real.inner_apply, smul_eq_mul]
  ring


theorem fourier_zero_eq_integral (f : ℝ → ℂ) : 𝓕 f 0 = ∫ x : ℝ, f x := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp


theorem fourier_sub_const_mul {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (c : ℂ)
    (t : ℝ) : 𝓕 (fun x => f x - c * g x) t = 𝓕 f t - c * 𝓕 g t := by
  have hrw : (fun x => f x - c * g x) = f + fun x => (-c) * g x := by
    funext x
    simp only [Pi.add_apply, neg_mul]
    ring
  have hadd : 𝓕 (f + fun x => (-c) * g x) = 𝓕 f + 𝓕 (fun x => (-c) * g x) :=
    VectorFourier.fourierIntegral_add Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
      (hg.const_mul (-c))
  rw [hrw, congrFun hadd t]
  simp only [Pi.add_apply]
  rw [fourier_const_mul]
  ring


theorem fourier_sub_ref_kernel {w κ : ℝ → ℂ} {Tw Tκ Lw Lκ : ℝ}
    (hwi : Integrable w) (hκi : Integrable κ)
    (hwT : ∀ t : ℝ, Tw < |t| → 𝓕 w t = 0) (hκT : ∀ t : ℝ, Tκ < |t| → 𝓕 κ t = 0)
    (hwL : ∀ t : ℝ, ‖𝓕 w t - 𝓕 w 0‖ ≤ Lw * |t|)
    (hκL : ∀ t : ℝ, ‖𝓕 κ t - 𝓕 κ 0‖ ≤ Lκ * |t|)
    (hκ0 : (∫ x : ℝ, κ x) ≠ 0) :
    (∀ t : ℝ, max Tw Tκ < |t| →
        𝓕 (fun x => w x - ((∫ x : ℝ, w x) / (∫ x : ℝ, κ x)) * κ x) t = 0)
      ∧ (∀ t : ℝ, ‖𝓕 (fun x => w x - ((∫ x : ℝ, w x) / (∫ x : ℝ, κ x)) * κ x) t‖
          ≤ (Lw + ‖(∫ x : ℝ, w x) / (∫ x : ℝ, κ x)‖ * Lκ) * |t|) := by
  set c : ℂ := (∫ x : ℝ, w x) / (∫ x : ℝ, κ x) with hc
  have hsplit : ∀ t : ℝ, 𝓕 (fun x => w x - c * κ x) t = 𝓕 w t - c * 𝓕 κ t :=
    fun t => fourier_sub_const_mul hwi hκi c t
  have hzero : 𝓕 (fun x => w x - c * κ x) 0 = 0 := by
    rw [hsplit 0, fourier_zero_eq_integral, fourier_zero_eq_integral, hc]
    field_simp
    ring
  refine ⟨fun t ht => ?_, fun t => ?_⟩
  · rw [hsplit t, hwT t (lt_of_le_of_lt (le_max_left _ _) ht),
      hκT t (lt_of_le_of_lt (le_max_right _ _) ht)]
    ring
  · have hrw : 𝓕 (fun x => w x - c * κ x) t
        = (𝓕 w t - 𝓕 w 0) - c * (𝓕 κ t - 𝓕 κ 0) := by
      have h0 := hzero
      rw [hsplit 0] at h0
      rw [hsplit t]
      linear_combination h0
    rw [hrw]
    calc ‖(𝓕 w t - 𝓕 w 0) - c * (𝓕 κ t - 𝓕 κ 0)‖
        ≤ ‖𝓕 w t - 𝓕 w 0‖ + ‖c * (𝓕 κ t - 𝓕 κ 0)‖ := norm_sub_le _ _
      _ = ‖𝓕 w t - 𝓕 w 0‖ + ‖c‖ * ‖𝓕 κ t - 𝓕 κ 0‖ := by rw [norm_mul]
      _ ≤ Lw * |t| + ‖c‖ * (Lκ * |t|) := by
          gcongr
          · exact hwL t
          · exact hκL t
      _ = (Lw + ‖c‖ * Lκ) * |t| := by ring


theorem tendsto_sum_integral_comp_sub_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {w : ℝ → ℂ} {κ : ℝ → ℝ} {Bw Bκ : ℝ} (hwc : Continuous w) (hwB : ∀ x, ‖w x‖ ≤ Bw)
    (hκc : Continuous κ) (hκB : ∀ x, ‖((κ x : ℝ) : ℂ)‖ ≤ Bκ)
    (c : ℂ) (y : ℝ) {Sy : ℂ}
    (hS : Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, ∫ z, w (y - z) ∂(convPow μ n))
      Filter.atTop (nhds Sy))
    (hsum : Summable fun n => ∫ z, κ (y - z) ∂(convPow μ n)) :
    Filter.Tendsto (fun N => ∑ n ∈ Finset.range N,
        ∫ z, (w (y - z) - c * ((κ (y - z) : ℝ) : ℂ)) ∂(convPow μ n))
      Filter.atTop
      (nhds (Sy - c * ((∑' n, ∫ z, κ (y - z) ∂(convPow μ n) : ℝ) : ℂ))) := by
  have hκ'c : Continuous (fun x : ℝ => ((κ x : ℝ) : ℂ)) := Complex.continuous_ofReal.comp hκc
  have hterm : ∀ n : ℕ, ∫ z, (w (y - z) - c * ((κ (y - z) : ℝ) : ℂ)) ∂(convPow μ n)
      = (∫ z, w (y - z) ∂(convPow μ n))
        - c * ((∫ z, κ (y - z) ∂(convPow μ n) : ℝ) : ℂ) := by
    intro n
    have h1 : Integrable (fun z : ℝ => w (y - z)) (convPow μ n) :=
      integrable_comp_sub_of_bounded hwc hwB y
    have h2 : Integrable (fun z : ℝ => ((κ (y - z) : ℝ) : ℂ)) (convPow μ n) :=
      integrable_comp_sub_of_bounded hκ'c hκB y
    rw [integral_sub h1 (h2.const_mul c), integral_const_mul]
    congr 2
    exact integral_ofReal
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N,
      ∫ z, (w (y - z) - c * ((κ (y - z) : ℝ) : ℂ)) ∂(convPow μ n)
      = (∑ n ∈ Finset.range N, ∫ z, w (y - z) ∂(convPow μ n))
        - c * ((∑ n ∈ Finset.range N, ∫ z, κ (y - z) ∂(convPow μ n) : ℝ) : ℂ) := by
    intro N
    rw [Finset.sum_congr rfl (fun n _ => hterm n), Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 2
    push_cast
    rfl
  simp only [hpart]
  refine hS.sub (Filter.Tendsto.const_mul c ?_)
  exact (Complex.continuous_ofReal.tendsto _).comp hsum.hasSum.tendsto_sum_nat


theorem tendsto_of_tendsto_sum_integral_comp_sub_bandlimited {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Nonlattice μ) (hint : MemLp id 2 μ) (hm : 0 < ∫ x, x ∂μ)
    {κ : ℝ → ℝ} {Bκ Tκ Lκ : ℝ} (hκ0 : ∀ x, 0 ≤ κ x) (hκB : ∀ x, κ x ≤ Bκ)
    (hκc : Continuous κ) (hκi : Integrable κ)
    (hFκ : Integrable (𝓕 fun x => ((κ x : ℝ) : ℂ)))
    (hκT : ∀ t : ℝ, Tκ < |t| → 𝓕 (fun x => ((κ x : ℝ) : ℂ)) t = 0)
    (hκL : ∀ t : ℝ, ‖𝓕 (fun x => ((κ x : ℝ) : ℂ)) t
        - 𝓕 (fun x => ((κ x : ℝ) : ℂ)) 0‖ ≤ Lκ * |t|)
    (hLκ0 : 0 ≤ Lκ) (hκpos : 0 < ∫ x, κ x)
    {w : ℝ → ℂ} {Tw Lw : ℝ} (hwc : Continuous w) (hwi : Integrable w)
    (hFw : Integrable (𝓕 w)) (hwT : ∀ t : ℝ, Tw < |t| → 𝓕 w t = 0)
    (hwL : ∀ t : ℝ, ‖𝓕 w t - 𝓕 w 0‖ ≤ Lw * |t|) (hLw0 : 0 ≤ Lw)
    {S : ℝ → ℂ}
    (hS : ∀ y : ℝ, Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range N, ∫ z, w (y - z) ∂(convPow μ n))
      Filter.atTop (nhds (S y))) :
    Filter.Tendsto S Filter.atTop (nhds ((∫ x, w x) / ((∫ x, x ∂μ : ℝ) : ℂ))) := by
  have hκ'c : Continuous (fun x : ℝ => ((κ x : ℝ) : ℂ)) := Complex.continuous_ofReal.comp hκc
  have hκ'i : Integrable (fun x : ℝ => ((κ x : ℝ) : ℂ)) := hκi.ofReal
  have hIκ : (∫ x : ℝ, ((κ x : ℝ) : ℂ)) = ((∫ x : ℝ, κ x : ℝ) : ℂ) := integral_ofReal
  have hIκ0 : (∫ x : ℝ, ((κ x : ℝ) : ℂ)) ≠ 0 := by
    rw [hIκ]
    simpa using hκpos.ne'
  obtain ⟨hvT, hvL⟩ := fourier_sub_ref_kernel (Tw := Tw) (Tκ := Tκ) (Lw := Lw) (Lκ := Lκ)
    hwi hκ'i hwT hκT hwL hκL hIκ0
  set c : ℂ := (∫ x : ℝ, w x) / (∫ x : ℝ, ((κ x : ℝ) : ℂ)) with hcdef
  have hvc : Continuous (fun x : ℝ => w x - c * ((κ x : ℝ) : ℂ)) :=
    hwc.sub (continuous_const.mul hκ'c)
  have hvi : Integrable (fun x : ℝ => w x - c * ((κ x : ℝ) : ℂ)) := hwi.sub (hκ'i.const_mul c)
  have hFvi : Integrable (𝓕 fun x : ℝ => w x - c * ((κ x : ℝ) : ℂ)) := by
    refine (hFw.sub (hFκ.const_mul c)).congr (Filter.Eventually.of_forall fun t => ?_)
    rw [fourier_sub_const_mul hwi hκ'i c t]
    simp only [Pi.sub_apply]
  have hwB : ∀ x, ‖w x‖ ≤ ∫ t : ℝ, ‖𝓕 w t‖ := norm_le_integral_norm_fourier hwc hwi hFw
  have hκ'B : ∀ x, ‖((κ x : ℝ) : ℂ)‖ ≤ Bκ := by
    intro x
    rw [Complex.norm_real, Real.norm_of_nonneg (hκ0 x)]
    exact hκB x
  have hκsum : ∀ y : ℝ, Summable fun n => ∫ z, κ (y - z) ∂(convPow μ n) := fun y =>
    (summable_integral_comp_sub_and_tsum_eq hμ hint hm hκ0 hκB hκc hκi hFκ hκT y).1
  have hSvlim : ∀ y : ℝ, Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
      ∫ z, (w (y - z) - c * ((κ (y - z) : ℝ) : ℂ)) ∂(convPow μ n)) Filter.atTop
      (nhds (S y - c * ((∑' n, ∫ z, κ (y - z) ∂(convPow μ n) : ℝ) : ℂ))) := fun y =>
    tendsto_sum_integral_comp_sub_sub hwc hwB hκc hκ'B c y (hS y) (hκsum y)
  have hzero := tendsto_zero_of_tendsto_sum_integral_comp_sub hμ hint hm hvc hvi hFvi
    (by positivity : (0 : ℝ) ≤ Lw + ‖c‖ * Lκ) hvT hvL hSvlim
  have hκser := tendsto_tsum_integral_comp_sub hμ hint hm hκ0 hκB hκc hκi hFκ hκT
  have hlim2 : Filter.Tendsto
      (fun y : ℝ => c * ((∑' n, ∫ z, κ (y - z) ∂(convPow μ n) : ℝ) : ℂ))
      Filter.atTop (nhds (c * (((∫ x : ℝ, κ x) / (∫ x : ℝ, x ∂μ) : ℝ) : ℂ))) :=
    ((Complex.continuous_ofReal.tendsto _).comp hκser).const_mul c
  have hfin := hzero.add hlim2
  rw [zero_add] at hfin
  have hval : c * (((∫ x : ℝ, κ x) / (∫ x : ℝ, x ∂μ) : ℝ) : ℂ)
      = (∫ x : ℝ, w x) / ((∫ x : ℝ, x ∂μ : ℝ) : ℂ) := by
    have hne : ((∫ x : ℝ, κ x : ℝ) : ℂ) ≠ 0 := by simpa using hκpos.ne'
    rw [hcdef, hIκ]
    push_cast
    field_simp
  rw [hval] at hfin
  refine hfin.congr fun y => ?_
  ring

end Renewal

end AbsorptionCutoff









open MeasureTheory
open scoped Convolution FourierTransform

namespace AbsorptionCutoff

namespace Renewal




theorem fourier_comp_mul_left (f : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    𝓕 (fun t => f (a * t)) ξ = (a⁻¹ : ℝ) • 𝓕 f (ξ / a) := by
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ha
  set g : ℝ → ℂ :=
    fun u => Complex.exp ((-2 * Real.pi * (inner ℝ u (ξ / a)) : ℝ) * Complex.I) • f u with hg
  rw [Real.fourier_eq', Real.fourier_eq']
  have h1 : ∀ v : ℝ,
      Complex.exp ((-2 * Real.pi * (inner ℝ v ξ) : ℝ) * Complex.I) • f (a * v) = g (a * v) := by
    intro v
    simp only [hg, RCLike.inner_apply, conj_trivial]
    congr 2
    push_cast
    field_simp
  have h2 := Measure.integral_comp_mul_left g a
  rw [integral_congr_ae (Filter.Eventually.of_forall h1), h2, abs_inv, abs_of_pos ha]


theorem fourier_comp_mul_left_eq_zero {f : ℝ → ℂ} {a T : ℝ} (ha : 0 < a)
    (hf : ∀ t : ℝ, T < |t| → 𝓕 f t = 0) {ξ : ℝ} (hξ : a * T < |ξ|) :
    𝓕 (fun t => f (a * t)) ξ = 0 := by
  rw [fourier_comp_mul_left f ha]
  have : T < |ξ / a| := by
    rw [abs_div, abs_of_pos ha, lt_div_iff₀ ha, mul_comm]
    exact hξ
  rw [hf _ this, smul_zero]


noncomputable def unitBox : ℝ → ℂ := Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => (1 : ℂ))

lemma integrable_unitBox : Integrable unitBox := by
  rw [unitBox]
  refine (integrable_indicator_iff measurableSet_Icc).2 ?_
  exact integrableOn_const (by simp) |>.mono_set (le_refl _)


theorem fourier_unitBox {t : ℝ} (ht : t ≠ 0) :
    𝓕 unitBox t = ((Real.sin (2 * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ) := by
  have hstep : 𝓕 unitBox t
      = ∫ x in (-1 : ℝ)..1,
          Complex.exp ((((-2 * Real.pi * t : ℝ)) : ℂ) * Complex.I * x) := by
    rw [Real.fourier_eq']
    simp only [Real.inner_apply, unitBox]
    have hpt : ∀ v : ℝ,
        Complex.exp ((-2 * Real.pi * (v * t) : ℝ) * Complex.I) •
            Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => (1 : ℂ)) v
          = Set.indicator (Set.Icc (-1 : ℝ) 1)
              (fun x : ℝ =>
                Complex.exp ((((-2 * Real.pi * t : ℝ)) : ℂ) * Complex.I * x)) v := by
      intro v
      by_cases hv : v ∈ Set.Icc (-1 : ℝ) 1
      · simp only [Set.indicator_of_mem hv, smul_eq_mul, mul_one]
        congr 1
        push_cast
        ring
      · simp [Set.indicator_of_notMem hv]
    simp only [hpt]
    rw [MeasureTheory.integral_indicator measurableSet_Icc,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hc : (((-2 * Real.pi * t : ℝ)) : ℂ) * Complex.I ≠ 0 := by
    refine mul_ne_zero ?_ Complex.I_ne_zero
    simpa using ht
  rw [hstep, integral_exp_mul_complex hc]
  set z : ℂ := ((2 * Real.pi * t : ℝ) : ℂ) with hz
  have h2 : ((-2 * Real.pi * t : ℝ) : ℂ) * Complex.I * ((1 : ℝ) : ℂ) = -z * Complex.I := by
    rw [hz]; push_cast; ring
  have h3 : ((-2 * Real.pi * t : ℝ) : ℂ) * Complex.I * ((-1 : ℝ) : ℂ) = z * Complex.I := by
    rw [hz]; push_cast; ring
  rw [h2, h3]
  
  have hA : Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)
      = 2 * Complex.sin z * (-Complex.I) := by
    have h := Complex.two_sin z
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination Complex.I * h
      + (Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * hI
  rw [hA, hz, ← Complex.ofReal_sin]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  push_cast
  field_simp


theorem fourier_unitBox_zero : 𝓕 unitBox 0 = 2 := by
  rw [Real.fourier_eq', unitBox]
  simp only [Real.inner_apply, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_smul, mul_zero]
  rw [MeasureTheory.integral_indicator measurableSet_Icc]
  simp
  norm_num

open scoped Convolution


noncomputable def triangle : ℝ → ℂ := unitBox ⋆[ContinuousLinearMap.mul ℂ ℂ] unitBox

lemma integrable_triangle : Integrable triangle :=
  integrable_unitBox.integrable_convolution _ integrable_unitBox


lemma fourier_triangle (t : ℝ) : 𝓕 triangle t = (𝓕 unitBox t) ^ 2 := by
  rw [triangle, Real.fourier_mul_convolution_eq integrable_unitBox integrable_unitBox, sq]


noncomputable def sincSq (t : ℝ) : ℝ :=
  if t = 0 then 4 else (Real.sin (2 * Real.pi * t) / (Real.pi * t)) ^ 2

@[simp] lemma sincSq_zero : sincSq 0 = 4 := by simp [sincSq]

lemma sincSq_nonneg (t : ℝ) : 0 ≤ sincSq t := by
  unfold sincSq; split <;> positivity


lemma ofReal_sincSq (t : ℝ) : ((sincSq t : ℝ) : ℂ) = 𝓕 triangle t := by
  rw [fourier_triangle]
  unfold sincSq
  split
  · subst ‹t = 0›
    rw [fourier_unitBox_zero]
    norm_num
  · rw [fourier_unitBox ‹t ≠ 0›]
    push_cast
    ring

lemma continuous_fourier_triangle : Continuous (𝓕 triangle) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ integrable_triangle

lemma continuous_sincSq : Continuous sincSq := by
  have h : sincSq = fun t => (𝓕 triangle t).re := by
    funext t; rw [← ofReal_sincSq]; simp
  rw [h]
  exact Complex.continuous_re.comp continuous_fourier_triangle

lemma support_unitBox : Function.support unitBox = Set.Icc (-1 : ℝ) 1 := by
  rw [unitBox]
  ext x
  by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1 <;> simp [Function.mem_support, hx]

lemma support_triangle_subset : Function.support triangle ⊆ Set.Icc (-2 : ℝ) 2 := by
  refine (support_convolution_subset (ContinuousLinearMap.mul ℂ ℂ) (f := unitBox)
    (g := unitBox) (μ := volume)).trans ?_
  rw [support_unitBox, Set.Icc_add_Icc (by norm_num) (by norm_num)]
  norm_num


lemma sincSq_le (t : ℝ) : sincSq t ≤ 8 * (1 + t ^ 2)⁻¹ := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hden : (0 : ℝ) < 1 + t ^ 2 := by positivity
  unfold sincSq
  split
  · subst ‹t = 0›
    norm_num
  · rename_i ht
    have ht2 : (0 : ℝ) < (Real.pi * t) ^ 2 := by positivity
    by_cases h : t ^ 2 ≤ 1
    · have h1 : (Real.sin (2 * Real.pi * t)) ^ 2 ≤ (2 * Real.pi * t) ^ 2 := by
        have := Real.abs_sin_le_abs (x := 2 * Real.pi * t)
        nlinarith [abs_nonneg (Real.sin (2 * Real.pi * t)), abs_nonneg (2 * Real.pi * t),
          sq_abs (Real.sin (2 * Real.pi * t)), sq_abs (2 * Real.pi * t)]
      have h2 : (Real.sin (2 * Real.pi * t) / (Real.pi * t)) ^ 2 ≤ 4 := by
        rw [div_pow, div_le_iff₀ ht2]
        nlinarith
      have h3 : (4 : ℝ) ≤ 8 * (1 + t ^ 2)⁻¹ := by
        rw [le_mul_inv_iff₀ hden]
        nlinarith
      linarith
    · have h' : 1 < t ^ 2 := by simpa using lt_of_not_ge h
      have h1 : (Real.sin (2 * Real.pi * t)) ^ 2 ≤ 1 := by
        have := Real.abs_sin_le_one (2 * Real.pi * t)
        nlinarith [sq_abs (Real.sin (2 * Real.pi * t)), abs_nonneg (Real.sin (2 * Real.pi * t))]
      have h2 : (Real.sin (2 * Real.pi * t) / (Real.pi * t)) ^ 2 ≤ ((Real.pi * t) ^ 2)⁻¹ := by
        rw [div_pow, div_eq_mul_inv]
        exact mul_le_of_le_one_left (by positivity) h1
      have h3 : ((Real.pi * t) ^ 2)⁻¹ ≤ 8 * (1 + t ^ 2)⁻¹ := by
        rw [inv_le_iff_one_le_mul₀ ht2]
        have hinv : (0 : ℝ) < (1 + t ^ 2)⁻¹ := inv_pos.mpr hden
        have hkey : (1 + t ^ 2) ≤ 8 * (Real.pi * t) ^ 2 := by
          have hpisq : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
          have hexp : (Real.pi * t) ^ 2 = Real.pi ^ 2 * t ^ 2 := by ring
          rw [hexp]
          nlinarith [sq_nonneg t]
        calc (1 : ℝ) = (1 + t ^ 2) * (1 + t ^ 2)⁻¹ := by field_simp
          _ ≤ (8 * (Real.pi * t) ^ 2) * (1 + t ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right hkey hinv.le
          _ = 8 * (1 + t ^ 2)⁻¹ * (Real.pi * t) ^ 2 := by ring
      linarith

lemma integrable_sincSq : Integrable sincSq := by
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul 8)
    continuous_sincSq.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (sincSq_nonneg t)]
  exact sincSq_le t


lemma integrable_fourier_triangle : Integrable (𝓕 triangle) := by
  have h : (𝓕 triangle) = fun t => ((sincSq t : ℝ) : ℂ) := by
    funext t; rw [ofReal_sincSq]
  rw [h]
  exact integrable_sincSq.ofReal

theorem triangle_eq (x : ℝ) : triangle x = ((max (2 - |x|) 0 : ℝ) : ℂ) := by
  have hpt : ∀ t : ℝ, (ContinuousLinearMap.mul ℂ ℂ) (unitBox t) (unitBox (x - t))
      = Set.indicator (Set.Icc (max (-1) (x - 1)) (min 1 (x + 1))) (fun _ => (1 : ℂ)) t := by
    intro t
    by_cases h : t ∈ Set.Icc (max (-1 : ℝ) (x - 1)) (min 1 (x + 1))
    · have hmem := h
      simp only [Set.mem_Icc, max_le_iff, le_min_iff] at h
      have h1 : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨h.1.1, h.2.1⟩
      have h2 : x - t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [h.2.2], by linarith [h.1.2]⟩
      rw [Set.indicator_of_mem hmem]
      simp [unitBox, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · rw [Set.indicator_of_notMem h]
      by_cases h1 : t ∈ Set.Icc (-1 : ℝ) 1
      · by_cases h2 : x - t ∈ Set.Icc (-1 : ℝ) 1
        · simp only [Set.mem_Icc] at h1 h2
          exact absurd (⟨by simp only [max_le_iff]; constructor <;> linarith [h1.1, h2.2],
            by simp only [le_min_iff]; constructor <;> linarith [h1.2, h2.1]⟩ :
              t ∈ Set.Icc (max (-1 : ℝ) (x - 1)) (min 1 (x + 1))) h
        · simp [unitBox, Set.indicator_of_notMem h2]
      · simp [unitBox, Set.indicator_of_notMem h1]
  rw [triangle, convolution]
  simp only [hpt]
  rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
    Real.volume_real_Icc, Complex.real_smul, mul_one]
  congr 2
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [abs_of_nonpos hx, min_eq_right (by linarith), max_eq_left (by linarith)]
    ring

lemma continuous_triangle : Continuous triangle := by
  have h : triangle = fun x => ((max (2 - |x|) 0 : ℝ) : ℂ) := funext triangle_eq
  rw [h]
  fun_prop


theorem fourier_fourier_triangle (x : ℝ) : 𝓕 (𝓕 triangle) x = triangle (-x) := by
  have h : 𝓕⁻ (𝓕 triangle) (-x) = triangle (-x) :=
    integrable_triangle.fourierInv_fourier_eq integrable_fourier_triangle
      continuous_triangle.continuousAt
  rw [Real.fourierInv_eq_fourier_neg] at h
  simpa using h


theorem fourier_ofReal_sincSq (x : ℝ) :
    𝓕 (fun t : ℝ => ((sincSq t : ℝ) : ℂ)) x = triangle (-x) := by
  have h : (fun t : ℝ => ((sincSq t : ℝ) : ℂ)) = 𝓕 triangle := by
    funext t; rw [ofReal_sincSq]
  rw [h, fourier_fourier_triangle]


lemma exists_pos_le_sincSq : ∃ δ > 0, ∀ t ∈ Set.Icc (-δ) δ, 2 ≤ sincSq t := by
  have h : ∀ᶠ t in nhds (0 : ℝ), 2 < sincSq t := by
    refine continuous_sincSq.continuousAt.eventually_const_lt ?_
    rw [sincSq_zero]; norm_num
  rw [Metric.eventually_nhds_iff] at h
  obtain ⟨ε, hε, hball⟩ := h
  refine ⟨ε / 2, by linarith, fun t ht => ?_⟩
  have hd : dist t 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> [linarith [ht.1]; linarith [ht.2]]
  exact (hball hd).le

end Renewal

end AbsorptionCutoff







open MeasureTheory
open scoped Convolution ENNReal NNReal FourierTransform

namespace AbsorptionCutoff

namespace Renewal




lemma sincSq_le_eight (t : ℝ) : sincSq t ≤ 8 := by
  have h1 : sincSq t ≤ 8 * (1 + t ^ 2)⁻¹ := sincSq_le t
  have h2 : (1 + t ^ 2)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by positivity)]
    nlinarith [sq_nonneg t]
  calc sincSq t ≤ 8 * (1 + t ^ 2)⁻¹ := h1
    _ ≤ 8 * 1 := by gcongr
    _ = 8 := by ring


lemma integrable_fourier_ofReal_sincSq :
    Integrable (𝓕 fun t : ℝ => ((sincSq t : ℝ) : ℂ)) := by
  have h : (𝓕 fun t : ℝ => ((sincSq t : ℝ) : ℂ)) = fun x : ℝ => triangle (-x) :=
    funext fourier_ofReal_sincSq
  rw [h]
  exact integrable_triangle.comp_neg


lemma fourier_ofReal_sincSq_eq_zero {t : ℝ} (ht : 2 < |t|) :
    𝓕 (fun x : ℝ => ((sincSq x : ℝ) : ℂ)) t = 0 := by
  rw [fourier_ofReal_sincSq]
  by_contra h
  have hmem : (-t) ∈ Function.support triangle := h
  have h2 := support_triangle_subset hmem
  rw [Set.mem_Icc] at h2
  have habs : |t| ≤ 2 := abs_le.2 ⟨by linarith [h2.2], by linarith [h2.1]⟩
  linarith


theorem integral_sincSq : ∫ x : ℝ, sincSq x = 2 := by
  have h1 : (∫ x : ℝ, ((sincSq x : ℝ) : ℂ)) = triangle 0 := by
    rw [← fourier_zero_eq_integral, fourier_ofReal_sincSq]
    norm_num
  rw [triangle_eq] at h1
  norm_num at h1
  have h2 : ((∫ x : ℝ, sincSq x : ℝ) : ℂ) = (2 : ℂ) := by
    rw [← h1]
    exact integral_ofReal.symm
  exact_mod_cast h2

lemma integral_sincSq_pos : 0 < ∫ x : ℝ, sincSq x := by
  rw [integral_sincSq]; norm_num


lemma norm_fourier_ofReal_sincSq_sub_le (t : ℝ) :
    ‖𝓕 (fun x : ℝ => ((sincSq x : ℝ) : ℂ)) t
      - 𝓕 (fun x : ℝ => ((sincSq x : ℝ) : ℂ)) 0‖ ≤ 1 * |t| := by
  rw [fourier_ofReal_sincSq, fourier_ofReal_sincSq, triangle_eq, triangle_eq]
  have h0 : max (2 - |(-0 : ℝ)|) 0 = 2 := by norm_num
  rw [h0, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, one_mul, abs_neg]
  rcases le_total (2 - |t|) 0 with h | h
  · rw [max_eq_right h]
    rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left h]
    rw [abs_of_nonpos (by linarith [abs_nonneg t])]
    linarith




theorem tendsto_tsum_integral_comp_sub_sincSq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Nonlattice μ) (hint : MemLp id 2 μ) (hm : 0 < ∫ x, x ∂μ) :
    Filter.Tendsto (fun y : ℝ => ∑' n, ∫ z, sincSq (y - z) ∂(convPow μ n)) Filter.atTop
      (nhds (2 / (∫ x, x ∂μ))) := by
  have h := tendsto_tsum_integral_comp_sub (B := 8) (T := 2) hμ hint hm sincSq_nonneg
    sincSq_le_eight continuous_sincSq integrable_sincSq integrable_fourier_ofReal_sincSq
    (fun _ ht => fourier_ofReal_sincSq_eq_zero ht)
  rwa [integral_sincSq] at h


lemma summable_integral_comp_sub_sincSq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Nonlattice μ) (hint : MemLp id 2 μ) (hm : 0 < ∫ x, x ∂μ) (y : ℝ) :
    Summable fun n => ∫ z, sincSq (y - z) ∂(convPow μ n) :=
  (summable_integral_comp_sub_and_tsum_eq (B := 8) (T := 2) hμ hint hm sincSq_nonneg
    sincSq_le_eight continuous_sincSq integrable_sincSq integrable_fourier_ofReal_sincSq
    (fun _ ht => fourier_ofReal_sincSq_eq_zero ht) y).1


theorem exists_bound_renewalMeasure_Icc_atTop {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Nonlattice μ) (hint : MemLp id 2 μ) (hm : 0 < ∫ x, x ∂μ) :
    ∃ δ > 0, ∃ C : ℝ, ∀ᶠ y : ℝ in Filter.atTop,
      renewalMeasure μ (Set.Icc (y - δ) (y + δ)) ≤ ENNReal.ofReal C := by
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_sincSq
  refine ⟨δ, hδ, (2 / (∫ x, x ∂μ) + 1) / 2, ?_⟩
  have hev : ∀ᶠ y : ℝ in Filter.atTop,
      (∑' n, ∫ z, sincSq (y - z) ∂(convPow μ n)) ≤ 2 / (∫ x, x ∂μ) + 1 :=
    (tendsto_tsum_integral_comp_sub_sincSq hμ hint hm).eventually_le_const (by linarith)
  filter_upwards [hev] with y hy
  calc renewalMeasure μ (Set.Icc (y - δ) (y + δ))
      ≤ ENNReal.ofReal ((∑' n, ∫ z, sincSq (y - z) ∂(convPow μ n)) / 2) := by
        refine renewalMeasure_le_ofReal_tsum_integral sincSq_nonneg continuous_sincSq
          sincSq_le_eight measurableSet_Icc two_pos (fun z hz => ?_)
          (summable_integral_comp_sub_sincSq hμ hint hm y)
        refine hδle _ ?_
        rw [Set.mem_Icc] at hz ⊢
        constructor <;> linarith [hz.1, hz.2]
    _ ≤ ENNReal.ofReal ((2 / (∫ x, x ∂μ) + 1) / 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        linarith


theorem exists_bound_renewalMeasure_Icc_atTop_of_length {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Nonlattice μ) (hint : MemLp id 2 μ) (hm : 0 < ∫ x, x ∂μ)
    (ℓ : ℝ) :
    ∃ C : ℝ, ∀ᶠ y : ℝ in Filter.atTop,
      renewalMeasure μ (Set.Icc y (y + ℓ)) ≤ ENNReal.ofReal C := by
  obtain ⟨δ, hδ, C₀, hC₀⟩ := exists_bound_renewalMeasure_Icc_atTop hμ hint hm
  set D : ℝ := max C₀ 0 with hDdef
  have hD0 : 0 ≤ D := le_max_right _ _
  have hCD : ∀ᶠ y : ℝ in Filter.atTop,
      renewalMeasure μ (Set.Icc (y - δ) (y + δ)) ≤ ENNReal.ofReal D := by
    filter_upwards [hC₀] with y hy
    exact hy.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  
  have key : ∀ K : ℕ, ∀ᶠ y : ℝ in Filter.atTop,
      renewalMeasure μ (Set.Icc y (y + 2 * (K : ℝ) * δ))
        ≤ ENNReal.ofReal (((K : ℝ) + 1) * D) := by
    intro K
    induction K with
    | zero =>
        filter_upwards [hCD] with y hy
        have hsub : Set.Icc y (y + 2 * ((0 : ℕ) : ℝ) * δ) ⊆ Set.Icc (y - δ) (y + δ) := by
          intro x hx
          rw [Set.mem_Icc] at hx ⊢
          norm_num at hx
          constructor <;> [linarith [hx.1]; linarith [hx.2]]
        refine (measure_mono hsub).trans (hy.trans (ENNReal.ofReal_le_ofReal ?_))
        push_cast
        linarith
    | succ K ih =>
        have hshift : ∀ᶠ y : ℝ in Filter.atTop,
            renewalMeasure μ (Set.Icc (y + 2 * (K : ℝ) * δ) (y + 2 * ((K : ℝ) + 1) * δ))
              ≤ ENNReal.ofReal D := by
          have h := (Filter.tendsto_atTop_add_const_right Filter.atTop
            (2 * (K : ℝ) * δ + δ) Filter.tendsto_id).eventually hCD
          filter_upwards [h] with y hy
          simp only [id_eq] at hy
          have he1 : y + (2 * (K : ℝ) * δ + δ) - δ = y + 2 * (K : ℝ) * δ := by ring
          have he2 : y + (2 * (K : ℝ) * δ + δ) + δ = y + 2 * ((K : ℝ) + 1) * δ := by ring
          rwa [he1, he2] at hy
        filter_upwards [ih, hshift] with y h1 h2
        have hsplit : Set.Icc y (y + 2 * ((K : ℕ) + 1 : ℝ) * δ)
            = Set.Icc y (y + 2 * (K : ℝ) * δ)
              ∪ Set.Icc (y + 2 * (K : ℝ) * δ) (y + 2 * ((K : ℝ) + 1) * δ) := by
          rw [Set.Icc_union_Icc_eq_Icc] <;> nlinarith [Nat.cast_nonneg (α := ℝ) K]
        have hcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
        rw [hcast, hsplit]
        calc renewalMeasure μ (Set.Icc y (y + 2 * (K : ℝ) * δ)
              ∪ Set.Icc (y + 2 * (K : ℝ) * δ) (y + 2 * ((K : ℝ) + 1) * δ))
            ≤ renewalMeasure μ (Set.Icc y (y + 2 * (K : ℝ) * δ))
              + renewalMeasure μ (Set.Icc (y + 2 * (K : ℝ) * δ)
                  (y + 2 * ((K : ℝ) + 1) * δ)) := measure_union_le _ _
          _ ≤ ENNReal.ofReal (((K : ℝ) + 1) * D) + ENNReal.ofReal D := add_le_add h1 h2
          _ = ENNReal.ofReal (((K : ℝ) + 1) * D + D) :=
              (ENNReal.ofReal_add (by positivity) hD0).symm
          _ = ENNReal.ofReal ((((K : ℝ) + 1) + 1) * D) := by ring_nf
  
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ℓ ≤ 2 * (K : ℝ) * δ := by
    refine ⟨⌈ℓ / (2 * δ)⌉₊, ?_⟩
    have h1 : ℓ / (2 * δ) ≤ (⌈ℓ / (2 * δ)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (0 : ℝ) < 2 * δ := by linarith
    rw [div_le_iff₀ h2] at h1
    linarith
  refine ⟨((K : ℝ) + 1) * D, ?_⟩
  filter_upwards [key K] with y hy
  refine le_trans (measure_mono ?_) hy
  exact Set.Icc_subset_Icc le_rfl (by linarith)


theorem exists_bound_renewalMeasure_Icc_of_expTransform {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Nonlattice μ) (hint : MemLp id 2 μ) (hm : 0 < ∫ x, x ∂μ)
    {θ : ℝ} (hθ : 0 < θ) (hlt : expTransform θ μ < 1) (ℓ : ℝ) :
    ∃ C : ℝ, ∀ y : ℝ, renewalMeasure μ (Set.Icc y (y + ℓ)) ≤ ENNReal.ofReal C := by
  obtain ⟨C₁, hC₁⟩ := exists_bound_renewalMeasure_Icc_atTop_of_length hμ hint hm ℓ
  obtain ⟨y₀, hy₀⟩ := Filter.eventually_atTop.1 hC₁
  
  set b : ℝ := y₀ + max ℓ 0 with hbdef
  set E : ℝ≥0∞ := ENNReal.ofReal (Real.exp (θ * b)) * (1 - expTransform θ μ)⁻¹ with hEdef
  have hEfin : E ≠ ∞ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.2 (tsub_pos_of_lt hlt))).ne
  refine ⟨max C₁ E.toReal, fun y => ?_⟩
  rcases le_or_gt y₀ y with hy | hy
  · exact (hy₀ y hy).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · have hsub : Set.Icc y (y + ℓ) ⊆ Set.Iic b := by
      intro x hx
      have := hx.2
      simp only [Set.mem_Iic, hbdef]
      have hℓ : ℓ ≤ max ℓ 0 := le_max_left _ _
      linarith [hy.le]
    calc renewalMeasure μ (Set.Icc y (y + ℓ)) ≤ E :=
          renewalMeasure_le_of_expTransform hθ measurableSet_Icc hsub
      _ = ENNReal.ofReal E.toReal := (ENNReal.ofReal_toReal hEfin).symm
      _ ≤ ENNReal.ofReal (max C₁ E.toReal) := ENNReal.ofReal_le_ofReal (le_max_right _ _)


theorem tendsto_of_tendsto_sum_integral_comp_sub_sincSq {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Nonlattice μ) (hint : MemLp id 2 μ) (hm : 0 < ∫ x, x ∂μ)
    {w : ℝ → ℂ} {Tw Lw : ℝ} (hwc : Continuous w) (hwi : Integrable w)
    (hFw : Integrable (𝓕 w)) (hwT : ∀ t : ℝ, Tw < |t| → 𝓕 w t = 0)
    (hwL : ∀ t : ℝ, ‖𝓕 w t - 𝓕 w 0‖ ≤ Lw * |t|) (hLw0 : 0 ≤ Lw)
    {S : ℝ → ℂ}
    (hS : ∀ y : ℝ, Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range N, ∫ z, w (y - z) ∂(convPow μ n))
      Filter.atTop (nhds (S y))) :
    Filter.Tendsto S Filter.atTop (nhds ((∫ x, w x) / ((∫ x, x ∂μ : ℝ) : ℂ))) :=
  tendsto_of_tendsto_sum_integral_comp_sub_bandlimited (Bκ := 8) (Tκ := 2) (Lκ := 1)
    hμ hint hm sincSq_nonneg sincSq_le_eight continuous_sincSq integrable_sincSq
    integrable_fourier_ofReal_sincSq (fun _ ht => fourier_ofReal_sincSq_eq_zero ht)
    norm_fourier_ofReal_sincSq_sub_le zero_le_one integral_sincSq_pos
    hwc hwi hFw hwT hwL hLw0 hS

end Renewal

end AbsorptionCutoff






open MeasureTheory
open scoped Convolution ENNReal NNReal FourierTransform

namespace AbsorptionCutoff

namespace Renewal




noncomputable def smoothKernel (a t : ℝ) : ℝ := (a / 2) * sincSq (a * t)

lemma smoothKernel_nonneg {a : ℝ} (ha : 0 ≤ a) (t : ℝ) : 0 ≤ smoothKernel a t :=
  mul_nonneg (by linarith) (sincSq_nonneg _)

lemma continuous_smoothKernel (a : ℝ) : Continuous (smoothKernel a) :=
  continuous_const.mul (continuous_sincSq.comp (continuous_const.mul continuous_id))

lemma integrable_smoothKernel {a : ℝ} (ha : 0 < a) : Integrable (smoothKernel a) :=
  (integrable_sincSq.comp_mul_left' (ne_of_gt ha)).const_mul (a / 2)


theorem integral_smoothKernel {a : ℝ} (ha : 0 < a) : ∫ t : ℝ, smoothKernel a t = 1 := by
  have hdil : (∫ t : ℝ, sincSq (a * t)) = |a⁻¹| • ∫ x : ℝ, sincSq x :=
    Measure.integral_comp_mul_left sincSq a
  simp only [smoothKernel]
  rw [integral_const_mul, hdil, integral_sincSq, abs_of_pos (inv_pos.2 ha), smul_eq_mul]
  field_simp


lemma smoothKernel_le {a : ℝ} (ha : 0 < a) (t : ℝ) :
    smoothKernel a t ≤ 4 * a * (1 + (a * t) ^ 2)⁻¹ := by
  have h := sincSq_le (a * t)
  have ha2 : 0 < a / 2 := by linarith
  calc smoothKernel a t = (a / 2) * sincSq (a * t) := rfl
    _ ≤ (a / 2) * (8 * (1 + (a * t) ^ 2)⁻¹) := by
        exact mul_le_mul_of_nonneg_left h (le_of_lt ha2)
    _ = 4 * a * (1 + (a * t) ^ 2)⁻¹ := by ring


lemma ofReal_smoothKernel_eq (a : ℝ) :
    (fun t : ℝ => ((smoothKernel a t : ℝ) : ℂ))
      = fun t : ℝ => ((a / 2 : ℝ) : ℂ) * (fun u : ℝ => ((sincSq u : ℝ) : ℂ)) (a * t) := by
  funext t
  simp only [smoothKernel]
  push_cast
  ring


theorem fourier_ofReal_smoothKernel {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    𝓕 (fun t : ℝ => ((smoothKernel a t : ℝ) : ℂ)) ξ
      = (1 / 2 : ℂ) * 𝓕 (fun x : ℝ => ((sincSq x : ℝ) : ℂ)) (ξ / a) := by
  have hdil := fourier_comp_mul_left (fun u : ℝ => ((sincSq u : ℝ) : ℂ)) ha ξ
  rw [ofReal_smoothKernel_eq a, fourier_const_mul, hdil, Complex.real_smul, ← mul_assoc]
  congr 1
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ha
  push_cast
  field_simp


theorem fourier_ofReal_smoothKernel_eq_zero {a : ℝ} (ha : 0 < a) {ξ : ℝ} (hξ : 2 * a < |ξ|) :
    𝓕 (fun t : ℝ => ((smoothKernel a t : ℝ) : ℂ)) ξ = 0 := by
  rw [ofReal_smoothKernel_eq a, fourier_const_mul,
    fourier_comp_mul_left_eq_zero ha (fun _ ht => fourier_ofReal_sincSq_eq_zero ht)
      (by rwa [mul_comm a 2]), mul_zero]


theorem fourier_ofReal_smoothKernel_zero {a : ℝ} (ha : 0 < a) :
    𝓕 (fun t : ℝ => ((smoothKernel a t : ℝ) : ℂ)) 0 = 1 := by
  have hofReal : (∫ x : ℝ, ((smoothKernel a x : ℝ) : ℂ))
      = ((∫ x : ℝ, smoothKernel a x : ℝ) : ℂ) := integral_ofReal
  rw [fourier_zero_eq_integral, hofReal, integral_smoothKernel ha]
  norm_num


theorem norm_fourier_ofReal_smoothKernel_sub_le {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ‖𝓕 (fun x : ℝ => ((smoothKernel a x : ℝ) : ℂ)) t
      - 𝓕 (fun x : ℝ => ((smoothKernel a x : ℝ) : ℂ)) 0‖ ≤ 1 / (2 * a) * |t| := by
  rw [fourier_ofReal_smoothKernel ha, fourier_ofReal_smoothKernel ha, zero_div, ← mul_sub,
    norm_mul]
  have h := norm_fourier_ofReal_sincSq_sub_le (t / a)
  rw [one_mul, abs_div, abs_of_pos ha] at h
  have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hnorm]
  calc 1 / 2 * ‖𝓕 (fun x : ℝ => ((sincSq x : ℝ) : ℂ)) (t / a)
        - 𝓕 (fun x : ℝ => ((sincSq x : ℝ) : ℂ)) 0‖
      ≤ 1 / 2 * (|t| / a) := by linarith
    _ = 1 / (2 * a) * |t| := by field_simp

lemma integrable_ofReal_smoothKernel {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ => ((smoothKernel a t : ℝ) : ℂ)) :=
  (integrable_smoothKernel ha).ofReal


noncomputable def smoothed (w : ℝ → ℂ) (a : ℝ) : ℝ → ℂ :=
  w ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun t : ℝ => ((smoothKernel a t : ℝ) : ℂ))


theorem fourier_smoothed_eq_zero {w : ℝ → ℂ} (hw : Integrable w) {a : ℝ} (ha : 0 < a)
    {ξ : ℝ} (hξ : 2 * a < |ξ|) : 𝓕 (smoothed w a) ξ = 0 := by
  rw [smoothed, Real.fourier_mul_convolution_eq hw (integrable_ofReal_smoothKernel ha) ξ,
    fourier_ofReal_smoothKernel_eq_zero ha hξ, mul_zero]


theorem setIntegral_smoothKernel_compl_le {δ : ℝ} (hδ : 0 < δ) {a : ℝ} (ha : 0 < a) :
    ∫ u in {u : ℝ | δ < |u|}, smoothKernel a u ≤ 4 * (1 + δ ^ 2) * Real.pi / (a * δ ^ 2) := by
  set C : ℝ := 4 * (1 + δ ^ 2) / (a * δ ^ 2) with hC
  have hCpos : 0 < C := by positivity
  have hpt : ∀ u ∈ {u : ℝ | δ < |u|}, smoothKernel a u ≤ C * (1 + u ^ 2)⁻¹ := by
    intro u hu
    replace hu : δ < |u| := hu
    refine (smoothKernel_le ha u).trans ?_
    have hu2 : δ ^ 2 < u ^ 2 := by
      rw [← sq_abs u]; exact pow_lt_pow_left₀ hu hδ.le two_ne_zero
    have h1 : (0 : ℝ) < 1 + (a * u) ^ 2 := by positivity
    have h2 : (0 : ℝ) < 1 + u ^ 2 := by positivity
    have h3 : (0 : ℝ) < a * δ ^ 2 := by positivity
    rw [hC, div_mul_eq_mul_div, ← sub_nonneg]
    have expand : 4 * (1 + δ ^ 2) * (1 + u ^ 2)⁻¹ / (a * δ ^ 2) - 4 * a * (1 + (a * u) ^ 2)⁻¹
        = 4 * ((1 + δ ^ 2) * (1 + (a * u) ^ 2) - a ^ 2 * δ ^ 2 * (1 + u ^ 2))
            / (a * δ ^ 2 * (1 + u ^ 2) * (1 + (a * u) ^ 2)) := by
      field_simp
    rw [expand]
    have key : a ^ 2 * δ ^ 2 * (1 + u ^ 2) ≤ (1 + δ ^ 2) * (1 + (a * u) ^ 2) := by nlinarith
    exact div_nonneg (by linarith) (by positivity)
  have hmeas : MeasurableSet {u : ℝ | δ < |u|} :=
    measurableSet_lt measurable_const measurable_norm
  calc ∫ u in {u : ℝ | δ < |u|}, smoothKernel a u
      ≤ ∫ u in {u : ℝ | δ < |u|}, C * (1 + u ^ 2)⁻¹ :=
        setIntegral_mono_on (integrable_smoothKernel ha).integrableOn
          (integrable_inv_one_add_sq.const_mul C).integrableOn hmeas hpt
    _ ≤ ∫ u : ℝ, C * (1 + u ^ 2)⁻¹ :=
        setIntegral_le_integral (integrable_inv_one_add_sq.const_mul C)
          (Filter.Eventually.of_forall fun u => by positivity)
    _ = 4 * (1 + δ ^ 2) * Real.pi / (a * δ ^ 2) := by
        rw [integral_const_mul, integral_univ_inv_one_add_sq, hC]
        ring

lemma smoothed_apply (w : ℝ → ℂ) (a x : ℝ) :
    smoothed w a x = ∫ u : ℝ, w u * ((smoothKernel a (x - u) : ℝ) : ℂ) := by
  rw [smoothed, convolution_def]
  rfl


lemma smoothed_apply' (w : ℝ → ℂ) (a x : ℝ) :
    smoothed w a x = ∫ u : ℝ, w (x - u) * ((smoothKernel a u : ℝ) : ℂ) :=
  convolution_mul_swap


theorem exists_forall_norm_smoothed_sub_le {w : ℝ → ℂ} (hwc : Continuous w)
    (hws : HasCompactSupport w) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ a, A ≤ a → ∀ x : ℝ, ‖smoothed w a x - w x‖ ≤ ε := by
  obtain ⟨M, hM⟩ := hws.exists_bound_of_continuous hwc
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  obtain ⟨δ₀, hδ₀, hδw⟩ := Metric.uniformContinuous_iff.1
    (hws.uniformContinuous_of_continuous hwc) (ε / 2) (by linarith)
  
  set δ : ℝ := δ₀ / 2 with hδdef
  have hδ : 0 < δ := by positivity
  refine ⟨max 1 (16 * M * (1 + δ ^ 2) * Real.pi / (ε * δ ^ 2)), lt_of_lt_of_le one_pos
    (le_max_left _ _), fun a hA x => ?_⟩
  have ha : 0 < a := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hA)
  have hmeas : MeasurableSet {u : ℝ | δ < |u|} :=
    measurableSet_lt measurable_const measurable_norm
  
  have hKint := integrable_smoothKernel ha
  have hbdd : ∀ u : ℝ, ‖w (x - u) * ((smoothKernel a u : ℝ) : ℂ)‖ ≤ M * smoothKernel a u := by
    intro u
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (smoothKernel_nonneg ha.le _)]
    exact mul_le_mul_of_nonneg_right (hM _) (smoothKernel_nonneg ha.le _)
  have hint1 : Integrable fun u : ℝ => w (x - u) * ((smoothKernel a u : ℝ) : ℂ) := by
    refine Integrable.mono' (hKint.const_mul M)
      (((hwc.comp (continuous_const.sub continuous_id)).mul
        (Complex.continuous_ofReal.comp (continuous_smoothKernel a))).aestronglyMeasurable)
      (Filter.Eventually.of_forall hbdd)
  have hofReal : (∫ u : ℝ, ((smoothKernel a u : ℝ) : ℂ))
      = ((∫ u : ℝ, smoothKernel a u : ℝ) : ℂ) := integral_ofReal
  have hconst : (∫ u : ℝ, w x * ((smoothKernel a u : ℝ) : ℂ)) = w x := by
    rw [integral_const_mul, hofReal, integral_smoothKernel ha]
    simp
  have hsplit : (∫ u : ℝ, (w (x - u) - w x) * ((smoothKernel a u : ℝ) : ℂ))
      = smoothed w a x - w x := by
    have hlin : (∫ u : ℝ, (w (x - u) - w x) * ((smoothKernel a u : ℝ) : ℂ))
        = (∫ u : ℝ, w (x - u) * ((smoothKernel a u : ℝ) : ℂ))
          - ∫ u : ℝ, w x * ((smoothKernel a u : ℝ) : ℂ) := by
      refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun u => ?_))
        (integral_sub hint1 ((hKint.ofReal).const_mul (w x)))
      dsimp only
      ring
    rw [hlin, hconst, smoothed_apply']
  
  set g : ℝ → ℝ := fun u => ε / 2 * smoothKernel a u
    + 2 * M * Set.indicator {u : ℝ | δ < |u|} (smoothKernel a) u with hg
  have hgint : Integrable g :=
    (hKint.const_mul _).add ((hKint.indicator hmeas).const_mul _)
  have hdom : ∀ u : ℝ, ‖(w (x - u) - w x) * ((smoothKernel a u : ℝ) : ℂ)‖ ≤ g u := by
    intro u
    have hK0 : 0 ≤ smoothKernel a u := smoothKernel_nonneg ha.le _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hK0]
    by_cases hu : δ < |u|
    · have h2M : ‖w (x - u) - w x‖ ≤ 2 * M :=
        le_trans (norm_sub_le _ _) (by linarith [hM (x - u), hM x])
      have : Set.indicator {u : ℝ | δ < |u|} (smoothKernel a) u = smoothKernel a u := by
        rw [Set.indicator_apply, if_pos (show u ∈ {u : ℝ | δ < |u|} from hu)]
      rw [hg]
      simp only [this]
      nlinarith [mul_nonneg hε.le hK0]
    · have hdist : dist (x - u) x < δ₀ := by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg]
        have := not_lt.1 hu
        rw [hδdef] at this
        linarith
      have hsmall : ‖w (x - u) - w x‖ ≤ ε / 2 := by
        have := hδw hdist
        rw [dist_eq_norm] at this
        linarith
      have : Set.indicator {u : ℝ | δ < |u|} (smoothKernel a) u = 0 := by
        rw [Set.indicator_apply, if_neg (show u ∉ {u : ℝ | δ < |u|} from hu)]
      rw [hg]
      simp only [this]
      nlinarith
  rw [← hsplit]
  refine le_trans (norm_integral_le_of_norm_le hgint (Filter.Eventually.of_forall hdom)) ?_
  
  rw [hg, integral_add ((hKint.const_mul _)) ((hKint.indicator hmeas).const_mul _),
    integral_const_mul, integral_const_mul, integral_indicator hmeas, integral_smoothKernel ha,
    mul_one]
  have htail : ∫ u in {u : ℝ | δ < |u|}, smoothKernel a u
      ≤ 4 * (1 + δ ^ 2) * Real.pi / (a * δ ^ 2) := setIntegral_smoothKernel_compl_le hδ ha
  have hnum : 16 * M * (1 + δ ^ 2) * Real.pi / (ε * δ ^ 2) ≤ a := (le_max_right _ _).trans hA
  have hpos : (0 : ℝ) < ε * δ ^ 2 := by positivity
  rw [div_le_iff₀ hpos] at hnum
  have hfin : 2 * M * (4 * (1 + δ ^ 2) * Real.pi / (a * δ ^ 2)) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < a * δ ^ 2)]
    nlinarith [Real.pi_pos]
  have hmono : 2 * M * (∫ u in {u : ℝ | δ < |u|}, smoothKernel a u)
      ≤ 2 * M * (4 * (1 + δ ^ 2) * Real.pi / (a * δ ^ 2)) :=
    mul_le_mul_of_nonneg_left htail (by linarith)
  linarith


theorem norm_smoothed_le_of_support {w : ℝ → ℂ} (hw : Integrable w) {R : ℝ}
    (hsupp : ∀ u : ℝ, R < |u| → w u = 0) {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : R < |x|) :
    ‖smoothed w a x‖ ≤ (∫ u : ℝ, ‖w u‖) * (4 / (a * (|x| - R) ^ 2)) := by
  have hd : 0 < |x| - R := by linarith
  have hbound : ∀ u : ℝ, ‖w u * ((smoothKernel a (x - u) : ℝ) : ℂ)‖
      ≤ ‖w u‖ * (4 / (a * (|x| - R) ^ 2)) := by
    intro u
    by_cases hu : R < |u|
    · simp [hsupp u hu]
    · replace hu : |u| ≤ R := not_lt.1 hu
      have hxu : |x| - R ≤ |x - u| := by
        have := abs_sub_abs_le_abs_sub x u
        linarith
      have hxu0 : 0 < |x - u| := lt_of_lt_of_le hd hxu
      have hsq : a ^ 2 * (|x| - R) ^ 2 ≤ 1 + (a * (x - u)) ^ 2 := by
        have h1 : (|x| - R) ^ 2 ≤ (x - u) ^ 2 := by
          rw [← sq_abs (x - u)]
          exact pow_le_pow_left₀ hd.le hxu 2
        nlinarith [sq_nonneg a]
      have hker : smoothKernel a (x - u) ≤ 4 / (a * (|x| - R) ^ 2) := by
        refine (smoothKernel_le ha (x - u)).trans ?_
        have hpos : (0 : ℝ) < a ^ 2 * (|x| - R) ^ 2 := by positivity
        have hinv : (1 + (a * (x - u)) ^ 2)⁻¹ ≤ (a ^ 2 * (|x| - R) ^ 2)⁻¹ := inv_anti₀ hpos hsq
        calc 4 * a * (1 + (a * (x - u)) ^ 2)⁻¹ ≤ 4 * a * (a ^ 2 * (|x| - R) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = 4 / (a * (|x| - R) ^ 2) := by field_simp
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (smoothKernel_nonneg ha.le _)]
      exact mul_le_mul_of_nonneg_left hker (norm_nonneg _)
  rw [smoothed_apply]
  refine le_trans (norm_integral_le_of_norm_le (hw.norm.mul_const _)
    (Filter.Eventually.of_forall hbound)) ?_
  rw [integral_mul_const]




lemma exists_radius_of_hasCompactSupport {w : ℝ → ℂ} (hws : HasCompactSupport w) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x : ℝ, R < |x| → w x = 0 := by
  obtain ⟨r, hr⟩ := hws.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max r 0, le_max_right _ _, fun x hx => ?_⟩
  refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
  have h := hr hmem
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h
  have hx' : max r 0 < |x| := hx
  linarith [le_max_left r (0 : ℝ)]


theorem exists_driNorm_smoothed_sub_lt {w : ℝ → ℂ} (hwc : Continuous w)
    (hws : HasCompactSupport w) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ driNorm (fun x => ‖w x - smoothed w a x‖ₑ) < ENNReal.ofReal ε := by
  obtain ⟨R, hR0, hR⟩ := exists_radius_of_hasCompactSupport hws
  have hwi : Integrable w := hwc.integrable_of_hasCompactSupport hws
  set L : ℝ := ∫ u : ℝ, ‖w u‖ with hLdef
  have hL0 : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  set C : ℝ := 4 * L * (1 + (1 + R) ^ 2) with hCdef
  have hC0 : 0 ≤ C := by positivity
  
  set p : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (1 + x ^ 2)⁻¹ with hpdef
  set D : ℝ := (driNorm p).toReal with hDdef
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hDeq : driNorm p = ENNReal.ofReal D :=
    (ENNReal.ofReal_toReal driNorm_ofReal_inv_one_add_sq_ne_top).symm
  
  set S : Finset ℤ := Finset.Icc (-((⌈R⌉₊ + 2 : ℕ) : ℤ)) ((⌈R⌉₊ + 2 : ℕ) : ℤ) with hSdef
  set M : ℕ := S.card with hMdef
  set ε₁ : ℝ := ε / (3 * (M + 1)) with hε₁def
  have hMcast : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hden : (0 : ℝ) < 3 * ((M : ℝ) + 1) := by linarith
  have hε₁0 : 0 < ε₁ := by rw [hε₁def]; exact div_pos hε hden
  obtain ⟨A, hA0, hA⟩ := exists_forall_norm_smoothed_sub_le hwc hws hε₁0
  set a : ℝ := max A (max 1 (3 * C * D / ε)) with hadef
  have ha : 0 < a := lt_of_lt_of_le one_pos ((le_max_left _ _).trans (le_max_right A _))
  have haA : A ≤ a := le_max_left _ _
  have haC : 3 * C * D / ε ≤ a := (le_max_right _ _).trans (le_max_right A _)
  refine ⟨a, ha, ?_⟩
  
  have hcell : ∀ k : ℤ, cellSup (fun x => ‖w x - smoothed w a x‖ₑ) k
      ≤ Set.indicator (↑S : Set ℤ) (fun _ => ENNReal.ofReal ε₁) k
        + Set.indicator ((↑S : Set ℤ)ᶜ)
            (fun k => ENNReal.ofReal (C / a) * cellSup p k) k := by
    intro k
    by_cases hk : k ∈ S
    · rw [Set.indicator_of_mem (Finset.mem_coe.2 hk),
        Set.indicator_of_notMem
          (fun hc => (Set.mem_compl_iff _ _).1 hc (Finset.mem_coe.2 hk)), add_zero]
      refine iSup₂_le fun x _ => ?_
      change ‖w x - smoothed w a x‖ₑ ≤ ENNReal.ofReal ε₁
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (by rw [norm_sub_rev]; exact hA a haA x)
    · rw [Set.indicator_of_notMem (fun h => hk (Finset.mem_coe.1 h)),
        Set.indicator_of_mem (Set.mem_compl fun h => hk (Finset.mem_coe.1 h)), zero_add]
      refine iSup₂_le fun x hx => ?_
      
      rw [Set.mem_Icc] at hx
      have hkint : ((⌈R⌉₊ + 2 : ℕ) : ℤ) + 1 ≤ |k| := by
        rw [hSdef, Finset.mem_Icc] at hk
        rcases le_or_gt 0 k with hk0 | hk0
        · rw [abs_of_nonneg hk0]; omega
        · rw [abs_of_neg hk0]; omega
      have hkR : (⌈R⌉₊ : ℝ) + 3 ≤ |(k : ℝ)| := by
        have hcast : ((((⌈R⌉₊ + 2 : ℕ) : ℤ) + 1 : ℤ) : ℝ) ≤ ((|k| : ℤ) : ℝ) := by
          exact_mod_cast hkint
        rw [Int.cast_abs] at hcast
        push_cast at hcast
        linarith
      have hRle : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
      have hxabs : R + 1 ≤ |x| := by
        rcases le_or_gt 0 ((k : ℝ)) with hk0 | hk0
        · rw [abs_of_nonneg hk0] at hkR
          rw [abs_of_nonneg (by linarith [hx.1])]
          linarith [hx.1]
        · rw [abs_of_neg hk0] at hkR
          rw [abs_of_nonpos (by linarith [hx.2])]
          linarith [hx.2]
      have hxR : R < |x| := by linarith
      have hw0 : w x = 0 := hR x hxR
      have hfar := norm_smoothed_le_of_support hwi hR ha hxR
      
      have ht1 : (1 : ℝ) ≤ |x| - R := by linarith
      have ht2 : (1 : ℝ) ≤ (|x| - R) ^ 2 := by nlinarith [ht1]
      have ht3 : |x| - R ≤ (|x| - R) ^ 2 := by nlinarith [ht1]
      have hkey : 1 + x ^ 2 ≤ (1 + (1 + R) ^ 2) * (|x| - R) ^ 2 := by
        rw [← sq_abs x]
        nlinarith [mul_le_mul_of_nonneg_left ht3 (by linarith : (0 : ℝ) ≤ 2 * R),
          mul_le_mul_of_nonneg_left ht2 (sq_nonneg R), ht2]
      have hdom : L * (4 / (a * (|x| - R) ^ 2)) ≤ C / a * (1 + x ^ 2)⁻¹ := by
        have hp1 : (0 : ℝ) < a * (|x| - R) ^ 2 := by positivity
        have hp2 : (0 : ℝ) < a * (1 + x ^ 2) := by positivity
        rw [show L * (4 / (a * (|x| - R) ^ 2)) = (4 * L) / (a * (|x| - R) ^ 2) by ring,
          show C / a * (1 + x ^ 2)⁻¹ = C / (a * (1 + x ^ 2)) by field_simp,
          div_le_div_iff₀ hp1 hp2, hCdef]
        nlinarith [mul_le_mul_of_nonneg_left hkey (by positivity : (0 : ℝ) ≤ 4 * L * a)]
      calc ‖w x - smoothed w a x‖ₑ = ENNReal.ofReal ‖smoothed w a x‖ := by
            rw [hw0, zero_sub, enorm_neg, ofReal_norm]
        _ ≤ ENNReal.ofReal (C / a * (1 + x ^ 2)⁻¹) :=
            ENNReal.ofReal_le_ofReal (le_trans hfar hdom)
        _ = ENNReal.ofReal (C / a) * p x := by
            rw [hpdef, ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (C / a) * cellSup p k := by
            gcongr
            exact le_cellSup ⟨hx.1, hx.2⟩
  
  have hnear : (∑' k : ℤ, Set.indicator (↑S : Set ℤ) (fun _ => ENNReal.ofReal ε₁) k)
      = (M : ℝ≥0∞) * ENNReal.ofReal ε₁ := by
    rw [tsum_eq_sum (s := S)
      fun k hk => Set.indicator_of_notMem (fun h => hk (Finset.mem_coe.1 h)) _]
    rw [Finset.sum_congr rfl fun k hk => Set.indicator_of_mem (Finset.mem_coe.2 hk) _,
      Finset.sum_const, nsmul_eq_mul]
  have hfarsum : (∑' k : ℤ, Set.indicator ((↑S : Set ℤ)ᶜ)
        (fun k => ENNReal.ofReal (C / a) * cellSup p k) k)
      ≤ ENNReal.ofReal (C / a) * driNorm p := by
    rw [driNorm_def, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun k => Set.indicator_le_self _ _ k
  calc driNorm (fun x => ‖w x - smoothed w a x‖ₑ)
      ≤ ∑' k : ℤ, (Set.indicator (↑S : Set ℤ) (fun _ => ENNReal.ofReal ε₁) k
          + Set.indicator ((↑S : Set ℤ)ᶜ)
              (fun k => ENNReal.ofReal (C / a) * cellSup p k) k) :=
        ENNReal.tsum_le_tsum hcell
    _ = (∑' k : ℤ, Set.indicator (↑S : Set ℤ) (fun _ => ENNReal.ofReal ε₁) k)
          + ∑' k : ℤ, Set.indicator ((↑S : Set ℤ)ᶜ)
              (fun k => ENNReal.ofReal (C / a) * cellSup p k) k := ENNReal.tsum_add
    _ ≤ (M : ℝ≥0∞) * ENNReal.ofReal ε₁ + ENNReal.ofReal (C / a) * ENNReal.ofReal D := by
        rw [hnear, ← hDeq]; exact add_le_add le_rfl hfarsum
    _ = ENNReal.ofReal ((M : ℝ) * ε₁ + C / a * D) := by
        rw [ENNReal.ofReal_add (mul_nonneg hMcast hε₁0.le)
            (mul_nonneg (div_nonneg hC0 ha.le) hD0),
          ENNReal.ofReal_mul (Nat.cast_nonneg M),
          ENNReal.ofReal_mul (div_nonneg hC0 ha.le), ENNReal.ofReal_natCast]
    _ < ENNReal.ofReal ε := by
        refine (ENNReal.ofReal_lt_ofReal_iff hε).2 ?_
        have h1 : (M : ℝ) * ε₁ < ε / 3 := by
          rw [hε₁def, mul_div_assoc', div_lt_div_iff₀ hden (by norm_num : (0:ℝ) < 3)]
          nlinarith [Nat.cast_nonneg (α := ℝ) M, hε]
        have h2 : C / a * D ≤ ε / 3 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ ha (by norm_num : (0:ℝ) < 3)]
          rw [div_le_iff₀ hε] at haC
          nlinarith [hC0, hD0, ha.le]
        linarith



lemma integrable_smoothed {w : ℝ → ℂ} (hw : Integrable w) {a : ℝ} (ha : 0 < a) :
    Integrable (smoothed w a) :=
  hw.integrable_convolution _ (integrable_ofReal_smoothKernel ha)

lemma continuous_smoothed {w : ℝ → ℂ} (hwc : Continuous w) (hws : HasCompactSupport w)
    {a : ℝ} (ha : 0 < a) : Continuous (smoothed w a) :=
  hws.continuous_convolution_left _ hwc (integrable_ofReal_smoothKernel ha).locallyIntegrable


lemma continuous_fourier_of_integrable {f : ℝ → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by exact continuous_inner)
    hf


lemma integrable_fourier_smoothed {w : ℝ → ℂ} (hw : Integrable w) {a : ℝ} (ha : 0 < a) :
    Integrable (𝓕 (smoothed w a)) := by
  have hcont : Continuous (𝓕 (smoothed w a)) :=
    continuous_fourier_of_integrable (integrable_smoothed hw ha)
  refine hcont.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * a)) (b := 2 * a)) fun ξ hξ => ?_
  refine fourier_smoothed_eq_zero hw ha ?_
  simp only [Set.mem_Icc, not_and_or, not_le] at hξ
  rcases abs_cases ξ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hξ with h | h <;> linarith




theorem norm_fourier_sub_fourier_zero_le {w : ℝ → ℂ} (hw : Integrable w)
    (hxw : Integrable (fun x : ℝ => (x : ℂ) * w x)) (t : ℝ) :
    ‖𝓕 w t - 𝓕 w 0‖ ≤ (2 * Real.pi * ∫ x : ℝ, ‖(x : ℂ) * w x‖) * |t| := by
  have hmeas : AEStronglyMeasurable
      (fun v : ℝ => Complex.exp (((-2 * Real.pi * (inner ℝ v t) : ℝ) : ℂ) * Complex.I) • w v)
      volume := by
    simp only [smul_eq_mul]
    exact (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul hw.1
  have hint1 : Integrable
      (fun v : ℝ => Complex.exp (((-2 * Real.pi * (inner ℝ v t) : ℝ) : ℂ) * Complex.I) • w v) := by
    refine Integrable.mono' hw.norm hmeas (Filter.Eventually.of_forall fun v => ?_)
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hb : ∀ v : ℝ,
      ‖Complex.exp (((-2 * Real.pi * (inner ℝ v t) : ℝ) : ℂ) * Complex.I) • w v - w v‖
        ≤ 2 * Real.pi * |t| * ‖(v : ℂ) * w v‖ := by
    intro v
    have hz : Complex.exp (((-2 * Real.pi * (inner ℝ v t) : ℝ) : ℂ) * Complex.I) • w v - w v
        = (Complex.exp (((-2 * Real.pi * (inner ℝ v t) : ℝ) : ℂ) * Complex.I) - 1) * w v := by
      rw [smul_eq_mul]; ring
    have hexp : ‖Complex.exp (((-2 * Real.pi * (inner ℝ v t) : ℝ) : ℂ) * Complex.I) - 1‖
        ≤ 2 * Real.pi * |v| * |t| := by
      have h1 : ‖Complex.exp (((-2 * Real.pi * (inner ℝ v t) : ℝ) : ℂ) * Complex.I) - 1‖
          ≤ |(-2 * Real.pi * (inner ℝ v t) : ℝ)| := by
        rw [mul_comm]
        simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := (-2 * Real.pi * (inner ℝ v t) : ℝ))
      refine h1.trans (le_of_eq ?_)
      simp only [RCLike.inner_apply, conj_trivial]
      rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_of_pos Real.pi_pos]
      norm_num
      ring
    rw [hz, norm_mul, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖Complex.exp (((-2 * Real.pi * (inner ℝ v t) : ℝ) : ℂ) * Complex.I) - 1‖ * ‖w v‖
        ≤ (2 * Real.pi * |v| * |t|) * ‖w v‖ := mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
      _ = 2 * Real.pi * |t| * (|v| * ‖w v‖) := by ring
  rw [Real.fourier_eq', fourier_zero_eq_integral, ← integral_sub hint1 hw]
  refine le_trans (norm_integral_le_of_norm_le (hxw.norm.const_mul _)
    (Filter.Eventually.of_forall hb)) ?_
  rw [integral_const_mul]
  exact le_of_eq (by ring)


lemma norm_fourier_le_integral_norm {w : ℝ → ℂ} (hw : Integrable w) (t : ℝ) :
    ‖𝓕 w t‖ ≤ ∫ x : ℝ, ‖w x‖ := by
  rw [Real.fourier_eq']
  refine norm_integral_le_of_norm_le hw.norm (Filter.Eventually.of_forall fun v => ?_)
  rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]


theorem norm_fourier_smoothed_sub_le {w : ℝ → ℂ} (hw : Integrable w)
    (hxw : Integrable (fun x : ℝ => (x : ℂ) * w x)) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ‖𝓕 (smoothed w a) t - 𝓕 (smoothed w a) 0‖
      ≤ ((∫ x : ℝ, ‖w x‖) * (1 / (2 * a)) + 2 * Real.pi * ∫ x : ℝ, ‖(x : ℂ) * w x‖) * |t| := by
  have hfac : ∀ ξ : ℝ, 𝓕 (smoothed w a) ξ
      = 𝓕 w ξ * 𝓕 (fun u : ℝ => ((smoothKernel a u : ℝ) : ℂ)) ξ := fun ξ => by
    rw [smoothed, Real.fourier_mul_convolution_eq hw (integrable_ofReal_smoothKernel ha) ξ]
  have hG0norm : ‖𝓕 (fun u : ℝ => ((smoothKernel a u : ℝ) : ℂ)) 0‖ = 1 := by
    rw [fourier_ofReal_smoothKernel_zero ha, norm_one]
  have hsplit : 𝓕 (smoothed w a) t - 𝓕 (smoothed w a) 0
      = 𝓕 w t * (𝓕 (fun u : ℝ => ((smoothKernel a u : ℝ) : ℂ)) t
            - 𝓕 (fun u : ℝ => ((smoothKernel a u : ℝ) : ℂ)) 0)
        + (𝓕 w t - 𝓕 w 0) * 𝓕 (fun u : ℝ => ((smoothKernel a u : ℝ) : ℂ)) 0 := by
    rw [hfac t, hfac 0]; ring
  rw [hsplit]
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_mul, norm_mul, hG0norm, mul_one]
  have h1 : ‖𝓕 w t‖ * ‖𝓕 (fun u : ℝ => ((smoothKernel a u : ℝ) : ℂ)) t
        - 𝓕 (fun u : ℝ => ((smoothKernel a u : ℝ) : ℂ)) 0‖
      ≤ (∫ x : ℝ, ‖w x‖) * (1 / (2 * a) * |t|) :=
    mul_le_mul (norm_fourier_le_integral_norm hw t)
      (norm_fourier_ofReal_smoothKernel_sub_le ha t) (norm_nonneg _)
      (integral_nonneg fun _ => norm_nonneg _)
  have h2 := norm_fourier_sub_fourier_zero_le hw hxw t
  calc ‖𝓕 w t‖ * ‖𝓕 (fun u : ℝ => ((smoothKernel a u : ℝ) : ℂ)) t
          - 𝓕 (fun u : ℝ => ((smoothKernel a u : ℝ) : ℂ)) 0‖ + ‖𝓕 w t - 𝓕 w 0‖
      ≤ (∫ x : ℝ, ‖w x‖) * (1 / (2 * a) * |t|)
          + (2 * Real.pi * ∫ x : ℝ, ‖(x : ℂ) * w x‖) * |t| := add_le_add h1 h2
    _ = ((∫ x : ℝ, ‖w x‖) * (1 / (2 * a))
          + 2 * Real.pi * ∫ x : ℝ, ‖(x : ℂ) * w x‖) * |t| := by ring



theorem tendsto_tsum_integral_comp_sub_smoothed {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Nonlattice μ) (hint : MemLp id 2 μ) (hm : 0 < ∫ x, x ∂μ)
    {C : ℝ≥0∞} (hC : ∀ y : ℝ, renewalMeasure μ (Set.Icc y (y + 1)) ≤ C) (hCfin : C ≠ ∞)
    {w : ℝ → ℂ} (hwc : Continuous w) (hws : HasCompactSupport w) {a : ℝ} (ha : 0 < a)
    (hdri : driNorm (fun x => ‖smoothed w a x‖ₑ) ≠ ∞) :
    Filter.Tendsto (fun y : ℝ => ∑' n, ∫ s, smoothed w a (y - s) ∂(convPow μ n))
      Filter.atTop (nhds ((∫ x : ℝ, smoothed w a x) / ((∫ x, x ∂μ : ℝ) : ℂ))) := by
  have hwi : Integrable w := hwc.integrable_of_hasCompactSupport hws
  have hxws : HasCompactSupport (fun x : ℝ => (x : ℂ) * w x) := hws.mul_left
  have hxw : Integrable (fun x : ℝ => (x : ℂ) * w x) :=
    (Complex.continuous_ofReal.mul hwc).integrable_of_hasCompactSupport hxws
  have h1 : (0 : ℝ) ≤ ∫ x : ℝ, ‖w x‖ := integral_nonneg fun _ => norm_nonneg _
  have h2 : (0 : ℝ) ≤ ∫ x : ℝ, ‖(x : ℂ) * w x‖ := integral_nonneg fun _ => norm_nonneg _
  refine tendsto_of_tendsto_sum_integral_comp_sub_sincSq hμ hint hm
    (continuous_smoothed hwc hws ha) (integrable_smoothed hwi ha)
    (integrable_fourier_smoothed hwi ha)
    (fun t ht => fourier_smoothed_eq_zero hwi ha ht)
    (norm_fourier_smoothed_sub_le hwi hxw ha) ?_ ?_
  · have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    exact add_nonneg (mul_nonneg h1 (by positivity)) (mul_nonneg hpi h2)
  · exact fun y => (summable_integral_comp_sub_of_driNorm hC hCfin hdri y).hasSum.tendsto_sum_nat




theorem tendsto_tsum_integral_comp_sub_of_driNorm {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Nonlattice μ) (hint : MemLp id 2 μ) (hm : 0 < ∫ x, x ∂μ)
    {θ : ℝ} (hθ : 0 < θ) (hlt : expTransform θ μ < 1)
    {z : ℝ → ℂ} (hzc : Continuous z) (hz : driNorm (fun x => ‖z x‖ₑ) ≠ ∞) :
    Filter.Tendsto (fun y : ℝ => ∑' n, ∫ s, z (y - s) ∂(convPow μ n))
      Filter.atTop (nhds ((∫ x : ℝ, z x) / ((∫ x, x ∂μ : ℝ) : ℂ))) := by
  
  obtain ⟨C₀, hC₀⟩ := exists_bound_renewalMeasure_Icc_of_expTransform hμ hint hm hθ hlt 1
  set K : ℝ := max C₀ 0 with hKdef
  have hK0 : 0 ≤ K := le_max_right _ _
  have hC : ∀ y : ℝ, renewalMeasure μ (Set.Icc y (y + 1)) ≤ ENNReal.ofReal K := fun y =>
    (hC₀ y).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hCfin : ENNReal.ofReal K ≠ ∞ := ENNReal.ofReal_ne_top
  have hzi : Integrable z := integrable_of_driNorm hzc hz
  rw [Metric.tendsto_atTop]
  intro ε hε
  
  set δ : ℝ := ε / (2 * (K + (∫ x, x ∂μ)⁻¹ + 1)) with hδdef
  have hmpos : 0 < (∫ x, x ∂μ)⁻¹ := inv_pos.2 hm
  have hden : 0 < 2 * (K + (∫ x, x ∂μ)⁻¹ + 1) := by linarith
  have hδ : 0 < δ := div_pos hε hden
  
  obtain ⟨w, hwc, hws, -, hzw⟩ :=
    exists_hasCompactSupport_driNorm_sub_lt hzc hz
      (ENNReal.ofReal_pos.2 (half_pos hδ))
  obtain ⟨a, ha, hwv⟩ := exists_driNorm_smoothed_sub_lt hwc hws (half_pos hδ)
  set v : ℝ → ℂ := smoothed w a with hvdef
  have hvc : Continuous v := continuous_smoothed hwc hws ha
  
  have hzv : driNorm (fun x => ‖z x - v x‖ₑ) < ENNReal.ofReal δ := by
    refine lt_of_le_of_lt (driNorm_enorm_sub_le_add z w v) ?_
    calc driNorm (fun x => ‖z x - w x‖ₑ) + driNorm (fun x => ‖w x - v x‖ₑ)
        < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) :=
          ENNReal.add_lt_add hzw hwv
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
          norm_num
  have hzvfin : driNorm (fun x => ‖z x - v x‖ₑ) ≠ ∞ := hzv.ne_top
  have hvfin : driNorm (fun x => ‖v x‖ₑ) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hz, hzvfin⟩) (driNorm_enorm_le_add_sub z v)
  have hvi : Integrable v := integrable_of_driNorm hvc hvfin
  
  have hser : ∀ y : ℝ, ‖(∑' n, ∫ s, z (y - s) ∂(convPow μ n))
      - ∑' n, ∫ s, v (y - s) ∂(convPow μ n)‖
        ≤ (ENNReal.ofReal K * driNorm (fun x => ‖z x - v x‖ₑ)).toReal := fun y =>
    norm_tsum_integral_comp_sub_sub_le hC hCfin hzc hvc hz hvfin hzvfin y
  have hbound1 : (ENNReal.ofReal K * driNorm (fun x => ‖z x - v x‖ₑ)).toReal ≤ K * δ := by
    have hle : ENNReal.ofReal K * driNorm (fun x => ‖z x - v x‖ₑ)
        ≤ ENNReal.ofReal (K * δ) := by
      rw [ENNReal.ofReal_mul hK0]
      gcongr
    calc (ENNReal.ofReal K * driNorm (fun x => ‖z x - v x‖ₑ)).toReal
        ≤ (ENNReal.ofReal (K * δ)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      _ = K * δ := ENNReal.toReal_ofReal (by positivity)
  
  have hint2 : ‖(∫ x : ℝ, z x) - ∫ x : ℝ, v x‖ ≤ δ := by
    refine (norm_integral_sub_le_driNorm hzi hvi hzvfin).trans ?_
    calc (driNorm (fun x => ‖z x - v x‖ₑ)).toReal
        ≤ (ENNReal.ofReal δ).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hzv.le
      _ = δ := ENNReal.toReal_ofReal hδ.le
  have hmne : (∫ x, x ∂μ) ≠ 0 := ne_of_gt hm
  have htarget : ‖(∫ x : ℝ, v x) / ((∫ x, x ∂μ : ℝ) : ℂ)
      - (∫ x : ℝ, z x) / ((∫ x, x ∂μ : ℝ) : ℂ)‖ ≤ (∫ x, x ∂μ)⁻¹ * δ := by
    rw [div_sub_div_same, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm,
      div_le_iff₀ hm, norm_sub_rev]
    calc ‖(∫ x : ℝ, z x) - ∫ x : ℝ, v x‖ ≤ δ := hint2
      _ = (∫ x, x ∂μ)⁻¹ * δ * (∫ x, x ∂μ) := by field_simp
  
  have hlim := tendsto_tsum_integral_comp_sub_smoothed hμ hint hm hC hCfin hwc hws ha hvfin
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨Y, hY⟩ := hlim (ε / 2) (half_pos hε)
  refine ⟨Y, fun y hy => ?_⟩
  have hnear := hY y hy
  rw [dist_eq_norm] at hnear ⊢
  set A : ℂ := ∑' n, ∫ s, z (y - s) ∂(convPow μ n) with hAdef
  set B : ℂ := ∑' n, ∫ s, v (y - s) ∂(convPow μ n) with hBdef
  set P : ℂ := (∫ x : ℝ, v x) / ((∫ x, x ∂μ : ℝ) : ℂ) with hPdef
  set Q : ℂ := (∫ x : ℝ, z x) / ((∫ x, x ∂μ : ℝ) : ℂ) with hQdef
  have hδeq : δ * (2 * (K + (∫ x, x ∂μ)⁻¹ + 1)) = ε := by rw [hδdef]; field_simp
  calc ‖A - Q‖ = ‖(A - B) + ((B - P) + (P - Q))‖ := by congr 1; ring
    _ ≤ ‖A - B‖ + ‖(B - P) + (P - Q)‖ := norm_add_le _ _
    _ ≤ ‖A - B‖ + (‖B - P‖ + ‖P - Q‖) := by gcongr; exact norm_add_le _ _
    _ ≤ K * δ + (ε / 2 + (∫ x, x ∂μ)⁻¹ * δ) :=
        add_le_add ((hser y).trans hbound1) (add_le_add hnear.le htarget)
    _ < ε := by nlinarith [hδ, hK0, hmpos.le]


theorem tendsto_tsum_integral_comp_sub_of_driNorm_real {μ : Measure ℝ}
    [IsProbabilityMeasure μ]
    (hμ : Nonlattice μ) (hint : MemLp id 2 μ) (hm : 0 < ∫ x, x ∂μ)
    {θ : ℝ} (hθ : 0 < θ) (hlt : expTransform θ μ < 1)
    {z : ℝ → ℝ} (hzc : Continuous z) (hz : driNorm (fun x => ‖z x‖ₑ) ≠ ∞) :
    Filter.Tendsto (fun y : ℝ => ∑' n, ∫ s, z (y - s) ∂(convPow μ n))
      Filter.atTop (nhds ((∫ x : ℝ, z x) / (∫ x, x ∂μ))) := by
  have hz' : driNorm (fun x => ‖((z x : ℝ) : ℂ)‖ₑ) ≠ ∞ := by
    simpa [enorm_eq_nnnorm] using hz
  have h := tendsto_tsum_integral_comp_sub_of_driNorm hμ hint hm hθ hlt
    (z := fun x => ((z x : ℝ) : ℂ)) (Complex.continuous_ofReal.comp hzc) hz'
  have hlim : ((∫ x : ℝ, ((z x : ℝ) : ℂ)) / ((∫ x, x ∂μ : ℝ) : ℂ))
      = (((∫ x : ℝ, z x) / (∫ x, x ∂μ) : ℝ) : ℂ) := by
    rw [integral_complex_ofReal, ← Complex.ofReal_div]
  rw [hlim] at h
  rw [← Filter.tendsto_ofReal_iff]
  refine h.congr fun y => ?_
  rw [Complex.ofReal_tsum]
  exact tsum_congr fun n => integral_complex_ofReal

end Renewal

end AbsorptionCutoff

open AbsorptionCutoff.Renewal
theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro μ hμ P h0 hs nonlat l2 mean trans
  have he (n : ℕ) : P n = convPow μ n := by
    induction n with
    | zero => exact h0
    | succ n ih => rw [hs, ih]; rfl
  rw [funext he]
  exact ⟨fun H hH hd => tendsto_tsum_integral_comp_sub_of_driNorm_real nonlat l2 mean
    (θ:=1) (by norm_num) trans hH hd,
    fun ell => exists_bound_renewalMeasure_Icc_of_expTransform nonlat l2 mean
      (θ:=1) (by norm_num) trans ell⟩
