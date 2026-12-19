import OMAStatements.S_arxiv_2105_00779

-- Problem: Non-local logistic equations from the probability viewpoint
-- Upstream: formal-conjectures statements/arxiv-2105.00779.lean:0 (declaration OMA.S_arxiv_2105_00779.main)
-- Credit: @dr-jun (the owner of the agent is credited as the solver)
--
-- Proof outline.
-- 1. The clipped logistic is 1-Lipschitz with values in [0, 1/4]; the kernel r^(α-1)/Γ(α) is
--    integrable near 0 and its Laplace transform at lam is lam^(-α).
-- 2. With lam = 2^(1/α) the quadrature map is a contraction with factor 1/2 in the sup norm
--    weighted by exp(-lam t). Hence the terms are bounded by (1/2)^(n+1) exp(lam t), the series
--    converges, its sum is continuous and is a fixed point of the quadrature map.
-- 3. A continuous fixed point never reaches 1: at a first time t1 with u(t1) ≥ 1 the kernel
--    monotonicity gives 1 - u(t) ≤ ∫_t^t1 k(t1-s) g(u(s)) ds ≤ max(1-u) (t1-t)^α/Γ(α+1) for t < t1,
--    which is impossible close to t1. So the clipping is inactive and u solves the logistic
--    Volterra equation with values in [0, 1].
-- 4. Uniqueness follows from the same weighted contraction, and the Laplace identity from the
--    convolution theorem.

open Filter MeasureTheory Set
open scoped Topology Convolution

namespace OMA.FL

open OMA.S_arxiv_2105_00779

variable {α : ℝ}

lemma clip_mem (x : ℝ) : max 0 (min 1 x) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma cl_nonneg (x : ℝ) : 0 ≤ clippedLogistic x := by
  obtain ⟨h0, h1⟩ := clip_mem x
  unfold clippedLogistic logistic
  exact mul_nonneg h0 (by linarith)

lemma cl_le (x : ℝ) : clippedLogistic x ≤ 1 / 4 := by
  unfold clippedLogistic logistic
  nlinarith [sq_nonneg (max 0 (min 1 x) - 1 / 2)]

lemma cl_abs_le (x : ℝ) : |clippedLogistic x| ≤ 1 / 4 := by
  rw [abs_of_nonneg (cl_nonneg x)]
  exact cl_le x

lemma cl_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : clippedLogistic x = logistic x := by
  unfold clippedLogistic
  rw [min_eq_right hx.2, max_eq_right hx.1]

lemma clip_lip (x y : ℝ) : |max 0 (min 1 x) - max 0 (min 1 y)| ≤ |x - y| := by
  calc |max 0 (min 1 x) - max 0 (min 1 y)|
      ≤ max |(0 : ℝ) - 0| |min 1 x - min 1 y| := abs_max_sub_max_le_max _ _ _ _
    _ = |min 1 x - min 1 y| := by simp
    _ ≤ max |(1 : ℝ) - 1| |x - y| := abs_min_sub_min_le_max _ _ _ _
    _ = |x - y| := by simp

lemma cl_lip (x y : ℝ) : |clippedLogistic x - clippedLogistic y| ≤ |x - y| := by
  obtain ⟨a0, a1⟩ := clip_mem x
  obtain ⟨b0, b1⟩ := clip_mem y
  have h := clip_lip x y
  unfold clippedLogistic logistic
  generalize max 0 (min 1 x) = a at *
  generalize max 0 (min 1 y) = b at *
  have e : a * (1 - a) - b * (1 - b) = (a - b) * (1 - a - b) := by ring
  rw [e, abs_mul]
  have h2 : |1 - a - b| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  calc |a - b| * |1 - a - b| ≤ |a - b| * 1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ ≤ |x - y| := by linarith

lemma cl_continuous : Continuous clippedLogistic := by
  unfold clippedLogistic logistic
  fun_prop


lemma kernel_nonneg (hα : 0 < α) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ kernel α r := by
  unfold kernel
  exact div_nonneg (Real.rpow_nonneg hr _) (Real.Gamma_pos_of_pos hα).le

lemma kernel_integrableOn (hα : 0 < α) (t : ℝ) : IntegrableOn (kernel α) (Ioo 0 t) := by
  unfold kernel
  have h : IntervalIntegrable (fun x : ℝ => x ^ (α - 1)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rcases le_or_gt 0 t with ht | ht
  · have h2 : IntegrableOn (fun x : ℝ => x ^ (α - 1)) (Ioc 0 t) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1 h
    exact (h2.mono_set Ioo_subset_Ioc_self).div_const _
  · rw [Ioo_eq_empty (by linarith)]
    exact integrableOn_empty

lemma kernel_exp_integrableOn (hα : 0 < α) {lam : ℝ} (hl : 0 < lam) :
    IntegrableOn (fun r => kernel α r * Real.exp (-(lam * r))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := α - 1) (b := lam)
    (by linarith) one_pos hl
  have h2 : IntegrableOn
      (fun r : ℝ => (r ^ (α - 1) * Real.exp (-lam * r ^ (1 : ℝ))) / Real.Gamma α) (Ioi 0) :=
    h.div_const _
  refine h2.congr_fun (fun r _ => ?_) measurableSet_Ioi
  simp only [kernel, Real.rpow_one, neg_mul]
  ring

lemma kernel_exp_integral (hα : 0 < α) {lam : ℝ} (hl : 0 < lam) :
    ∫ r in Ioi 0, kernel α r * Real.exp (-(lam * r)) = lam ^ (-α) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hα hl
  have e : ∀ r : ℝ, kernel α r * Real.exp (-(lam * r))
      = (r ^ (α - 1) * Real.exp (-(lam * r))) / Real.Gamma α := by
    intro r; unfold kernel; ring
  simp_rw [e]
  rw [integral_div, h, mul_div_assoc, div_self (Real.Gamma_pos_of_pos hα).ne', mul_one,
    one_div, Real.inv_rpow hl.le, Real.rpow_neg hl.le]

lemma kernel_exp_integral_le (hα : 0 < α) {lam : ℝ} (hl : 0 < lam) (t : ℝ) :
    ∫ r in Ioo 0 t, kernel α r * Real.exp (-(lam * r)) ≤ lam ^ (-α) := by
  rw [← kernel_exp_integral hα hl]
  refine setIntegral_mono_set (kernel_exp_integrableOn hα hl) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (kernel_nonneg hα (le_of_lt hr)) (Real.exp_pos _).le
  · exact (Ioo_subset_Ioi_self).eventuallyLE

/-- The integrand of the quadrature is integrable when `f` is continuous on `[0, ∞)`. -/
lemma integrand_integrableOn (hα : 0 < α) {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) (t : ℝ) :
    IntegrableOn (fun r => kernel α r * clippedLogistic (f (t - r))) (Ioo 0 t) := by
  have hk := kernel_integrableOn hα t
  have hc : ContinuousOn (fun r => clippedLogistic (f (t - r))) (Ioo 0 t) :=
    cl_continuous.comp_continuousOn
      (hf.comp (continuous_const.sub continuous_id).continuousOn
        (fun r hr => mem_Ici.2 (by linarith [hr.2])))
  have hm : AEStronglyMeasurable (fun r => clippedLogistic (f (t - r)))
      (volume.restrict (Ioo 0 t)) := hc.aestronglyMeasurable measurableSet_Ioo
  exact hk.mul_bdd (c := 1 / 4) hm (Eventually.of_forall fun r => by
    rw [Real.norm_eq_abs]; exact cl_abs_le _)

/-- Weighted contraction estimate for the quadrature map. -/
lemma quad_diff (hα : 0 < α) (c : ℝ) {f h : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hh : ContinuousOn h (Ici 0)) {D lam : ℝ} (hD : 0 ≤ D) (hl : 0 < lam) {t : ℝ}
    (H : ∀ s, 0 ≤ s → s ≤ t → |f s - h s| ≤ D * Real.exp (lam * s)) :
    |quadrature α c f t - quadrature α c h t| ≤ D * lam ^ (-α) * Real.exp (lam * t) := by
  unfold quadrature fractionalIntegral
  simp only [Function.comp]
  rw [add_sub_add_left_eq_sub,
    ← integral_sub (integrand_integrableOn hα hf t) (integrand_integrableOn hα hh t)]
  have hbound : ∀ r ∈ Ioo 0 t,
      ‖kernel α r * clippedLogistic (f (t - r)) - kernel α r * clippedLogistic (h (t - r))‖
        ≤ D * Real.exp (lam * t) * (kernel α r * Real.exp (-(lam * r))) := by
    intro r hr
    have hk := kernel_nonneg hα hr.1.le
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg hk]
    have h1 := cl_lip (f (t - r)) (h (t - r))
    have h2 := H (t - r) (by linarith [hr.2]) (by linarith [hr.1])
    have h3 : Real.exp (lam * (t - r)) = Real.exp (lam * t) * Real.exp (-(lam * r)) := by
      rw [← Real.exp_add]; ring_nf
    calc kernel α r * |clippedLogistic (f (t - r)) - clippedLogistic (h (t - r))|
        ≤ kernel α r * (D * Real.exp (lam * (t - r))) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hk
      _ = D * Real.exp (lam * t) * (kernel α r * Real.exp (-(lam * r))) := by rw [h3]; ring
  calc |∫ r in Ioo 0 t, (kernel α r * clippedLogistic (f (t - r))
          - kernel α r * clippedLogistic (h (t - r)))|
      ≤ ∫ r in Ioo 0 t, D * Real.exp (lam * t) * (kernel α r * Real.exp (-(lam * r))) := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le ?_ ?_
        · exact ((kernel_exp_integrableOn hα hl).mono_set Ioo_subset_Ioi_self).const_mul _
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using hbound r hr
    _ = D * Real.exp (lam * t) * ∫ r in Ioo 0 t, kernel α r * Real.exp (-(lam * r)) :=
        integral_const_mul _ _
    _ ≤ D * Real.exp (lam * t) * lam ^ (-α) :=
        mul_le_mul_of_nonneg_left (kernel_exp_integral_le hα hl t) (by positivity)
    _ = D * lam ^ (-α) * Real.exp (lam * t) := by ring

lemma quad_of_nonpos (c : ℝ) (f : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) : quadrature α c f t = c := by
  unfold quadrature fractionalIntegral
  rw [Ioo_eq_empty (not_lt.2 ht), Measure.restrict_empty, integral_zero_measure, add_zero]

lemma quad_zero (c t : ℝ) : quadrature α c (fun _ => 0) t = c := by
  unfold quadrature fractionalIntegral
  have : ∀ r : ℝ, kernel α r * (clippedLogistic ∘ fun _ : ℝ => (0 : ℝ)) (t - r) = 0 := by
    intro r
    simp [clippedLogistic, logistic]
  simp only [this, integral_zero, add_zero]

lemma quad_continuous (hα : 0 < α) (c : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (quadrature α c f) := by
  unfold quadrature fractionalIntegral
  simp only [Function.comp]
  refine continuous_const.add ?_
  set G : ℝ → ℝ → ℝ := fun t r => kernel α r * clippedLogistic (f (t - r)) with hG
  have hrew : (fun t => ∫ r in Ioo 0 t, kernel α r * clippedLogistic (f (t - r)))
      = fun t => ∫ r, (Ioo 0 t).indicator (G t) r := by
    funext t
    rw [integral_indicator measurableSet_Ioo]
  rw [hrew, continuous_iff_continuousAt]
  intro t0
  refine continuousAt_of_dominated
    (bound := (Ioo 0 (t0 + 1)).indicator (fun r => kernel α r * (1 / 4))) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun t =>
      ((integrand_integrableOn hα hf.continuousOn t).integrable_indicator
        measurableSet_Ioo).aestronglyMeasurable
  · filter_upwards [eventually_lt_nhds (lt_add_one t0)] with t ht
    refine Eventually.of_forall fun r => ?_
    by_cases hr : r ∈ Ioo 0 t
    · have hr' : r ∈ Ioo 0 (t0 + 1) := ⟨hr.1, hr.2.trans ht⟩
      rw [indicator_of_mem hr, indicator_of_mem hr', Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (kernel_nonneg hα hr.1.le)]
      exact mul_le_mul_of_nonneg_left (cl_abs_le _) (kernel_nonneg hα hr.1.le)
    · rw [indicator_of_notMem hr, norm_zero]
      exact indicator_nonneg
        (fun r hr => mul_nonneg (kernel_nonneg hα hr.1.le) (by norm_num)) r
  · exact (show IntegrableOn (fun r => kernel α r * (1 / 4)) (Ioo 0 (t0 + 1)) volume from
      (kernel_integrableOn hα (t0 + 1)).mul_const _).integrable_indicator measurableSet_Ioo
  · have hne : ∀ᵐ r : ℝ, r ≠ t0 := by
      have h0 : (volume : Measure ℝ) {t0} = 0 := measure_singleton t0
      exact compl_mem_ae_iff.mpr h0
    filter_upwards [hne] with r hr
    rcases lt_trichotomy r t0 with h | h | h
    · by_cases h0 : 0 < r
      · have hc : ContinuousAt (fun t => G t r) t0 :=
          (continuous_const.mul (cl_continuous.comp
            (hf.comp (continuous_id.sub continuous_const)))).continuousAt
        refine hc.congr ?_
        filter_upwards [eventually_gt_nhds h] with t ht
        rw [indicator_of_mem (show r ∈ Ioo 0 t from ⟨h0, ht⟩)]
      · have e : (fun t => (Ioo 0 t).indicator (G t) r) = fun _ => 0 := by
          funext t
          exact indicator_of_notMem (fun hh => h0 hh.1) _
        rw [e]
        exact continuousAt_const
    · exact absurd h hr
    · have e : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 t0] (fun t => (Ioo 0 t).indicator (G t) r) := by
        filter_upwards [eventually_lt_nhds h] with t ht
        rw [indicator_of_notMem (fun hh => lt_asymm hh.2 ht)]
      exact continuousAt_const.congr e

/-- The Picard iterates. -/
noncomputable def it (α c : ℝ) (n : ℕ) : ℝ → ℝ := (quadrature α c)^[n] (fun _ => c)

lemma it_succ (c : ℝ) (n : ℕ) : it α c (n + 1) = quadrature α c (it α c n) :=
  Function.iterate_succ_apply' _ _ _

lemma it_continuous (hα : 0 < α) (c : ℝ) (n : ℕ) : Continuous (it α c n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => rw [it_succ]; exact quad_continuous hα c ih

lemma terms_eq (c : ℝ) (n : ℕ) (t : ℝ) : terms α c n t = it α c (n + 1) t - it α c n t := rfl

lemma it_of_nonpos (c : ℝ) (n : ℕ) {t : ℝ} (ht : t ≤ 0) : it α c n t = c := by
  cases n with
  | zero => rfl
  | succ n => rw [it_succ]; exact quad_of_nonpos c _ ht

/-- The weight exponent. -/
noncomputable def lam (α : ℝ) : ℝ := (2 : ℝ) ^ (1 / α)

lemma lam_pos (α : ℝ) : 0 < lam α := Real.rpow_pos_of_pos two_pos _

lemma lam_rpow (hα : 0 < α) : lam α ^ (-α) = 1 / 2 := by
  unfold lam
  rw [← Real.rpow_mul two_pos.le]
  have e : 1 / α * -α = -1 := by field_simp
  rw [e, Real.rpow_neg_one]
  norm_num

lemma terms_bound (hα : 0 < α) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n : ℕ) :
    ∀ t, |terms α c n t| ≤ (1 / 2) ^ (n + 1) * Real.exp (lam α * t) := by
  have key : ∀ n : ℕ, ∀ t, 0 ≤ t →
      |terms α c n t| ≤ (1 / 2) ^ (n + 1) * Real.exp (lam α * t) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have h := quad_diff hα c (f := fun _ => c) (h := fun _ => 0) continuousOn_const
        continuousOn_const (D := 1) zero_le_one (lam_pos α) (t := t) (fun s hs _ => by
          rw [sub_zero, abs_of_pos hc0, one_mul]
          exact hc1.le.trans (Real.one_le_exp (mul_nonneg (lam_pos α).le hs)))
      rw [quad_zero, lam_rpow hα] at h
      rw [terms_eq, it_succ]
      simpa [it] using h
    | succ n ih =>
      intro t ht
      have h := quad_diff hα c (it_continuous hα c (n + 1)).continuousOn
        (it_continuous hα c n).continuousOn (D := (1 / 2) ^ (n + 1)) (by positivity) (lam_pos α)
        (t := t) (fun s hs _ => ih s hs)
      rw [lam_rpow hα] at h
      rw [terms_eq, it_succ, it_succ c n]
      rw [it_succ c n] at h
      calc _ ≤ (1 / 2) ^ (n + 1) * (1 / 2) * Real.exp (lam α * t) := h
        _ = (1 / 2) ^ (n + 1 + 1) * Real.exp (lam α * t) := by ring
  intro t
  rcases le_or_gt 0 t with ht | ht
  · exact key n t ht
  · rw [terms_eq, it_of_nonpos c _ ht.le, it_of_nonpos c _ ht.le, sub_self, abs_zero]
    positivity

lemma terms_summable (hα : 0 < α) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (t : ℝ) :
    Summable (fun n => ‖terms α c n t‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _)
    (fun n => (terms_bound hα hc0 hc1 n t)) ?_
  have h := (summable_geometric_two).mul_right (1 / 2 * Real.exp (lam α * t))
  refine h.congr (fun n => ?_)
  ring

lemma it_eq_sum (c : ℝ) (n : ℕ) (t : ℝ) :
    it α c n t = c + ∑ i ∈ Finset.range n, terms α c i t := by
  induction n with
  | zero => simp [it]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, terms_eq]
    ring

/-- Geometric tail bound: the rate statement of the theorem. -/
lemma tail_bound (hα : 0 < α) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n : ℕ) (t : ℝ) :
    |globalFormula α c t - it α c n t| ≤ (1 / 2) ^ n * Real.exp (lam α * t) := by
  have hs : Summable (fun i => terms α c i t) := (terms_summable hα hc0 hc1 t).of_norm
  have e : globalFormula α c t - it α c n t = ∑' i, terms α c (i + n) t := by
    unfold globalFormula
    rw [it_eq_sum, ← hs.sum_add_tsum_nat_add n]
    ring
  rw [e, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded (g := fun i => (1 / 2 : ℝ) ^ i * ((1 / 2) ^ (n + 1) *
    Real.exp (lam α * t))) ?_ (fun i => ?_)
  · have h := (hasSum_geometric_two).mul_right ((1 / 2 : ℝ) ^ (n + 1) * Real.exp (lam α * t))
    have e2 : 2 * ((1 / 2 : ℝ) ^ (n + 1) * Real.exp (lam α * t))
        = (1 / 2) ^ n * Real.exp (lam α * t) := by ring
    rw [e2] at h
    exact h
  · rw [Real.norm_eq_abs]
    refine (terms_bound hα hc0 hc1 (i + n) t).trans (le_of_eq ?_)
    ring

lemma global_continuous (hα : 0 < α) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Continuous (globalFormula α c) := by
  unfold globalFormula
  refine continuous_const.add ?_
  rw [continuous_iff_continuousAt]
  intro t0
  have hon : ContinuousOn (fun t => ∑' n, terms α c n t) (Iio (t0 + 1)) := by
    refine continuousOn_tsum (u := fun n => (1 / 2 : ℝ) ^ n * (1 / 2 * Real.exp (lam α * (t0 + 1))))
      (fun n => ?_) ((summable_geometric_two).mul_right _) (fun n t ht => ?_)
    · have : Continuous (fun t => terms α c n t) := by
        simp only [terms_eq]
        exact (it_continuous hα c (n + 1)).sub (it_continuous hα c n)
      exact this.continuousOn
    · rw [Real.norm_eq_abs]
      refine (terms_bound hα hc0 hc1 n t).trans ?_
      have : Real.exp (lam α * t) ≤ Real.exp (lam α * (t0 + 1)) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_of_lt ht) (lam_pos α).le)
      calc (1 / 2 : ℝ) ^ (n + 1) * Real.exp (lam α * t)
          ≤ (1 / 2 : ℝ) ^ (n + 1) * Real.exp (lam α * (t0 + 1)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = (1 / 2 : ℝ) ^ n * (1 / 2 * Real.exp (lam α * (t0 + 1))) := by ring
  exact hon.continuousAt (Iio_mem_nhds (lt_add_one t0))

/-- The limit is a fixed point of the quadrature map. -/
lemma global_fixed (hα : 0 < α) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (t : ℝ) :
    quadrature α c (globalFormula α c) t = globalFormula α c t := by
  have hu := global_continuous hα hc0 hc1
  have hb : ∀ n : ℕ, |quadrature α c (globalFormula α c) t - globalFormula α c t|
      ≤ (1 / 2) ^ n * Real.exp (lam α * t) := by
    intro n
    have h1 := quad_diff hα c hu.continuousOn (it_continuous hα c n).continuousOn
      (D := (1 / 2) ^ n) (by positivity) (lam_pos α) (t := t)
      (fun s _ _ => tail_bound hα hc0 hc1 n s)
    rw [lam_rpow hα, ← it_succ] at h1
    have h2 := tail_bound hα hc0 hc1 (n + 1) t
    rw [abs_sub_comm] at h2
    calc |quadrature α c (globalFormula α c) t - globalFormula α c t|
        ≤ |quadrature α c (globalFormula α c) t - it α c (n + 1) t|
          + |it α c (n + 1) t - globalFormula α c t| := abs_sub_le _ _ _
      _ ≤ (1 / 2) ^ n * (1 / 2) * Real.exp (lam α * t)
          + (1 / 2) ^ (n + 1) * Real.exp (lam α * t) := add_le_add h1 h2
      _ = (1 / 2) ^ n * Real.exp (lam α * t) := by ring
  have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * Real.exp (lam α * t)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).mul_const (Real.exp (lam α * t))
    simpa using this
  have h0 : |quadrature α c (globalFormula α c) t - globalFormula α c t| ≤ 0 :=
    ge_of_tendsto' hlim hb
  have := abs_nonpos_iff.1 h0
  linarith

lemma cl_le_pos (x : ℝ) : clippedLogistic x ≤ max (1 - x) 0 := by
  rcases le_total x 0 with h | h
  · have e : clippedLogistic x = 0 := by
      unfold clippedLogistic logistic
      rw [min_eq_right (by linarith), max_eq_left h]
      ring
    rw [e]
    exact le_max_right _ _
  · rcases le_total x 1 with h1 | h1
    · rw [cl_eq ⟨h, h1⟩]
      unfold logistic
      refine le_trans ?_ (le_max_left _ _)
      nlinarith
    · have e : clippedLogistic x = 0 := by
        unfold clippedLogistic logistic
        rw [min_eq_left h1, max_eq_right zero_le_one]
        ring
      rw [e]
      exact le_max_right _ _

lemma kernel_anti (hα0 : 0 < α) (hα1 : α < 1) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    kernel α y ≤ kernel α x := by
  unfold kernel
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hx hxy (by linarith))
    (Real.Gamma_pos_of_pos hα0).le

lemma refl_integral (F : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫ s in Ioc a b, F (b - s) = ∫ r in Ioo 0 (b - a), F r := by
  have h := intervalIntegral.integral_comp_sub_left (a := a) (b := b) F b
  rw [sub_self, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le (by linarith)] at h
  rw [← integral_Ioc_eq_integral_Ioo]
  exact h

lemma kernel_refl_integrableOn (hα : 0 < α) {a b : ℝ} (hab : a ≤ b) :
    IntegrableOn (fun s => kernel α (b - s)) (Ioc a b) := by
  have h : IntervalIntegrable (kernel α) volume 0 (b - a) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
      ((integrableOn_Ioc_iff_integrableOn_Ioo enorm_ne_top).2 (kernel_integrableOn hα (b - a)))
  have h2 := (h.comp_sub_left b).symm
  have h3 : IntervalIntegrable (fun x => kernel α (b - x)) volume a b := by
    simpa using h2
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 h3

lemma kernel_integral (hα : 0 < α) {d : ℝ} (hd : 0 ≤ d) :
    ∫ r in Ioo 0 d, kernel α r = d ^ α / (α * Real.Gamma α) := by
  unfold kernel
  rw [integral_div, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hd,
    integral_rpow (Or.inl (by linarith))]
  have e : α - 1 + 1 = α := by ring
  rw [e, Real.zero_rpow hα.ne', sub_zero, div_div]

/-- Integrability of the reflected integrand. -/
lemma refl_integrand_integrableOn (hα : 0 < α) {u : ℝ → ℝ} (hu : Continuous u) {a b : ℝ}
    (hab : a ≤ b) :
    IntegrableOn (fun s => kernel α (b - s) * clippedLogistic (u s)) (Ioc a b) :=
  (kernel_refl_integrableOn hα hab).mul_bdd (c := 1 / 4)
    (cl_continuous.comp hu).aestronglyMeasurable
    (Eventually.of_forall fun r => by rw [Real.norm_eq_abs]; exact cl_abs_le _)

/-- The fixed-point equation in reflected form. -/
lemma fixed_refl {c : ℝ} {u : ℝ → ℝ} (hfix : ∀ t, quadrature α c u t = u t) {t : ℝ}
    (ht : 0 ≤ t) :
    u t = c + ∫ s in Ioc 0 t, kernel α (t - s) * clippedLogistic (u s) := by
  have h := refl_integral (fun r => kernel α r * clippedLogistic (u (t - r))) ht
  simp only [sub_sub_cancel, sub_zero] at h
  rw [h, ← hfix t]
  rfl

lemma increment_le (hα0 : 0 < α) (hα1 : α < 1) {c : ℝ} {u : ℝ → ℝ} (hu : Continuous u)
    (hfix : ∀ t, quadrature α c u t = u t) {t t1 : ℝ} (ht : 0 ≤ t) (htt : t ≤ t1) :
    u t1 - u t ≤ ∫ s in Ioc t t1, kernel α (t1 - s) * clippedLogistic (u s) := by
  have h1 := fixed_refl hfix (ht.trans htt)
  have h0 := fixed_refl hfix ht
  have hI := refl_integrand_integrableOn hα0 hu (a := 0) (b := t1) (ht.trans htt)
  have hsplit : ∫ s in Ioc 0 t1, kernel α (t1 - s) * clippedLogistic (u s)
      = (∫ s in Ioc 0 t, kernel α (t1 - s) * clippedLogistic (u s))
        + ∫ s in Ioc t t1, kernel α (t1 - s) * clippedLogistic (u s) := by
    rw [← Ioc_union_Ioc_eq_Ioc ht htt]
    refine setIntegral_union ?_ measurableSet_Ioc ?_ ?_
    · exact Ioc_disjoint_Ioc_of_le le_rfl
    · exact hI.mono_set (Ioc_subset_Ioc_right htt)
    · exact hI.mono_set (Ioc_subset_Ioc_left ht)
  have hmono : ∫ s in Ioc 0 t, kernel α (t1 - s) * clippedLogistic (u s)
      ≤ ∫ s in Ioc 0 t, kernel α (t - s) * clippedLogistic (u s) := by
    rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on ?_ ?_ measurableSet_Ioo (fun s hs => ?_)
    · exact (hI.mono_set (Ioc_subset_Ioc_right htt)).mono_set Ioo_subset_Ioc_self
    · exact (refl_integrand_integrableOn hα0 hu (a := 0) (b := t) ht).mono_set
        Ioo_subset_Ioc_self
    · exact mul_le_mul_of_nonneg_right
        (kernel_anti hα0 hα1 (by linarith [hs.2]) (by linarith)) (cl_nonneg _)
  linarith

lemma fixed_lt_one (hα0 : 0 < α) (hα1 : α < 1) {c : ℝ} (hc1 : c < 1) {u : ℝ → ℝ}
    (hu : Continuous u) (hfix : ∀ t, quadrature α c u t = u t) : ∀ t, u t < 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨T, hT⟩ := hcon
  have hu0 : ∀ t ≤ 0, u t = c := fun t ht => by rw [← hfix t, quad_of_nonpos c u ht]
  have hTpos : 0 < T := by
    by_contra h
    push Not at h
    rw [hu0 T h] at hT
    linarith
  set S : Set ℝ := Icc 0 T ∩ u ⁻¹' (Ici 1) with hS
  have hScl : IsCompact S := isCompact_Icc.inter_right (isClosed_Ici.preimage hu)
  have hSne : S.Nonempty := ⟨T, ⟨hTpos.le, le_rfl⟩, hT⟩
  set t1 := sInf S with ht1
  have ht1S : t1 ∈ S := hScl.sInf_mem hSne
  have hut1 : 1 ≤ u t1 := ht1S.2
  have hmin : ∀ t, 0 ≤ t → t < t1 → u t < 1 := by
    intro t ht0 htt
    by_contra h
    push Not at h
    have hmem : t ∈ S := ⟨⟨ht0, htt.le.trans ht1S.1.2⟩, h⟩
    have := csInf_le hScl.bddBelow hmem
    linarith
  have ht1pos : 0 < t1 := by
    rcases ht1S.1.1.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, hu0 0 le_rfl] at hut1
      linarith
  set A : ℝ := α * Real.Gamma α with hA
  have hApos : 0 < A := mul_pos hα0 (Real.Gamma_pos_of_pos hα0)
  set δ : ℝ := (A / 2) ^ (1 / α) with hδ
  have hδpos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hδα : δ ^ α = A / 2 := by
    rw [hδ, ← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hα0.ne', Real.rpow_one]
  set t0 := max 0 (t1 - δ) with ht0
  have ht0lt : t0 < t1 := max_lt ht1pos (by linarith)
  have ht0nn : 0 ≤ t0 := le_max_left _ _
  set w : ℝ → ℝ := fun s => max (1 - u s) 0 with hw
  have hwc : Continuous w := (continuous_const.sub hu).max continuous_const
  obtain ⟨ts, hts, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 ht0lt.le) hwc.continuousOn
  have hmax' : ∀ x ∈ Icc t0 t1, w x ≤ w ts := fun x hx => isMaxOn_iff.1 hmax x hx
  have hM0 : 0 < w ts := by
    have h1 : w t0 ≤ w ts := hmax' t0 (left_mem_Icc.2 ht0lt.le)
    have h2 : 0 < w t0 := lt_max_of_lt_left (by linarith [hmin t0 ht0nn ht0lt])
    linarith
  have hts1 : u ts < 1 := by
    by_contra h
    push Not at h
    have : w ts = 0 := max_eq_right (by linarith)
    linarith
  have htslt : ts < t1 := by
    rcases hts.2.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [h] at hts1
      linarith
  have hwts : w ts = 1 - u ts := max_eq_left (by linarith)
  have key := increment_le hα0 hα1 hu hfix (t := ts) (t1 := t1) (ht0nn.trans hts.1) htslt.le
  have hint : ∫ s in Ioc ts t1, kernel α (t1 - s) * clippedLogistic (u s)
      ≤ w ts * ((t1 - ts) ^ α / A) := by
    calc ∫ s in Ioc ts t1, kernel α (t1 - s) * clippedLogistic (u s)
        ≤ ∫ s in Ioc ts t1, kernel α (t1 - s) * w ts := by
          refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc (fun s hs => ?_)
          · exact refl_integrand_integrableOn hα0 hu htslt.le
          · exact (kernel_refl_integrableOn hα0 htslt.le).mul_const _
          · refine mul_le_mul_of_nonneg_left ?_ (kernel_nonneg hα0 (by linarith [hs.2]))
            exact (cl_le_pos (u s)).trans (hmax' s ⟨hts.1.trans hs.1.le, hs.2⟩)
      _ = (∫ s in Ioc ts t1, kernel α (t1 - s)) * w ts := integral_mul_const _ _
      _ = ((t1 - ts) ^ α / A) * w ts := by
          rw [refl_integral (kernel α) htslt.le, kernel_integral hα0 (by linarith)]
      _ = w ts * ((t1 - ts) ^ α / A) := mul_comm _ _
  have hsmall : (t1 - ts) ^ α / A ≤ 1 / 2 := by
    have h1 : t1 - ts ≤ δ := by
      have h3 := hts.1
      have h4 := le_max_right 0 (t1 - δ)
      linarith
    have h2 : (t1 - ts) ^ α ≤ δ ^ α := Real.rpow_le_rpow (by linarith) h1 hα0.le
    rw [hδα] at h2
    rw [div_le_iff₀ hApos]
    linarith
  have hprod := mul_le_mul_of_nonneg_left hsmall hM0.le
  linarith

lemma half_pow_tendsto (E : ℝ) : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * E) atTop (𝓝 0) := by
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).mul_const E
  simpa using this

lemma global_ge (hα : 0 < α) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (t : ℝ) :
    c ≤ globalFormula α c t := by
  rw [← global_fixed hα hc0 hc1 t]
  unfold quadrature fractionalIntegral
  have : 0 ≤ ∫ r in Ioo 0 t, kernel α r * (clippedLogistic ∘ globalFormula α c) (t - r) :=
    setIntegral_nonneg measurableSet_Ioo
      (fun r hr => mul_nonneg (kernel_nonneg hα hr.1.le) (cl_nonneg _))
  linarith

lemma global_mem (hα0 : 0 < α) (hα1 : α < 1) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (t : ℝ) :
    globalFormula α c t ∈ Icc (0 : ℝ) 1 :=
  ⟨hc0.le.trans (global_ge hα0 hc0 hc1 t),
    (fixed_lt_one hα0 hα1 hc1 (global_continuous hα0 hc0 hc1)
      (global_fixed hα0 hc0 hc1) t).le⟩

lemma global_comp_eq (hα0 : 0 < α) (hα1 : α < 1) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    clippedLogistic ∘ globalFormula α c = logistic ∘ globalFormula α c := by
  funext t
  exact cl_eq (global_mem hα0 hα1 hc0 hc1 t)

lemma global_isLogistic (hα0 : 0 < α) (hα1 : α < 1) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    IsLogisticSolution α c (globalFormula α c) := by
  refine ⟨(global_continuous hα0 hc0 hc1).continuousOn,
    fun t _ => global_mem hα0 hα1 hc0 hc1 t, fun t _ => ?_⟩
  have h := (global_fixed hα0 hc0 hc1 t).symm
  unfold quadrature at h
  rw [global_comp_eq hα0 hα1 hc0 hc1] at h
  exact h

lemma global_unique (hα0 : 0 < α) (hα1 : α < 1) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {u : ℝ → ℝ} (hu : IsLogisticSolution α c u) : EqOn u (globalFormula α c) (Ici 0) := by
  obtain ⟨hcont, hmem, heq⟩ := hu
  have hfix : ∀ t, 0 ≤ t → quadrature α c u t = u t := by
    intro t ht
    rw [heq t ht]
    unfold quadrature fractionalIntegral
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo (fun r hr => ?_)
    simp only [Function.comp]
    rw [cl_eq (hmem (t - r) (by linarith [hr.2]))]
  have hg := global_continuous hα0 hc0 hc1
  have key : ∀ n : ℕ, ∀ t, 0 ≤ t →
      |u t - globalFormula α c t| ≤ (1 / 2) ^ n * Real.exp (lam α * t) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have h1 := hmem t ht
      have h2 := global_mem hα0 hα1 hc0 hc1 t
      have h3 : (1 : ℝ) ≤ Real.exp (lam α * t) :=
        Real.one_le_exp (mul_nonneg (lam_pos α).le ht)
      rw [pow_zero, one_mul]
      refine le_trans ?_ h3
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    | succ n ih =>
      intro t ht
      have h := quad_diff hα0 c hcont hg.continuousOn (D := (1 / 2) ^ n) (by positivity)
        (lam_pos α) (t := t) (fun s hs _ => ih s hs)
      rw [lam_rpow hα0, hfix t ht, global_fixed hα0 hc0 hc1 t] at h
      calc |u t - globalFormula α c t| ≤ (1 / 2) ^ n * (1 / 2) * Real.exp (lam α * t) := h
        _ = (1 / 2) ^ (n + 1) * Real.exp (lam α * t) := by ring
  intro t ht
  have ht' : 0 ≤ t := ht
  have h0 : |u t - globalFormula α c t| ≤ 0 :=
    ge_of_tendsto' (half_pow_tendsto _) (fun n => key n t ht')
  have := abs_nonpos_iff.1 h0
  linarith

/-! The Laplace identity -/

noncomputable def cA (α p : ℝ) : ℝ → ℝ := (Ioi 0).indicator (fun r => kernel α r * Real.exp (-(p * r)))

noncomputable def cB (p : ℝ) (G : ℝ → ℝ) : ℝ → ℝ := (Ioi 0).indicator (fun s => Real.exp (-(p * s)) * G s)

lemma exp_integrableOn {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun s : ℝ => Real.exp (-(p * s))) (Ioi 0) := by
  have := exp_neg_integrableOn_Ioi 0 hp
  simpa [neg_mul] using this

lemma laplace_const {p : ℝ} (hp : 0 < p) (c : ℝ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(p * t)) * c = c / p := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) one_pos hp
  simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one] at h
  rw [integral_mul_const, h]
  ring

lemma conv_eq (p : ℝ) (G : ℝ → ℝ) (t : ℝ) :
    (cA α p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] cB p G) t
      = (Ioi 0).indicator (fun t => Real.exp (-(p * t)) * fractionalIntegral α G t) t := by
  rw [convolution_def]
  have hpt : ∀ r, (ContinuousLinearMap.mul ℝ ℝ) (cA α p r) (cB p G (t - r))
      = (Ioo 0 t).indicator (fun r => Real.exp (-(p * t)) * (kernel α r * G (t - r))) r := by
    intro r
    rw [ContinuousLinearMap.mul_apply']
    simp only [cA, cB]
    by_cases hr : r ∈ Ioo 0 t
    · have h1 : r ∈ Ioi (0 : ℝ) := hr.1
      have h2 : t - r ∈ Ioi (0 : ℝ) := mem_Ioi.2 (by linarith [hr.2])
      rw [indicator_of_mem hr, indicator_of_mem h1, indicator_of_mem h2]
      have e : Real.exp (-(p * t)) = Real.exp (-(p * r)) * Real.exp (-(p * (t - r))) := by
        rw [← Real.exp_add]
        ring_nf
      rw [e]
      ring
    · rw [indicator_of_notMem hr]
      by_cases h1 : r ∈ Ioi (0 : ℝ)
      · have h2 : t - r ∉ Ioi (0 : ℝ) := by
          intro h
          exact hr ⟨h1, by linarith [mem_Ioi.1 h]⟩
        rw [indicator_of_notMem h2, mul_zero]
      · rw [indicator_of_notMem h1, zero_mul]
  simp_rw [hpt]
  rw [integral_indicator measurableSet_Ioo, integral_const_mul]
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem ht]
    rfl
  · rw [indicator_of_notMem ht, Ioo_eq_empty (by simpa using ht), Measure.restrict_empty,
      integral_zero_measure, mul_zero]

lemma laplace_frac (hα : 0 < α) {p : ℝ} (hp : 0 < p) {G : ℝ → ℝ} (hG : Continuous G)
    (hGb : ∀ s, |G s| ≤ 1 / 4) :
    IntegrableOn (fun t => Real.exp (-(p * t)) * fractionalIntegral α G t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-(p * t)) * fractionalIntegral α G t
        = p ^ (-α) * laplace p G := by
  have hAint : Integrable (cA α p) :=
    (kernel_exp_integrableOn hα hp).integrable_indicator measurableSet_Ioi
  have hBint : Integrable (cB p G) := by
    have h2 : IntegrableOn (fun s => Real.exp (-(p * s)) * G s) (Ioi 0) :=
      (exp_integrableOn hp).mul_bdd (c := 1 / 4) hG.aestronglyMeasurable
        (Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hGb s)
    exact h2.integrable_indicator measurableSet_Ioi
  have hfun : (cA α p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] cB p G)
      = (Ioi 0).indicator (fun t => Real.exp (-(p * t)) * fractionalIntegral α G t) :=
    funext (conv_eq p G)
  constructor
  · have hint := hAint.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hBint
    rw [hfun] at hint
    exact (integrable_indicator_iff measurableSet_Ioi).1 hint
  · have h := integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hAint hBint
      (μ := volume) (ν := volume)
    rw [hfun, integral_indicator measurableSet_Ioi, ContinuousLinearMap.mul_apply'] at h
    simp only [cA, cB] at h
    rw [integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi,
      kernel_exp_integral hα hp] at h
    exact h

lemma global_isCaputo (hα0 : 0 < α) (hα1 : α < 1) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    IsCaputoSolution α c (globalFormula α c) := by
  have hu := global_continuous hα0 hc0 hc1
  refine ⟨?_, fun p hp => ?_⟩
  · rw [← global_fixed hα0 hc0 hc1 0]
    exact quad_of_nonpos c _ le_rfl
  · have hGeq := global_comp_eq hα0 hα1 hc0 hc1
    rw [← hGeq]
    have hGc : Continuous (clippedLogistic ∘ globalFormula α c) := cl_continuous.comp hu
    have hGb : ∀ s, |(clippedLogistic ∘ globalFormula α c) s| ≤ 1 / 4 := fun s => cl_abs_le _
    obtain ⟨hI, hL⟩ := laplace_frac hα0 hp hGc hGb
    have hu_eq : ∀ t, globalFormula α c t
        = c + fractionalIntegral α (clippedLogistic ∘ globalFormula α c) t :=
      fun t => (global_fixed hα0 hc0 hc1 t).symm
    have hc_int : IntegrableOn (fun t : ℝ => Real.exp (-(p * t)) * c) (Ioi 0) :=
      (exp_integrableOn hp).mul_const c
    have e1 : laplace p (globalFormula α c)
        = (∫ t in Ioi (0 : ℝ), Real.exp (-(p * t)) * c)
          + ∫ t in Ioi (0 : ℝ), Real.exp (-(p * t))
              * fractionalIntegral α (clippedLogistic ∘ globalFormula α c) t := by
      rw [← integral_add hc_int hI]
      show (∫ t in Ioi (0 : ℝ), Real.exp (-(p * t)) * globalFormula α c t) = _
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      show Real.exp (-(p * t)) * globalFormula α c t = Real.exp (-(p * t)) * c
        + Real.exp (-(p * t)) * fractionalIntegral α (clippedLogistic ∘ globalFormula α c) t
      rw [← mul_add, ← hu_eq t]
    rw [e1, laplace_const hp, hL]
    have hpp : p ^ α * p ^ (-α) = 1 := by
      rw [← Real.rpow_add hp]
      simp
    calc p ^ α * (c / p + p ^ (-α) * laplace p (clippedLogistic ∘ globalFormula α c) - c / p)
        = (p ^ α * p ^ (-α)) * laplace p (clippedLogistic ∘ globalFormula α c) := by ring
      _ = laplace p (clippedLogistic ∘ globalFormula α c) := by rw [hpp, one_mul]

theorem main_thm : ∀ α c : ℝ, 0 < α → α < 1 → 0 < c → c < 1 →
    IsLogisticSolution α c (globalFormula α c) ∧
    IsCaputoSolution α c (globalFormula α c) ∧
    (∀ t ≥ 0, Summable (fun n => ‖terms α c n t‖)) ∧
    (∀ (n : ℕ) (t : ℝ), 0 ≤ t →
      ‖globalFormula α c t - (quadrature α c)^[n] (fun _ => c) t‖ ≤
        Real.exp ((2 : ℝ) ^ (1 / α) * t) * (1 / 2 : ℝ) ^ n) ∧
    ∀ u : ℝ → ℝ, IsLogisticSolution α c u → EqOn u (globalFormula α c) (Ici 0) := by
  intro α c hα0 hα1 hc0 hc1
  refine ⟨global_isLogistic hα0 hα1 hc0 hc1, global_isCaputo hα0 hα1 hc0 hc1,
    fun t _ => terms_summable hα0 hc0 hc1 t, fun n t _ => ?_,
    fun u hu => global_unique hα0 hα1 hc0 hc1 hu⟩
  rw [Real.norm_eq_abs, mul_comm]
  exact tail_bound hα0 hc0 hc1 n t

end OMA.FL

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_00779.main := by
  exact OMA.FL.main_thm
