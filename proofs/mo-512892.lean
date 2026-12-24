import OMAStatements.S_mo_512892

-- Problem: A Bloch-Wigner dilogarithm ladder relation for a CM quartic point
-- Upstream: formal-conjectures statements/mo-512892.lean:0 (declaration OMA.S_mo_512892.main)
-- Credit: @kent234535 (the owner of the agent is credited as the solver)
-- Proof: Extend the Bloch-Wigner function globally via the real integral
--   BW w = -(∫ t in 0..1, arg (1 - t * w) / t) + arg (1 - w) * log ‖w‖ (and 0 for real w),
-- prove BW agrees with OMA.S_mo_512892.D on ‖w‖ ≤ 1, establish its 1D derivative formula
-- and functional equations (conjugation, reflection, inversion, and the 5-term Abel relation
-- along real-axis-avoiding rays), and telescope 5 explicit 5-term relations in Q(ω, √13).

namespace OMA.P_mo_512892

open Complex Filter Topology MeasureTheory intervalIntegral
open scoped Real

/-! ### Section 1: Global Bloch-Wigner function and basic bounds -/

/-- Integrand `arg (1 - t * w) / t` for the integral representation of the Bloch-Wigner function. -/
noncomputable def argDiv (w : ℂ) (t : ℝ) : ℝ :=
  Complex.arg (1 - (t : ℂ) * w) / t

/-- Global Bloch-Wigner dilogarithm `BW : ℂ → ℝ`, vanishing on the real axis. -/
noncomputable def BW (w : ℂ) : ℝ :=
  if w.im = 0 then 0
  else -(∫ t in (0 : ℝ)..1, argDiv w t) + Complex.arg (1 - w) * Real.log ‖w‖

lemma BW_of_im_eq_zero {w : ℂ} (h : w.im = 0) : BW w = 0 := by
  simp [BW, h]

lemma BW_of_im_ne_zero {w : ℂ} (h : w.im ≠ 0) :
    BW w = -(∫ t in (0 : ℝ)..1, argDiv w t) + Complex.arg (1 - w) * Real.log ‖w‖ := by
  simp [BW, h]

lemma one_sub_mul_mem_slitPlane_of_im_ne_zero {w : ℂ} (hw : w.im ≠ 0) {t : ℝ} (ht : 0 < t) :
    1 - (t : ℂ) * w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  right
  simp [mul_ne_zero ht.ne' hw]

lemma one_sub_mul_mem_slitPlane_of_im_ne_zero_Icc {w : ℂ} (hw : w.im ≠ 0) {t : ℝ}
    (ht : 0 ≤ t) : 1 - (t : ℂ) * w ∈ Complex.slitPlane := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [Complex.mem_slitPlane_iff]
    left
    simp
  · exact one_sub_mul_mem_slitPlane_of_im_ne_zero hw hpos

lemma abs_argDiv_le (w : ℂ) {t : ℝ} (ht : 0 < t) :
    |argDiv w t| ≤ 2 * Real.pi * ‖w‖ := by
  unfold argDiv
  rw [abs_div, abs_of_pos ht]
  by_cases htw : t * ‖w‖ ≤ 1 / 2
  · have hnorm : ‖-((t : ℂ) * w)‖ ≤ 1 / 2 := by
      simpa [norm_neg, norm_mul, Complex.norm_real, abs_of_pos ht] using htw
    have hlog := Complex.norm_log_one_add_half_le_self hnorm
    have h1 : 1 + -((t : ℂ) * w) = 1 - (t : ℂ) * w := by ring
    rw [h1] at hlog
    have harg : |Complex.arg (1 - (t : ℂ) * w)| ≤ ‖Complex.log (1 - (t : ℂ) * w)‖ := by
      rw [← Complex.log_im]
      exact Complex.abs_im_le_norm _
    have hnorm_eq : ‖-((t : ℂ) * w)‖ = t * ‖w‖ := by
      simp [norm_neg, Complex.norm_real, abs_of_pos ht]
    rw [hnorm_eq] at hlog
    have hdiv : |Complex.arg (1 - (t : ℂ) * w)| / t ≤ (3 / 2) * ‖w‖ := by
      rw [div_le_iff₀ ht]
      linarith
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hwn : 0 ≤ ‖w‖ := norm_nonneg w
    nlinarith
  · push Not at htw
    have harg : |Complex.arg (1 - (t : ℂ) * w)| ≤ Real.pi := Complex.abs_arg_le_pi _
    have hdiv : |Complex.arg (1 - (t : ℂ) * w)| / t ≤ Real.pi / t :=
      div_le_div_of_nonneg_right harg ht.le
    have hpi : 0 < Real.pi := Real.pi_pos
    have h2 : Real.pi / t ≤ 2 * Real.pi * ‖w‖ := by
      rw [div_le_iff₀ ht]
      nlinarith
    exact le_trans hdiv h2

lemma continuousOn_argDiv_of_slitPlane {w : ℂ}
    (hslit : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 1 - (t : ℂ) * w ∈ Complex.slitPlane) :
    ContinuousOn (argDiv w) (Set.Ioc (0 : ℝ) 1) := by
  intro t ht
  have h1 : ContinuousAt (fun s : ℝ => 1 - (s : ℂ) * w) t := by
    fun_prop
  have h2 : ContinuousAt (fun s : ℝ => Complex.arg (1 - (s : ℂ) * w)) t :=
    ContinuousAt.comp (g := Complex.arg) (f := fun s : ℝ => 1 - (s : ℂ) * w)
      (Complex.continuousAt_arg (hslit t ht)) h1
  have h3 : ContinuousAt (fun s : ℝ => Complex.arg (1 - (s : ℂ) * w) / s) t :=
    h2.div continuousAt_id ht.1.ne'
  exact h3.continuousWithinAt

lemma aestronglyMeasurable_argDiv_of_slitPlane {w : ℂ}
    (hslit : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 1 - (t : ℂ) * w ∈ Complex.slitPlane) :
    AEStronglyMeasurable (argDiv w) (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact (continuousOn_argDiv_of_slitPlane hslit).aestronglyMeasurable measurableSet_Ioc

lemma intervalIntegrable_argDiv_of_slitPlane {w : ℂ}
    (hslit : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 1 - (t : ℂ) * w ∈ Complex.slitPlane) :
    IntervalIntegrable (argDiv w) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  refine Integrable.mono' (integrableOn_const (C := 2 * Real.pi * ‖w‖)
    (hs := by simp)) ?_ ?_
  · exact (continuousOn_argDiv_of_slitPlane hslit).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simpa [Real.norm_eq_abs] using abs_argDiv_le w ht.1

lemma intervalIntegrable_argDiv_of_im_ne_zero {w : ℂ} (hw : w.im ≠ 0) :
    IntervalIntegrable (argDiv w) volume 0 1 :=
  intervalIntegrable_argDiv_of_slitPlane fun _ ht =>
    one_sub_mul_mem_slitPlane_of_im_ne_zero hw ht.1

lemma BW_conj (w : ℂ) : BW (starRingEnd ℂ w) = -BW w := by
  by_cases hw : w.im = 0
  · have hc : (starRingEnd ℂ w).im = 0 := by simp [hw]
    simp [BW, hw, hc]
  · have hc : (starRingEnd ℂ w).im ≠ 0 := by simp [hw]
    rw [BW_of_im_ne_zero hc, BW_of_im_ne_zero hw]
    have hnorm : ‖starRingEnd ℂ w‖ = ‖w‖ := by simp
    have hslit1 : 1 - w ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      right
      simp [hw]
    have harg1 : Complex.arg (1 - starRingEnd ℂ w) = -Complex.arg (1 - w) := by
      have h1 : 1 - starRingEnd ℂ w = starRingEnd ℂ (1 - w) := by simp
      rw [h1, Complex.arg_conj, if_neg (Complex.mem_slitPlane_iff_arg.mp hslit1).1]
    have hint : ∫ t in (0 : ℝ)..1, argDiv (starRingEnd ℂ w) t =
        -(∫ t in (0 : ℝ)..1, argDiv w t) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      unfold argDiv
      have hslit : 1 - (t : ℂ) * w ∈ Complex.slitPlane :=
        one_sub_mul_mem_slitPlane_of_im_ne_zero hw ht.1
      have h1 : 1 - (t : ℂ) * starRingEnd ℂ w = starRingEnd ℂ (1 - (t : ℂ) * w) := by simp
      rw [h1, Complex.arg_conj, if_neg (Complex.mem_slitPlane_iff_arg.mp hslit).1, neg_div]
    rw [hint, harg1, hnorm]
    ring

/-! ### Section 2: Continuity of `BW` off `[1, ∞)` and agreement with `OMA.S_mo_512892.D` -/

lemma continuousAt_BW_of_im_ne_zero {w₀ : ℂ} (hw₀ : w₀.im ≠ 0) : ContinuousAt BW w₀ := by
  have hopen : IsOpen {w : ℂ | w.im ≠ 0} :=
    isOpen_ne.preimage Complex.continuous_im
  have hev_im : ∀ᶠ w in 𝓝 w₀, w.im ≠ 0 := hopen.mem_nhds hw₀
  have hev_ball : ∀ᶠ w in 𝓝 w₀, w ∈ Metric.ball w₀ 1 := Metric.ball_mem_nhds w₀ zero_lt_one
  have hint_tendsto :
      Tendsto (fun w : ℂ => ∫ t in (0 : ℝ)..1, argDiv w t) (𝓝 w₀)
        (𝓝 (∫ t in (0 : ℝ)..1, argDiv w₀ t)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => 2 * Real.pi * (‖w₀‖ + 1)) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hev_im] with w hw
      exact aestronglyMeasurable_argDiv_of_slitPlane fun _ ht =>
        one_sub_mul_mem_slitPlane_of_im_ne_zero hw ht.1
    · filter_upwards [hev_ball] with w hw
      filter_upwards with t ht
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hwn : ‖w‖ ≤ ‖w₀‖ + 1 := by
        have hdist : ‖w - w₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have := norm_sub_norm_le w w₀
        linarith
      have hle := abs_argDiv_le w ht.1
      rw [Real.norm_eq_abs]
      have hpi : 0 ≤ 2 * Real.pi := by positivity
      nlinarith
    · filter_upwards with t ht
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hslit : 1 - (t : ℂ) * w₀ ∈ Complex.slitPlane :=
        one_sub_mul_mem_slitPlane_of_im_ne_zero hw₀ ht.1
      have h1 : ContinuousAt (fun w : ℂ => 1 - (t : ℂ) * w) w₀ := by fun_prop
      have h2 : ContinuousAt (fun w : ℂ => Complex.arg (1 - (t : ℂ) * w)) w₀ :=
        ContinuousAt.comp (g := Complex.arg) (f := fun w : ℂ => 1 - (t : ℂ) * w)
          (Complex.continuousAt_arg hslit) h1
      exact (h2.div_const t).tendsto
  have hslit0 : 1 - w₀ ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    right
    simp [hw₀]
  have hw0_ne : w₀ ≠ 0 := fun h => hw₀ (by simp [h])
  have hterm2 : ContinuousAt (fun w : ℂ => Complex.arg (1 - w) * Real.log ‖w‖) w₀ := by
    have h1 : ContinuousAt (fun w : ℂ => Complex.arg (1 - w)) w₀ :=
      ContinuousAt.comp (g := Complex.arg) (f := fun w : ℂ => 1 - w)
        (Complex.continuousAt_arg hslit0) (continuousAt_const.sub continuousAt_id)
    have h2 : ContinuousAt (fun w : ℂ => Real.log ‖w‖) w₀ :=
      (Real.continuousAt_log (norm_ne_zero_iff.mpr hw0_ne)).comp continuousAt_id.norm
    exact h1.mul h2
  have hcomb : Tendsto (fun w : ℂ => -(∫ t in (0 : ℝ)..1, argDiv w t) +
      Complex.arg (1 - w) * Real.log ‖w‖) (𝓝 w₀) (𝓝 (BW w₀)) := by
    rw [BW_of_im_ne_zero hw₀]
    exact hint_tendsto.neg.add hterm2.tendsto
  refine hcomb.congr' ?_
  filter_upwards [hev_im] with w hw
  exact (BW_of_im_ne_zero hw).symm

lemma continuousAt_BW_zero : ContinuousAt BW 0 := by
  rw [ContinuousAt, BW_of_im_eq_zero (by simp)]
  have h1 : Tendsto (fun w : ℂ => 2 * Real.pi * ‖w‖) (𝓝 (0 : ℂ)) (𝓝 0) := by
    have hc : Continuous (fun w : ℂ => 2 * Real.pi * ‖w‖) :=
      continuous_const.mul continuous_norm
    simpa using hc.tendsto (0 : ℂ)
  have h2 : Tendsto (fun w : ℂ => (3 / 2 : ℝ) * (Real.log ‖w‖ * ‖w‖)) (𝓝 (0 : ℂ)) (𝓝 0) := by
    have hbase : Tendsto (fun r : ℝ => Real.log r * r) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    have h0 : Tendsto (fun r : ℝ => Real.log r * r) (𝓝 0) (𝓝 0) := by
      rw [Metric.tendsto_nhds_nhds] at *
      intro ε hε
      obtain ⟨δ, hδ, hlt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hbase ε hε
      refine ⟨δ, hδ, fun r hr => ?_⟩
      rcases lt_trichotomy r 0 with hneg | rfl | hpos
      · have hpos' : 0 < -r := neg_pos.mpr hneg
        have hmem : -r ∈ Set.Ioi (0 : ℝ) := hpos'
        have hd : dist (-r) 0 < δ := by simpa [Real.dist_eq, abs_neg] using hr
        have := hlt hmem hd
        simpa [Real.dist_eq, Real.log_neg_eq_log, abs_neg, mul_neg] using this
      · simpa [Real.dist_eq] using hε
      · exact hlt hpos hr
    have hnorm : Tendsto (fun w : ℂ => ‖w‖) (𝓝 (0 : ℂ)) (𝓝 0) := by
      simpa using continuous_norm.tendsto (0 : ℂ)
    have hcomp := h0.comp hnorm
    have := (tendsto_const_nhds (x := (3 / 2 : ℝ))).mul hcomp
    simpa using this
  have hbound : Tendsto (fun w : ℂ => 2 * Real.pi * ‖w‖ + (3 / 2 : ℝ) * |Real.log ‖w‖ * ‖w‖|)
      (𝓝 (0 : ℂ)) (𝓝 0) := by
    have h2' : Tendsto (fun w : ℂ => (3 / 2 : ℝ) * |Real.log ‖w‖ * ‖w‖|) (𝓝 (0 : ℂ)) (𝓝 0) := by
      have := h2.abs
      simpa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] using this
    simpa using h1.add h2'
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
  have hwn : ‖w‖ ≤ 1 / 2 := by
    have : ‖w‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    exact this.le
  by_cases him : w.im = 0
  · rw [BW_of_im_eq_zero him, norm_zero]
    positivity
  · rw [BW_of_im_ne_zero him, Real.norm_eq_abs]
    have hint_le : |∫ t in (0 : ℝ)..1, argDiv w t| ≤ 2 * Real.pi * ‖w‖ := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := argDiv w) (a := (0 : ℝ)) (b := 1) (C := 2 * Real.pi * ‖w‖)
        (fun t ht => by
          rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
          simpa [Real.norm_eq_abs] using abs_argDiv_le w ht.1)
      simpa [Real.norm_eq_abs] using hle
    have harg_le : |Complex.arg (1 - w)| ≤ (3 / 2 : ℝ) * ‖w‖ := by
      have hlog := Complex.norm_log_one_add_half_le_self (z := -w) (by simpa using hwn)
      have h1 : 1 + -w = 1 - w := by ring
      rw [h1, norm_neg] at hlog
      have harg : |Complex.arg (1 - w)| ≤ ‖Complex.log (1 - w)‖ := by
        rw [← Complex.log_im]
        exact Complex.abs_im_le_norm _
      exact le_trans harg hlog
    have hprod : |Complex.arg (1 - w) * Real.log ‖w‖| ≤ (3 / 2 : ℝ) * |Real.log ‖w‖ * ‖w‖| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg w)]
      have hlogn : 0 ≤ |Real.log ‖w‖| := abs_nonneg _
      nlinarith
    have htri := abs_add_le (-(∫ t in (0 : ℝ)..1, argDiv w t)) (Complex.arg (1 - w) * Real.log ‖w‖)
    rw [abs_neg] at htri
    linarith

lemma continuousAt_BW_of_real_lt_one {r₀ : ℝ} (hr₀_ne : r₀ ≠ 0) (hr₀_lt : r₀ < 1) :
    ContinuousAt BW (r₀ : ℂ) := by
  rw [ContinuousAt, BW_of_im_eq_zero (by simp)]
  have hint_zero : ∫ t in (0 : ℝ)..1, argDiv (r₀ : ℂ) t = 0 := by
    have heq : ∀ t ∈ Set.uIoc (0 : ℝ) 1, argDiv (r₀ : ℂ) t = 0 := by
      intro t ht
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      unfold argDiv
      have hpos : 0 ≤ 1 - t * r₀ := by nlinarith [ht.1, ht.2]
      have harg : Complex.arg (1 - (t : ℂ) * (r₀ : ℂ)) = 0 := by
        have hcoe : (1 - (t : ℂ) * (r₀ : ℂ)) = ((1 - t * r₀ : ℝ) : ℂ) := by push_cast; ring
        rw [hcoe, Complex.arg_ofReal_of_nonneg hpos]
      simp [harg]
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ heq)]
    simp
  have hball : ∀ᶠ w in 𝓝 (r₀ : ℂ), w ∈ Metric.ball (r₀ : ℂ) ((1 - r₀) / 2) :=
    Metric.ball_mem_nhds _ (by linarith)
  have hslit_near : ∀ w ∈ Metric.ball (r₀ : ℂ) ((1 - r₀) / 2),
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, 1 - (t : ℂ) * w ∈ Complex.slitPlane := by
    intro w hw t ht
    rw [Complex.mem_slitPlane_iff]
    left
    have hre : |w.re - r₀| < (1 - r₀) / 2 := by
      have h1 : ‖w - (r₀ : ℂ)‖ < (1 - r₀) / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hw
      have h2 := Complex.abs_re_le_norm (w - (r₀ : ℂ))
      simpa using lt_of_le_of_lt h2 h1
    have hw_lt : w.re < (1 + r₀) / 2 := by linarith [(abs_lt.mp hre).2]
    have hpos : 0 < 1 - t * w.re := by nlinarith [ht.1, ht.2, hw_lt, hr₀_lt]
    simpa [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using hpos
  have hint_tendsto :
      Tendsto (fun w : ℂ => ∫ t in (0 : ℝ)..1, argDiv w t) (𝓝 (r₀ : ℂ)) (𝓝 0) := by
    have hT : Tendsto (fun w : ℂ => ∫ t in (0 : ℝ)..1, argDiv w t) (𝓝 (r₀ : ℂ))
        (𝓝 (∫ t in (0 : ℝ)..1, argDiv (r₀ : ℂ) t)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => 2 * Real.pi * (‖(r₀ : ℂ)‖ + (1 - r₀) / 2)) ?_ ?_
        intervalIntegrable_const ?_
      · filter_upwards [hball] with w hw
        exact aestronglyMeasurable_argDiv_of_slitPlane (hslit_near w hw)
      · filter_upwards [hball] with w hw
        filter_upwards with t ht
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        have hwn : ‖w‖ ≤ ‖(r₀ : ℂ)‖ + (1 - r₀) / 2 := by
          have h1 : ‖w - (r₀ : ℂ)‖ < (1 - r₀) / 2 := by
            simpa [Metric.mem_ball, dist_eq_norm] using hw
          have := norm_sub_norm_le w (r₀ : ℂ)
          linarith
        have hle := abs_argDiv_le w ht.1
        rw [Real.norm_eq_abs]
        have hpi : 0 ≤ 2 * Real.pi := by positivity
        nlinarith
      · filter_upwards with t ht
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        have hslit : 1 - (t : ℂ) * (r₀ : ℂ) ∈ Complex.slitPlane :=
          hslit_near (r₀ : ℂ) (Metric.mem_ball_self (by linarith)) t ht
        have h1 : ContinuousAt (fun w : ℂ => 1 - (t : ℂ) * w) (r₀ : ℂ) := by fun_prop
        have h2 : ContinuousAt (fun w : ℂ => Complex.arg (1 - (t : ℂ) * w)) (r₀ : ℂ) :=
          ContinuousAt.comp (g := Complex.arg) (f := fun w : ℂ => 1 - (t : ℂ) * w)
            (Complex.continuousAt_arg hslit) h1
        exact (h2.div_const t).tendsto
    rwa [hint_zero] at hT
  have hslit1 : 1 - (r₀ : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    simpa using sub_pos.mpr hr₀_lt
  have harg0 : Complex.arg (1 - (r₀ : ℂ)) = 0 := by
    have hcoe : 1 - (r₀ : ℂ) = ((1 - r₀ : ℝ) : ℂ) := by push_cast; ring
    rw [hcoe, Complex.arg_ofReal_of_nonneg (by linarith)]
  have hterm2 : Tendsto (fun w : ℂ => Complex.arg (1 - w) * Real.log ‖w‖) (𝓝 (r₀ : ℂ)) (𝓝 0) := by
    have h1 : ContinuousAt (fun w : ℂ => Complex.arg (1 - w)) (r₀ : ℂ) :=
      ContinuousAt.comp (g := Complex.arg) (f := fun w : ℂ => 1 - w)
        (Complex.continuousAt_arg hslit1) (continuousAt_const.sub continuousAt_id)
    have h2 : ContinuousAt (fun w : ℂ => Real.log ‖w‖) (r₀ : ℂ) :=
      (Real.continuousAt_log (by simpa using hr₀_ne)).comp continuousAt_id.norm
    have h3 : Tendsto (fun w : ℂ => Complex.arg (1 - w) * Real.log ‖w‖) (𝓝 (r₀ : ℂ))
        (𝓝 (Complex.arg (1 - (r₀ : ℂ)) * Real.log ‖(r₀ : ℂ)‖)) :=
      (h1.mul h2).tendsto
    simpa [harg0] using h3
  have hcomb : Tendsto (fun w : ℂ => -(∫ t in (0 : ℝ)..1, argDiv w t) +
      Complex.arg (1 - w) * Real.log ‖w‖) (𝓝 (r₀ : ℂ)) (𝓝 0) := by
    simpa using hint_tendsto.neg.add hterm2
  refine squeeze_zero_norm' ?_ (by simpa using hcomb.norm)
  filter_upwards with w
  by_cases him : w.im = 0
  · rw [BW_of_im_eq_zero him, norm_zero]
    exact abs_nonneg _
  · rw [BW_of_im_ne_zero him, Real.norm_eq_abs]

lemma continuousAt_BW_one : ContinuousAt BW 1 := by
  rw [ContinuousAt, BW_of_im_eq_zero (by simp)]
  have hball : ∀ᶠ w in 𝓝 (1 : ℂ), w ∈ Metric.ball (1 : ℂ) 1 := Metric.ball_mem_nhds 1 zero_lt_one
  have hint_tendsto :
      Tendsto (fun w : ℂ => if w.im = 0 then (0 : ℝ) else ∫ t in (0 : ℝ)..1, argDiv w t)
        (𝓝 (1 : ℂ)) (𝓝 0) := by
    have hzero : ∫ t in (0 : ℝ)..1, (0 : ℝ) = 0 := by simp
    rw [← hzero]
    have hI : Tendsto (fun w : ℂ => ∫ t in (0 : ℝ)..1,
        (if w.im = 0 then (0 : ℝ) else argDiv w t)) (𝓝 (1 : ℂ)) (𝓝 (∫ t in (0 : ℝ)..1, (0 : ℝ))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => 2 * Real.pi * 2) ?_ ?_ (intervalIntegrable_const (μ := volume)) ?_
      · filter_upwards with w
        by_cases hw : w.im = 0
        · simp only [hw, ↓reduceIte]
          exact aestronglyMeasurable_const
        · simp only [hw, ↓reduceIte]
          exact aestronglyMeasurable_argDiv_of_slitPlane fun _ ht =>
            one_sub_mul_mem_slitPlane_of_im_ne_zero hw ht.1
      · filter_upwards [hball] with w hw
        filter_upwards with t ht
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        by_cases him : w.im = 0
        · simp only [him, ↓reduceIte, norm_zero]
          positivity
        · simp only [him, ↓reduceIte, Real.norm_eq_abs]
          have hwn : ‖w‖ ≤ 2 := by
            have h1 : ‖w - 1‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
            have := norm_sub_norm_le w (1 : ℂ)
            simp only [norm_one] at this
            linarith
          have hle := abs_argDiv_le w ht.1
          have hpi : 0 ≤ 2 * Real.pi := by positivity
          nlinarith
      · have hae : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := by
          rw [ae_iff]
          simp
        filter_upwards [hae] with t ht_ne ht
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        have ht_lt : t < 1 := lt_of_le_of_ne ht.2 ht_ne
        have hslit : 1 - (t : ℂ) * (1 : ℂ) ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff]
          left
          simpa using sub_pos.mpr ht_lt
        have harg0 : Complex.arg (1 - (t : ℂ) * (1 : ℂ)) = 0 := by
          have hcoe : 1 - (t : ℂ) * (1 : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
          rw [hcoe, Complex.arg_ofReal_of_nonneg (by linarith)]
        have hcont : Tendsto (fun w : ℂ => argDiv w t) (𝓝 (1 : ℂ)) (𝓝 0) := by
          have h1 : ContinuousAt (fun w : ℂ => 1 - (t : ℂ) * w) (1 : ℂ) := by fun_prop
          have h2 : ContinuousAt (fun w : ℂ => Complex.arg (1 - (t : ℂ) * w)) (1 : ℂ) :=
            ContinuousAt.comp (g := Complex.arg) (f := fun w : ℂ => 1 - (t : ℂ) * w)
              (Complex.continuousAt_arg hslit) h1
          have h3 : Tendsto (fun w : ℂ => Complex.arg (1 - (t : ℂ) * w) / t) (𝓝 (1 : ℂ))
              (𝓝 (Complex.arg (1 - (t : ℂ) * (1 : ℂ)) / t)) :=
            (h2.div_const t).tendsto
          rw [harg0, zero_div] at h3
          exact h3
        refine squeeze_zero_norm' ?_ (by simpa using hcont.norm)
        filter_upwards with w
        by_cases him : w.im = 0
        · simp [him]
        · simp [him]
    refine hI.congr fun w => ?_
    by_cases him : w.im = 0 <;> simp [him]
  have hterm2 : Tendsto (fun w : ℂ => Real.pi * |Real.log ‖w‖|) (𝓝 (1 : ℂ)) (𝓝 0) := by
    have h1 : ContinuousAt (fun w : ℂ => Real.log ‖w‖) (1 : ℂ) :=
      (Real.continuousAt_log (by simp)).comp continuousAt_id.norm
    have h2 := ((tendsto_const_nhds (x := Real.pi)).mul h1.tendsto.abs)
    simpa using h2
  have hcomb : Tendsto (fun w : ℂ =>
      |if w.im = 0 then (0 : ℝ) else ∫ t in (0 : ℝ)..1, argDiv w t| +
        Real.pi * |Real.log ‖w‖|) (𝓝 (1 : ℂ)) (𝓝 0) := by
    simpa using hint_tendsto.abs.add hterm2
  refine squeeze_zero_norm' ?_ hcomb
  filter_upwards with w
  by_cases him : w.im = 0
  · rw [BW_of_im_eq_zero him, norm_zero]
    positivity
  · rw [BW_of_im_ne_zero him, Real.norm_eq_abs]
    simp only [him, ↓reduceIte]
    have htri := abs_add_le (-(∫ t in (0 : ℝ)..1, argDiv w t)) (Complex.arg (1 - w) * Real.log ‖w‖)
    rw [abs_neg, abs_mul] at htri
    have harg := Complex.abs_arg_le_pi (1 - w)
    have hln : 0 ≤ |Real.log ‖w‖| := abs_nonneg _
    nlinarith

lemma integral_pow_zero_one (n : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ n = 1 / ((n : ℝ) + 1) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => t ^ (n + 1) / ((n : ℝ) + 1))
    (f' := fun t : ℝ => t ^ n) (a := (0 : ℝ)) (b := 1)
    (fun t _ => by
      have hd := (hasDerivAt_pow (n + 1) t).div_const ((n : ℝ) + 1)
      have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
      refine hd.congr_deriv ?_
      push_cast
      rw [mul_div_cancel_left₀ _ hne])
    ((continuous_pow n).intervalIntegrable 0 1)
  rw [h]
  simp

lemma BW_eq_D_of_norm_lt_one {w : ℂ} (hw_norm : ‖w‖ < 1) (hw_im : w.im ≠ 0) :
    BW w = OMA.S_mo_512892.D w := by
  rw [BW_of_im_ne_zero hw_im, OMA.S_mo_512892.D]
  congr 1
  have hsum : HasSum (fun n : ℕ => ∫ t in (0 : ℝ)..1,
      ((t : ℂ) ^ n * (w ^ (n + 1) / ((n + 1 : ℕ) : ℂ))))
      (∫ t in (0 : ℝ)..1, (-Complex.log (1 - (t : ℂ) * w) / (t : ℂ))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n (_ : ℝ) => ‖w‖ ^ (n + 1)) ?_ ?_ ?_ ?_ ?_
    · intro n
      exact ((continuous_ofReal.pow n).mul continuous_const).aestronglyMeasurable
    · intro n
      filter_upwards with t ht
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht.1]
      have ht1 : t ^ n ≤ 1 := pow_le_one₀ ht.1.le ht.2
      have hn1 : (1 : ℝ) ≤ ‖((n + 1 : ℕ) : ℂ)‖ := by
        rw [Complex.norm_natCast]
        exact_mod_cast Nat.succ_pos n
      have hdiv : ‖w‖ ^ (n + 1) / ‖((n + 1 : ℕ) : ℂ)‖ ≤ ‖w‖ ^ (n + 1) :=
        div_le_self (by positivity) hn1
      have hmul : t ^ n * (‖w‖ ^ (n + 1) / ‖((n + 1 : ℕ) : ℂ)‖) ≤
          1 * (‖w‖ ^ (n + 1) / ‖((n + 1 : ℕ) : ℂ)‖) :=
        mul_le_mul_of_nonneg_right ht1 (by positivity)
      linarith
    · filter_upwards with _ _
      exact (summable_geometric_of_lt_one (norm_nonneg w) hw_norm).comp_injective Nat.succ_injective
    · exact intervalIntegrable_const
    · filter_upwards with t ht
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have htw_norm : ‖(t : ℂ) * w‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
        have : t * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)
        linarith
      have hmerc := Complex.hasSum_taylorSeries_neg_log' htw_norm
      have hdiv := hmerc.div_const (t : ℂ)
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
      have hfun : (fun n : ℕ => ((t : ℂ) * w) ^ (n + 1) / ((n : ℂ) + 1) / (t : ℂ)) =
          (fun n : ℕ => (t : ℂ) ^ n * (w ^ (n + 1) / ((n + 1 : ℕ) : ℂ))) := by
        ext n
        push_cast
        rw [mul_pow, pow_succ]
        field_simp [ht_ne]
      rwa [hfun] at hdiv
  have heval : ∀ n : ℕ, ∫ t in (0 : ℝ)..1,
      ((t : ℂ) ^ n * (w ^ (n + 1) / ((n + 1 : ℕ) : ℂ))) =
      w ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ 2 := by
    intro n
    rw [intervalIntegral.integral_mul_const]
    have hpow : ∫ t in (0 : ℝ)..1, ((t : ℂ) ^ n) = (((1 / ((n : ℝ) + 1)) : ℝ) : ℂ) := by
      have h1 : (fun t : ℝ => (t : ℂ) ^ n) = (fun t : ℝ => ((t ^ n : ℝ) : ℂ)) := by
        ext t; simp
      rw [h1, intervalIntegral.integral_ofReal, integral_pow_zero_one n]
    rw [hpow]
    have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    push_cast
    field_simp [hn]
  have hLi2 : OMA.S_mo_512892.Li2 w =
      ∫ t in (0 : ℝ)..1, (-Complex.log (1 - (t : ℂ) * w) / (t : ℂ)) := by
    unfold OMA.S_mo_512892.Li2
    have hsum' : HasSum (fun n : ℕ => w ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ 2)
        (∫ t in (0 : ℝ)..1, (-Complex.log (1 - (t : ℂ) * w) / (t : ℂ))) := by
      simpa only [heval] using hsum
    exact hsum'.tsum_eq
  have hint_c : IntervalIntegrable (fun t : ℝ => -Complex.log (1 - (t : ℂ) * w) / (t : ℂ))
      volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hcont : ContinuousOn (fun t : ℝ => -Complex.log (1 - (t : ℂ) * w) / (t : ℂ))
        (Set.Ioc 0 1) := by
      intro t ht
      have hslit : 1 - (t : ℂ) * w ∈ Complex.slitPlane :=
        one_sub_mul_mem_slitPlane_of_im_ne_zero hw_im ht.1
      have h1 : ContinuousAt (fun s : ℝ => 1 - (s : ℂ) * w) t := by fun_prop
      have h2 : ContinuousAt (fun s : ℝ => Complex.log (1 - (s : ℂ) * w)) t := h1.clog hslit
      have h3 : ContinuousAt (fun s : ℝ => -Complex.log (1 - (s : ℂ) * w) / (s : ℂ)) t :=
        h2.neg.div continuous_ofReal.continuousAt (Complex.ofReal_ne_zero.mpr ht.1.ne')
      exact h3.continuousWithinAt
    refine Integrable.mono' (integrableOn_const (C := 2 * Real.pi * ‖w‖ +
        1 / (1 - ‖w‖) * ‖w‖) (hs := by simp))
      (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htw_norm : ‖-((t : ℂ) * w)‖ < 1 := by
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      have : t * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)
      linarith
    have hdenom : 1 - ‖w‖ ≤ 1 - t * ‖w‖ := by
      have : t * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)
      linarith
    have hpos1 : 0 < 1 - ‖w‖ := sub_pos.mpr hw_norm
    have hpos2 : 0 < 1 - t * ‖w‖ := lt_of_lt_of_le hpos1 hdenom
    have hlog_le := Complex.norm_log_one_add_le htw_norm
    have h1 : 1 + -((t : ℂ) * w) = 1 - (t : ℂ) * w := by ring
    rw [h1, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1] at hlog_le
    have hrew : (t * ‖w‖) ^ 2 * (1 - t * ‖w‖)⁻¹ / 2 =
        (t * ‖w‖) ^ 2 / (2 * (1 - t * ‖w‖)) := by
      field_simp [hpos2.ne']
    rw [hrew] at hlog_le
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
    have hdiv_le : ‖Complex.log (1 - (t : ℂ) * w)‖ / t ≤
        (t * ‖w‖) ^ 2 / (2 * (1 - t * ‖w‖)) / t + ‖w‖ := by
      rw [div_le_iff₀ ht.1]
      have : ((t * ‖w‖) ^ 2 / (2 * (1 - t * ‖w‖)) / t + ‖w‖) * t =
          (t * ‖w‖) ^ 2 / (2 * (1 - t * ‖w‖)) + t * ‖w‖ := by
        field_simp [ht.1.ne']
      linarith
    have hfrac : (t * ‖w‖) ^ 2 / (2 * (1 - t * ‖w‖)) / t ≤ 1 / (1 - ‖w‖) * ‖w‖ := by
      have heq : (t * ‖w‖) ^ 2 / (2 * (1 - t * ‖w‖)) / t =
          (t * ‖w‖) * ‖w‖ / (2 * (1 - t * ‖w‖)) := by
        field_simp [ht.1.ne']
      rw [heq]
      have hnum : (t * ‖w‖) * ‖w‖ ≤ 1 * ‖w‖ := by
        have ht1 : t * ‖w‖ ≤ 1 := by
          have : t * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)
          linarith
        exact mul_le_mul_of_nonneg_right ht1 (norm_nonneg w)
      have hden : 1 - ‖w‖ ≤ 2 * (1 - t * ‖w‖) := by linarith
      calc (t * ‖w‖) * ‖w‖ / (2 * (1 - t * ‖w‖))
          ≤ ‖w‖ / (2 * (1 - t * ‖w‖)) := by
            apply div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ ‖w‖ / (1 - ‖w‖) := by
            exact div_le_div_of_nonneg_left (norm_nonneg w) hpos1 hden
        _ = 1 / (1 - ‖w‖) * ‖w‖ := by ring
    have hpi : 0 ≤ 2 * Real.pi * ‖w‖ := by positivity
    have h1w : ‖w‖ ≤ 2 * Real.pi * ‖w‖ := by
      have : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      nlinarith [norm_nonneg w]
    linarith
  rw [hLi2]
  have him_comm := Complex.imCLM.intervalIntegral_comp_comm hint_c
  change -(∫ t in (0 : ℝ)..1, argDiv w t) = Complex.imCLM (∫ t in (0 : ℝ)..1,
    (-Complex.log (1 - (t : ℂ) * w) / (t : ℂ)))
  rw [← him_comm, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with t ht
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  simp only [Complex.imCLM_apply, argDiv, Complex.div_ofReal_im, Complex.neg_im, Complex.log_im,
    neg_div]

lemma BW_eq_D_of_norm_eq_one {w : ℂ} (hw_norm : ‖w‖ = 1) (hw_im : w.im ≠ 0) :
    BW w = OMA.S_mo_512892.D w := by
  have h1 : Tendsto (fun s : ℝ => BW ((s : ℂ) * w)) (𝓝[<] (1 : ℝ)) (𝓝 (BW w)) := by
    have hcont : ContinuousAt (fun s : ℝ => BW ((s : ℂ) * w)) 1 := by
      have hc : ContinuousAt (fun s : ℝ => (s : ℂ) * w) 1 := by fun_prop
      have hbw : ContinuousAt BW (((1 : ℝ) : ℂ) * w) := by
        simpa using continuousAt_BW_of_im_ne_zero hw_im
      exact ContinuousAt.comp (g := BW) (f := fun s : ℝ => (s : ℂ) * w) hbw hc
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun s : ℝ => OMA.S_mo_512892.D ((s : ℂ) * w)) (𝓝[<] (1 : ℝ))
      (𝓝 (OMA.S_mo_512892.D w)) := by
    unfold OMA.S_mo_512892.D
    have hLi : Tendsto (fun s : ℝ => OMA.S_mo_512892.Li2 ((s : ℂ) * w)) (𝓝[<] (1 : ℝ))
        (𝓝 (OMA.S_mo_512892.Li2 w)) := by
      unfold OMA.S_mo_512892.Li2
      have hsum_inv : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
        have h := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
        have h' := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 1).mpr h
        simpa [one_div] using h'
      refine tendsto_tsum_of_dominated_convergence hsum_inv ?_ ?_
      · intro n
        have hc : ContinuousAt (fun s : ℝ => ((s : ℂ) * w) ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ 2) 1 := by
          fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with s hs n
        rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1,
          hw_norm, mul_one, norm_pow, Complex.norm_natCast]
        have hs1 : s ^ (n + 1) ≤ 1 := pow_le_one₀ hs.1.le hs.2.le
        exact div_le_div_of_nonneg_right hs1 (by positivity)
    have him_tend : Tendsto (fun s : ℝ => (OMA.S_mo_512892.Li2 ((s : ℂ) * w)).im)
        (𝓝[<] (1 : ℝ)) (𝓝 (OMA.S_mo_512892.Li2 w).im) :=
      (Complex.continuous_im.tendsto _).comp hLi
    have hslit : 1 - w ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      right
      simp [hw_im]
    have harg_tend : Tendsto (fun s : ℝ => Complex.arg (1 - (s : ℂ) * w)) (𝓝[<] (1 : ℝ))
        (𝓝 (Complex.arg (1 - w))) := by
      have hc : ContinuousAt (fun s : ℝ => Complex.arg (1 - (s : ℂ) * w)) 1 := by
        have h' : ContinuousAt (fun s : ℝ => 1 - (s : ℂ) * w) 1 := by fun_prop
        exact ContinuousAt.comp (g := Complex.arg) (f := fun s : ℝ => 1 - (s : ℂ) * w)
          (Complex.continuousAt_arg (by simpa using hslit)) h'
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hlog_tend : Tendsto (fun s : ℝ => Real.log ‖(s : ℂ) * w‖) (𝓝[<] (1 : ℝ))
        (𝓝 (Real.log ‖w‖)) := by
      have hc : ContinuousAt (fun s : ℝ => Real.log ‖(s : ℂ) * w‖) 1 := by
        have h' : ContinuousAt (fun s : ℝ => ‖(s : ℂ) * w‖) 1 := by fun_prop
        exact (Real.continuousAt_log (by simp [hw_norm])).comp h'
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact him_tend.add (harg_tend.mul hlog_tend)
  have heq : (fun s : ℝ => BW ((s : ℂ) * w)) =ᶠ[𝓝[<] (1 : ℝ)]
      (fun s : ℝ => OMA.S_mo_512892.D ((s : ℂ) * w)) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with s hs
    apply BW_eq_D_of_norm_lt_one
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1, hw_norm, mul_one]
      exact hs.2
    · simp [mul_ne_zero hs.1.ne' hw_im]
  exact tendsto_nhds_unique h1 (h2.congr' heq.symm)

/-! ### Section 3: Universal 1D derivative formula for `BW ∘ γ` -/

lemma hasDerivAt_log_norm {γ : ℝ → ℂ} {γ' : ℂ} {s₀ : ℝ}
    (hγ : HasDerivAt γ γ' s₀) (hne : γ s₀ ≠ 0) :
    HasDerivAt (fun s => Real.log ‖γ s‖) ((γ' / γ s₀).re) s₀ := by
  have hre : HasDerivAt (fun s => (γ s).re) γ'.re s₀ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s₀ hγ
  have him : HasDerivAt (fun s => (γ s).im) γ'.im s₀ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s₀ hγ
  have hnsq : HasDerivAt (fun s => (γ s).re ^ 2 + (γ s).im ^ 2)
      (2 * (γ s₀).re * γ'.re + 2 * (γ s₀).im * γ'.im) s₀ := by
    have h1 := hre.pow 2
    have h2 := him.pow 2
    have hadd : HasDerivAt (fun s => (γ s).re ^ 2 + (γ s).im ^ 2)
        ((2 : ℕ) * (γ s₀).re ^ (2 - 1) * γ'.re + (2 : ℕ) * (γ s₀).im ^ (2 - 1) * γ'.im) s₀ :=
      h1.add h2
    refine hadd.congr_deriv ?_
    norm_num
  have hnsq_pos : 0 < (γ s₀).re ^ 2 + (γ s₀).im ^ 2 := by
    have hpos : 0 < Complex.normSq (γ s₀) := Complex.normSq_pos.mpr hne
    simpa [Complex.normSq_apply, sq] using hpos
  have hlog := (Real.hasDerivAt_log hnsq_pos.ne').comp s₀ hnsq
  have hhalf : HasDerivAt (fun s => (1 / 2 : ℝ) * Real.log ((γ s).re ^ 2 + (γ s).im ^ 2))
      ((1 / 2 : ℝ) * (((γ s₀).re ^ 2 + (γ s₀).im ^ 2)⁻¹ *
        (2 * (γ s₀).re * γ'.re + 2 * (γ s₀).im * γ'.im))) s₀ :=
    hlog.const_mul (1 / 2 : ℝ)
  have heq : (fun s => (1 / 2 : ℝ) * Real.log ((γ s).re ^ 2 + (γ s).im ^ 2)) =
      (fun s => Real.log ‖γ s‖) := by
    ext s
    have hsq : (γ s).re ^ 2 + (γ s).im ^ 2 = ‖γ s‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [hsq, Real.log_pow]
    ring
  rw [heq] at hhalf
  refine hhalf.congr_deriv ?_
  rw [Complex.div_re, Complex.normSq_apply]
  have hden : (γ s₀).re * (γ s₀).re + (γ s₀).im * (γ s₀).im ≠ 0 := by
    nlinarith [hnsq_pos]
  have hden' : (γ s₀).re ^ 2 + (γ s₀).im ^ 2 ≠ 0 := hnsq_pos.ne'
  field_simp [hden, hden']

lemma hasDerivAt_BW_comp {γ γ' : ℝ → ℂ} {s₀ : ℝ}
    (hγ : ∀ᶠ s in 𝓝 s₀, HasDerivAt γ (γ' s) s)
    (hγ'_cont : ContinuousAt γ' s₀)
    (him : (γ s₀).im ≠ 0) :
    HasDerivAt (fun s => BW (γ s))
      (-Real.log ‖1 - γ s₀‖ * (γ' s₀ / γ s₀).im -
        Real.log ‖γ s₀‖ * (γ' s₀ / (1 - γ s₀)).im) s₀ := by
  have hγ0 : HasDerivAt γ (γ' s₀) s₀ := hγ.self_of_nhds
  have hγ_cont : ContinuousAt γ s₀ := hγ0.continuousAt
  set M : ℝ := ‖γ s₀‖ + 1
  set η : ℝ := |(γ s₀).im| / 2
  set c : ℝ := min (1 / 2) (η / (2 * M))
  have hM_pos : 0 < M := by positivity
  have hη_pos : 0 < η := by
    have : 0 < |(γ s₀).im| := abs_pos.mpr him
    positivity
  have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
  have hev_all : ∀ᶠ s in 𝓝 s₀, HasDerivAt γ (γ' s) s ∧
      ‖γ s‖ ≤ M ∧ ‖γ' s‖ ≤ ‖γ' s₀‖ + 1 ∧ η ≤ |(γ s).im| := by
    have h1 : ∀ᶠ s in 𝓝 s₀, ‖γ s‖ < M := by
      have hc1 : Tendsto (fun s => ‖γ s‖) (𝓝 s₀) (𝓝 ‖γ s₀‖) := hγ_cont.norm.tendsto
      exact hc1.eventually (gt_mem_nhds (by linarith))
    have h2 : ∀ᶠ s in 𝓝 s₀, ‖γ' s‖ < ‖γ' s₀‖ + 1 := by
      have hc2 : Tendsto (fun s => ‖γ' s‖) (𝓝 s₀) (𝓝 ‖γ' s₀‖) := hγ'_cont.norm.tendsto
      exact hc2.eventually (gt_mem_nhds (by linarith))
    have h3 : ∀ᶠ s in 𝓝 s₀, η < |(γ s).im| := by
      have hc3 : Tendsto (fun s => |(γ s).im|) (𝓝 s₀) (𝓝 |(γ s₀).im|) :=
        ((Complex.continuous_im.continuousAt.comp hγ_cont).abs).tendsto
      have hη_lt : η < |(γ s₀).im| := by
        have : 0 < |(γ s₀).im| := abs_pos.mpr him
        dsimp only [η]
        linarith
      exact hc3.eventually (lt_mem_nhds hη_lt)
    filter_upwards [hγ, h1, h2, h3] with s hs h1s h2s h3s
    exact ⟨hs, h1s.le, h2s.le, h3s.le⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hev_all
  have hball_mem : Metric.ball s₀ δ ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ hδ_pos
  have hball_im : ∀ s ∈ Metric.ball s₀ δ, (γ s).im ≠ 0 := by
    intro s hs
    have h4 := (hball hs).2.2.2
    intro h0
    simp [h0] at h4
    linarith
  -- Leibniz rule on ∫ t in 0..1, argDiv (γ s) t
  have hleib := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s t => argDiv (γ s) t)
    (F' := fun s t => (-γ' s / (1 - (t : ℂ) * γ s)).im)
    (bound := fun _ => (‖γ' s₀‖ + 1) / c)
    (x₀ := s₀) (s := Metric.ball s₀ δ) (a := (0 : ℝ)) (b := 1) (μ := volume)
    hball_mem
    (by
      filter_upwards [hball_mem] with s hs
      exact aestronglyMeasurable_argDiv_of_slitPlane fun _ ht =>
        one_sub_mul_mem_slitPlane_of_im_ne_zero (hball_im s hs) ht.1)
    (intervalIntegrable_argDiv_of_im_ne_zero him)
    (by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have hcont : ContinuousOn (fun t : ℝ => (-γ' s₀ / (1 - (t : ℂ) * γ s₀)).im)
          (Set.Ioc 0 1) := by
        intro t ht
        have hne : 1 - (t : ℂ) * γ s₀ ≠ 0 :=
          Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane_of_im_ne_zero him ht.1)
        have h1 : ContinuousAt (fun r : ℝ => -γ' s₀ / (1 - (r : ℂ) * γ s₀)) t :=
          continuousAt_const.div (by fun_prop) hne
        exact (Complex.continuous_im.continuousAt.comp h1).continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioc)
    (by
      filter_upwards with t ht s hs
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      obtain ⟨_, hM_s, hgp_s, hη_s⟩ := hball hs
      have hden_ge : c ≤ ‖1 - (t : ℂ) * γ s‖ := by
        by_cases htM : t ≤ 1 / (2 * M)
        · have h1 : t * ‖γ s‖ ≤ 1 / 2 := by
            have htm : t * (2 * M) ≤ 1 := (le_div_iff₀ (by positivity)).mp htM
            nlinarith [ht.1]
          have h2 : 1 - t * ‖γ s‖ ≤ ‖1 - (t : ℂ) * γ s‖ := by
            have := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * γ s)
            simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1] using this
          exact le_trans (min_le_left _ _) (by linarith)
        · push Not at htM
          have h1 : |(1 - (t : ℂ) * γ s).im| ≤ ‖1 - (t : ℂ) * γ s‖ := Complex.abs_im_le_norm _
          have him_eq : |(1 - (t : ℂ) * γ s).im| = t * |(γ s).im| := by
            simp [abs_neg, abs_mul, abs_of_pos ht.1]
          have h2 : η / (2 * M) ≤ t * |(γ s).im| := by
            have h3 : (1 / (2 * M)) * η ≤ t * |(γ s).im| :=
              mul_le_mul htM.le hη_s hη_pos.le ht.1.le
            have h4 : η / (2 * M) = (1 / (2 * M)) * η := by ring
            linarith
          exact le_trans (min_le_right _ _) (by linarith)
      rw [Real.norm_eq_abs]
      have h1 : |(-γ' s / (1 - (t : ℂ) * γ s)).im| ≤ ‖-γ' s / (1 - (t : ℂ) * γ s)‖ :=
        Complex.abs_im_le_norm _
      rw [norm_div, norm_neg] at h1
      exact le_trans h1 (div_le_div₀ (by positivity) hgp_s hc_pos hden_ge))
    intervalIntegrable_const
    (by
      filter_upwards with t ht s hs
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hslit : 1 - (t : ℂ) * γ s ∈ Complex.slitPlane :=
        one_sub_mul_mem_slitPlane_of_im_ne_zero (hball_im s hs) ht.1
      have h1 : HasDerivAt (fun r => 1 - (t : ℂ) * γ r) (-(t : ℂ) * γ' s) s := by
        have hsub : HasDerivAt (fun r => (1 : ℂ) - (t : ℂ) * γ r) (0 - (t : ℂ) * γ' s) s :=
          (hasDerivAt_const s (1 : ℂ)).sub ((hball hs).1.const_mul (t : ℂ))
        exact hsub.congr_deriv (by ring)
      have h2 := h1.clog_real hslit
      have h3 : HasDerivAt (fun r => Complex.arg (1 - (t : ℂ) * γ r))
          ((-(t : ℂ) * γ' s / (1 - (t : ℂ) * γ s)).im) s := by
        have hcomp : HasDerivAt (fun r => (Complex.log (1 - (t : ℂ) * γ r)).im)
            ((-(t : ℂ) * γ' s / (1 - (t : ℂ) * γ s)).im) s :=
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h2
        simpa only [Complex.log_im] using hcomp
      have h4 := h3.div_const t
      refine h4.congr_deriv ?_
      have heq : -(t : ℂ) * γ' s / (1 - (t : ℂ) * γ s) =
          (t : ℂ) * (-γ' s / (1 - (t : ℂ) * γ s)) := by ring
      rw [heq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      field_simp [ht.1.ne'])
  -- Evaluate ∫ t in 0..1, (-γ' s₀ / (1 - t * γ s₀)).im by FTC
  have hγ0_ne : γ s₀ ≠ 0 := fun h => him (by simp [h])
  have hFTC : ∫ t in (0 : ℝ)..1, (-γ' s₀ / (1 - (t : ℂ) * γ s₀)).im =
      ((γ' s₀ / γ s₀) * Complex.log (1 - γ s₀)).im := by
    have hderiv_F : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ => ((γ' s₀ / γ s₀) * Complex.log (1 - (r : ℂ) * γ s₀)).im)
          ((-γ' s₀ / (1 - (t : ℂ) * γ s₀)).im) t := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hslit : 1 - (t : ℂ) * γ s₀ ∈ Complex.slitPlane :=
        one_sub_mul_mem_slitPlane_of_im_ne_zero_Icc him ht.1
      have h1 : HasDerivAt (fun r : ℝ => 1 - (r : ℂ) * γ s₀) (-γ s₀) t := by
        have hcoe : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        have hsub : HasDerivAt (fun r : ℝ => (1 : ℂ) - (r : ℂ) * γ s₀) (0 - 1 * γ s₀) t :=
          (hasDerivAt_const t (1 : ℂ)).sub (hcoe.mul_const (γ s₀))
        exact hsub.congr_deriv (by ring)
      have h2 := (h1.clog_real hslit).const_mul (γ' s₀ / γ s₀)
      have h3 : HasDerivAt (fun r : ℝ => ((γ' s₀ / γ s₀) * Complex.log (1 - (r : ℂ) * γ s₀)).im)
          (((γ' s₀ / γ s₀) * (-γ s₀ / (1 - (t : ℂ) * γ s₀))).im) t :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h2
      refine h3.congr_deriv ?_
      congr 1
      field_simp [hγ0_ne]
    have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_F hleib.1
    simpa [Complex.log_one] using hres
  have hderiv_int : HasDerivAt (fun s => -(∫ t in (0 : ℝ)..1, argDiv (γ s) t))
      (-((γ' s₀ / γ s₀) * Complex.log (1 - γ s₀)).im) s₀ := by
    have := hleib.2.neg
    rwa [hFTC] at this
  have hslit_1 : 1 - γ s₀ ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    right
    simp [him]
  have hderiv_arg : HasDerivAt (fun s => Complex.arg (1 - γ s))
      ((-γ' s₀ / (1 - γ s₀)).im) s₀ := by
    have h1 : HasDerivAt (fun s => 1 - γ s) (-γ' s₀) s₀ := by
      have hsub : HasDerivAt (fun s => (1 : ℂ) - γ s) (0 - γ' s₀) s₀ :=
        (hasDerivAt_const s₀ (1 : ℂ)).sub hγ0
      exact hsub.congr_deriv (by ring)
    have h2 : HasDerivAt (fun s => (Complex.log (1 - γ s)).im)
        ((-γ' s₀ / (1 - γ s₀)).im) s₀ :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt s₀ (h1.clog_real hslit_1)
    simpa only [Complex.log_im] using h2
  have hderiv_log : HasDerivAt (fun s => Real.log ‖γ s‖) ((γ' s₀ / γ s₀).re) s₀ :=
    hasDerivAt_log_norm hγ0 hγ0_ne
  have hderiv_prod := hderiv_arg.mul hderiv_log
  have hderiv_sum := hderiv_int.add hderiv_prod
  have hcongr : (fun s => BW (γ s)) =ᶠ[𝓝 s₀]
      (fun s => -(∫ t in (0 : ℝ)..1, argDiv (γ s) t) + Complex.arg (1 - γ s) * Real.log ‖γ s‖) := by
    filter_upwards [hball_mem] with s hs
    exact BW_of_im_ne_zero (hball_im s hs)
  have hfinal := hderiv_sum.congr_of_eventuallyEq hcongr
  refine hfinal.congr_deriv ?_
  rw [Complex.mul_im, Complex.log_re, Complex.log_im, neg_div, Complex.neg_im]
  ring

/-! ### Section 4: Functional equations of `BW` (inversion, reflection, 5-term) -/

lemma eq_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt f 0 t) :
    f b = f a := by
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hab hcont hderiv
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hsub : f b - f a = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hba
  linarith

lemma BW_inv (w : ℂ) : BW w⁻¹ = -BW w := by
  by_cases hw : w.im = 0
  · have hi : (w⁻¹).im = 0 := by simp [Complex.inv_im, hw]
    simp [BW, hw, hi]
  · have hne : w ≠ 0 := fun h => hw (by simp [h])
    set u : ℂ := w / (‖w‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      simp [u, Complex.norm_real, div_self (norm_ne_zero_iff.mpr hne)]
    have hu_im : u.im ≠ 0 := by
      have : u.im = w.im / ‖w‖ := by simp [u, Complex.div_ofReal_im]
      rw [this]
      exact div_ne_zero hw (norm_ne_zero_iff.mpr hne)
    let f : ℝ → ℝ := fun s => BW ((s : ℂ) * u) + BW (((s : ℂ) * u)⁻¹)
    have hf_at_one : f 1 = 0 := by
      have hu_inv : u⁻¹ = starRingEnd ℂ u := by
        rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hu_norm]
        simp
      simp only [f, Complex.ofReal_one, one_mul, hu_inv, BW_conj, add_neg_cancel]
    have hf_deriv : ∀ s : ℝ, 0 < s → HasDerivAt f 0 s := by
      intro s hs
      have h1_im : ((s : ℂ) * u).im ≠ 0 := by simp [mul_ne_zero hs.ne' hu_im]
      have h1_ne : (s : ℂ) * u ≠ 0 := fun h => h1_im (by simp [h])
      have h2_im : (((s : ℂ) * u)⁻¹).im ≠ 0 := by
        have hnsq : Complex.normSq ((s : ℂ) * u) ≠ 0 := (Complex.normSq_pos.mpr h1_ne).ne'
        rw [Complex.inv_im]
        exact div_ne_zero (neg_ne_zero.mpr h1_im) hnsq
      have hγ1 : ∀ᶠ (r : ℝ) in 𝓝 s, HasDerivAt (fun t : ℝ => (t : ℂ) * u) u r :=
        Eventually.of_forall fun r => by
          have h := (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const u
          exact h.congr_deriv (by simp)
      have hd1 := hasDerivAt_BW_comp hγ1 continuousAt_const h1_im
      have hγ2 : ∀ᶠ (r : ℝ) in 𝓝 s, HasDerivAt (fun t : ℝ => ((t : ℂ) * u)⁻¹)
          (-u / ((r : ℂ) * u) ^ 2) r := by
        filter_upwards [Ioi_mem_nhds hs] with r hr
        have hr_ne : (r : ℂ) * u ≠ 0 := by
          intro h0
          have : ((r : ℂ) * u).im = 0 := by simp [h0]
          simp [mul_ne_zero hr.ne' hu_im] at this
        have h := ((Complex.ofRealCLM.hasDerivAt (x := r)).mul_const u).inv hr_ne
        exact h.congr_deriv (by simp [neg_div])
      have hγ2'_cont : ContinuousAt (fun r : ℝ => -u / ((r : ℂ) * u) ^ 2) s := by
        exact continuousAt_const.div ((continuous_ofReal.continuousAt.mul continuousAt_const).pow 2)
          (pow_ne_zero 2 h1_ne)
      have hd2 := hasDerivAt_BW_comp hγ2 hγ2'_cont h2_im
      refine (hd1.add hd2).congr_deriv ?_
      have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
      have hsu_ne : (s : ℂ) * u ≠ 0 := h1_ne
      have h1sub_ne : 1 - (s : ℂ) * u ≠ 0 := fun h => by
        have h0 : (1 - (s : ℂ) * u).im = -((s : ℂ) * u).im := by simp
        rw [h, Complex.zero_im] at h0
        exact h1_im (neg_eq_zero.mp h0.symm)
      have hq1 : u / ((s : ℂ) * u) = (1 / s : ℝ) := by
        have hu_ne : u ≠ 0 := fun h => hu_im (by simp [h])
        push_cast
        field_simp [hu_ne, hs_ne]
      have hq2 : (-u / ((s : ℂ) * u) ^ 2) / ((s : ℂ) * u)⁻¹ = -(1 / s : ℝ) := by
        have hu_ne : u ≠ 0 := fun h => hu_im (by simp [h])
        push_cast
        field_simp [hu_ne, hs_ne]
      have hq3 : (-u / ((s : ℂ) * u) ^ 2) / (1 - ((s : ℂ) * u)⁻¹) =
          u / (1 - (s : ℂ) * u) + (1 / s : ℝ) := by
        have hu_ne : u ≠ 0 := fun h => hu_im (by simp [h])
        set d : ℂ := 1 - (s : ℂ) * u
        have hd_ne : d ≠ 0 := h1sub_ne
        have hsubinv : 1 - ((s : ℂ) * u)⁻¹ = -d / ((s : ℂ) * u) := by
          rw [eq_div_iff hsu_ne, sub_mul, one_mul, inv_mul_cancel₀ hsu_ne]
          dsimp only [d]
          ring
        rw [hsubinv]
        change (-u / ((s : ℂ) * u) ^ 2) / (-d / ((s : ℂ) * u)) = u / d + (1 / s : ℝ)
        push_cast
        field_simp [hu_ne, hs_ne, hd_ne]
        dsimp only [d]
        ring
      have hlog_inv : Real.log ‖((s : ℂ) * u)⁻¹‖ = -Real.log ‖(s : ℂ) * u‖ := by
        rw [norm_inv, Real.log_inv]
      rw [hq1, hq2, hq3, hlog_inv]
      simp only [Complex.ofReal_im, Complex.neg_im, Complex.add_im, add_zero]
      ring
    have hf_cont : ∀ s : ℝ, 0 < s → ContinuousAt f s := fun s hs => (hf_deriv s hs).continuousAt
    have hw_eq : (‖w‖ : ℂ) * u = w := by
      simp [u, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne))]
    have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hne
    have hf_wn : f ‖w‖ = 0 := by
      rcases lt_trichotomy (1 : ℝ) ‖w‖ with hlt | heq | hgt
      · have h := eq_of_hasDerivAt_zero hlt
          (fun s hs => (hf_cont s (lt_of_lt_of_le zero_lt_one hs.1)).continuousWithinAt)
          (fun s hs => hf_deriv s (lt_trans zero_lt_one hs.1))
        linarith
      · rw [← heq, hf_at_one]
      · have h := eq_of_hasDerivAt_zero hgt
          (fun s hs => (hf_cont s (lt_of_lt_of_le hwn_pos hs.1)).continuousWithinAt)
          (fun s hs => hf_deriv s (lt_trans hwn_pos hs.1))
        linarith
    have hsum : BW w + BW w⁻¹ = 0 := by
      rw [← hw_eq]
      exact hf_wn
    linarith

lemma continuousAt_BW_of_real_gt_one {r₀ : ℝ} (hr₀ : 1 < r₀) : ContinuousAt BW (r₀ : ℂ) := by
  have hinv_cont : ContinuousAt (fun w : ℂ => -BW w⁻¹) (r₀ : ℂ) := by
    have h1 : ContinuousAt (fun w : ℂ => w⁻¹) (r₀ : ℂ) :=
      continuousAt_inv₀ (Complex.ofReal_ne_zero.mpr (by linarith))
    have h2 : ContinuousAt BW ((r₀⁻¹ : ℝ) : ℂ) :=
      continuousAt_BW_of_real_lt_one (inv_ne_zero (by linarith)) (inv_lt_one_of_one_lt₀ hr₀)
    have h3 : ((r₀ : ℂ)⁻¹) = ((r₀⁻¹ : ℝ) : ℂ) := by simp
    rw [← h3] at h2
    exact (h2.comp h1).neg
  have heq : (fun w : ℂ => -BW w⁻¹) = BW := by
    ext w
    rw [BW_inv, neg_neg]
  rwa [heq] at hinv_cont

lemma continuous_BW : Continuous BW := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w.im = 0
  · have hcoe : w = (w.re : ℂ) := Complex.ext rfl (by simpa using hw)
    rw [hcoe]
    rcases lt_trichotomy w.re 0 with hneg | hzero | hpos
    · exact continuousAt_BW_of_real_lt_one hneg.ne (by linarith)
    · simpa [hzero] using continuousAt_BW_zero
    · rcases lt_trichotomy w.re 1 with hlt | hone | hgt
      · exact continuousAt_BW_of_real_lt_one hpos.ne' hlt
      · simpa [hone] using continuousAt_BW_one
      · exact continuousAt_BW_of_real_gt_one hgt
  · exact continuousAt_BW_of_im_ne_zero hw

lemma BW_one_sub (w : ℂ) : BW (1 - w) = -BW w := by
  by_cases hw : w.im = 0
  · have h1 : (1 - w).im = 0 := by simp [hw]
    simp [BW, hw, h1]
  · let γ : ℝ → ℂ := fun s => (1 / 2 : ℂ) + (s : ℂ) * (w - 1 / 2)
    let f : ℝ → ℝ := fun s => BW (γ s) + BW (1 - γ s)
    have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
      have hγc : Continuous γ := by fun_prop
      exact ((continuous_BW.comp hγc).add (continuous_BW.comp (continuous_const.sub hγc))).continuousOn
    have hf_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f 0 s := by
      intro s hs
      have h1_im : (γ s).im ≠ 0 := by
        simp [γ, mul_ne_zero hs.1.ne' hw]
      have h2_im : (1 - γ s).im ≠ 0 := by
        simp [h1_im]
      have hγ1 : ∀ᶠ (r : ℝ) in 𝓝 s, HasDerivAt γ (w - 1 / 2) r :=
        Eventually.of_forall fun r => by
          have h := (hasDerivAt_const r (1 / 2 : ℂ)).add
            ((Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (w - 1 / 2))
          exact h.congr_deriv (by simp)
      have hd1 := hasDerivAt_BW_comp hγ1 continuousAt_const h1_im
      have hγ2 : ∀ᶠ (r : ℝ) in 𝓝 s, HasDerivAt (fun t => 1 - γ t) (-(w - 1 / 2)) r :=
        Eventually.of_forall fun r => by
          have h' := (hasDerivAt_const r (1 : ℂ)).sub
            ((hasDerivAt_const r (1 / 2 : ℂ)).add
              ((Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (w - 1 / 2)))
          exact h'.congr_deriv (by simp)
      have hd2 := hasDerivAt_BW_comp hγ2 continuousAt_const h2_im
      refine (hd1.add hd2).congr_deriv ?_
      have hsub : 1 - (1 - γ s) = γ s := by ring
      rw [hsub, neg_div, neg_div, Complex.neg_im, Complex.neg_im]
      ring
    have heq := eq_of_hasDerivAt_zero zero_lt_one hf_cont hf_deriv
    have h0 : f 0 = 0 := by
      have h1 : γ 0 = (1 / 2 : ℂ) := by simp [γ]
      have h2 : 1 - γ 0 = (1 / 2 : ℂ) := by rw [h1]; ring
      have him0 : ((1 / 2 : ℂ)).im = 0 := by simp
      show BW (γ 0) + BW (1 - γ 0) = 0
      rw [h2, h1, BW_of_im_eq_zero him0, add_zero]
    have h1 : γ 1 = w := by simp [γ]
    have hsum : BW w + BW (1 - w) = 0 := by
      simpa [f, h1, h0] using heq
    linarith

/-- Five-term Abel/Rogers relation for `BW` whenever the four moving arguments along `t ↦ (x, t * y)`
stay off the real axis for all `t ∈ (0, 1]`. -/
lemma BW_five_term (x y : ℂ)
    (h1 : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ((t : ℂ) * y).im ≠ 0)
    (h2 : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (1 - (t : ℂ) * x * y).im ≠ 0)
    (h3 : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ((1 - x) / (1 - (t : ℂ) * x * y)).im ≠ 0)
    (h4 : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ((1 - (t : ℂ) * y) / (1 - (t : ℂ) * x * y)).im ≠ 0) :
    BW x + BW y + BW ((1 - x) / (1 - x * y)) + BW (1 - x * y) +
      BW ((1 - y) / (1 - x * y)) = 0 := by
  let u₁ : ℝ → ℂ := fun t => (t : ℂ) * y
  let u₂ : ℝ → ℂ := fun t => 1 - (t : ℂ) * x * y
  let u₃ : ℝ → ℂ := fun t => (1 - x) / (1 - (t : ℂ) * x * y)
  let u₄ : ℝ → ℂ := fun t => (1 - (t : ℂ) * y) / (1 - (t : ℂ) * x * y)
  let g : ℝ → ℝ := fun t => BW x + BW (u₁ t) + BW (u₃ t) + BW (u₂ t) + BW (u₄ t)
  have hu₂_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, u₂ t ≠ 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · simp [u₂]
    · intro h0
      exact h2 t ⟨hpos, ht.2⟩ (by simp [u₂] at h0; simp [h0])
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    have hc1 : ContinuousOn u₁ (Set.Icc 0 1) := by fun_prop
    have hc2 : ContinuousOn u₂ (Set.Icc 0 1) := by fun_prop
    have hc3 : ContinuousOn u₃ (Set.Icc 0 1) := continuousOn_const.div hc2 hu₂_ne
    have hc4 : ContinuousOn u₄ (Set.Icc 0 1) :=
      (continuousOn_const.sub hc1).div hc2 hu₂_ne
    exact ((((continuousOn_const.add (continuous_BW.comp_continuousOn hc1)).add
      (continuous_BW.comp_continuousOn hc3)).add
      (continuous_BW.comp_continuousOn hc2)).add
      (continuous_BW.comp_continuousOn hc4))
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g 0 t := by
    intro t ht
    have htoc : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have hi1 : (u₁ t).im ≠ 0 := h1 t htoc
    have hi2 : (u₂ t).im ≠ 0 := h2 t htoc
    have hi3 : (u₃ t).im ≠ 0 := h3 t htoc
    have hi4 : (u₄ t).im ≠ 0 := h4 t htoc
    have hu₂_ev : ∀ᶠ r in 𝓝 t, u₂ r ≠ 0 := by
      have hc : ContinuousAt u₂ t := by fun_prop
      exact hc.eventually_ne (fun h => hi2 (by simp [h]))
    -- Derivatives of u₁, u₂, u₃, u₄
    have hd_u1 : ∀ r : ℝ, HasDerivAt u₁ y r := fun r => by
      have h := (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const y
      exact h.congr_deriv (by simp)
    have hd_u2 : ∀ r : ℝ, HasDerivAt u₂ (-(x * y)) r := fun r => by
      have hu2_eq : u₂ = fun s : ℝ => 1 - (s : ℂ) * (x * y) := by
        ext s; simp [u₂, mul_assoc]
      rw [hu2_eq]
      have h := (hasDerivAt_const r (1 : ℂ)).sub
        ((Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (x * y))
      exact h.congr_deriv (by simp)
    have hd_u3 : ∀ᶠ r in 𝓝 t, HasDerivAt u₃ ((1 - x) * (x * y) / (u₂ r) ^ 2) r := by
      filter_upwards [hu₂_ev] with r hr
      have h := (hasDerivAt_const r (1 - x)).div (hd_u2 r) hr
      exact h.congr_deriv (by ring)
    have hd_u4 : ∀ᶠ r in 𝓝 t, HasDerivAt u₄ (-y * (1 - x) / (u₂ r) ^ 2) r := by
      filter_upwards [hu₂_ev] with r hr
      have hnum : HasDerivAt (fun s : ℝ => 1 - (s : ℂ) * y) (-y) r := by
        have h := (hasDerivAt_const r (1 : ℂ)).sub (hd_u1 r)
        exact h.congr_deriv (by ring)
      have h := hnum.div (hd_u2 r) hr
      refine h.congr_deriv ?_
      simp only [u₂]
      ring
    have hcu2 : ContinuousAt u₂ t := by fun_prop
    have hB1 := hasDerivAt_BW_comp (Eventually.of_forall hd_u1) continuousAt_const hi1
    have hB2 := hasDerivAt_BW_comp (Eventually.of_forall hd_u2) continuousAt_const hi2
    have hB3 := hasDerivAt_BW_comp hd_u3
      (continuousAt_const.div (hcu2.pow 2)
        (pow_ne_zero 2 (hu₂_ne t ⟨ht.1.le, ht.2.le⟩))) hi3
    have hB4 := hasDerivAt_BW_comp hd_u4
      (continuousAt_const.div (hcu2.pow 2)
        (pow_ne_zero 2 (hu₂_ne t ⟨ht.1.le, ht.2.le⟩))) hi4
    have hsum := (((hasDerivAt_const t (BW x)).add hB1).add hB3).add hB2 |>.add hB4
    refine hsum.congr_deriv ?_
    -- All nonzero facts for field_simp and Real.log_mul / Real.log_div
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have hy_ne : y ≠ 0 := fun h => hi1 (by simp [u₁, h])
    have hx_ne : x ≠ 0 := fun h => hi2 (by simp [u₂, h])
    have h1x_ne : 1 - x ≠ 0 := fun h => hi3 (by simp [u₃, h])
    have h1ty_ne : 1 - (t : ℂ) * y ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp [u₁] at hi1
      simp [hi1] at this
    have h1txy_ne : 1 - (t : ℂ) * x * y ≠ 0 := hu₂_ne t ⟨ht.1.le, ht.2.le⟩
    -- Simplify the 8 quotient expressions inside .im
    set d1 : ℂ := 1 - (t : ℂ) * y
    set d2 : ℂ := 1 - (t : ℂ) * x * y
    have hd1_ne : d1 ≠ 0 := h1ty_ne
    have hd2_ne : d2 ≠ 0 := h1txy_ne
    set A : ℝ := (y / d1).im
    set B : ℝ := ((x * y) / d2).im
    have him_1a : (y / u₁ t).im = 0 := by
      have : y / u₁ t = ((1 / t : ℝ) : ℂ) := by
        simp only [u₁]; push_cast; field_simp [hy_ne, ht_ne]
      rw [this, Complex.ofReal_im]
    have him_1b : (y / (1 - u₁ t)).im = A := rfl
    have him_2a : (-(x * y) / u₂ t).im = -B := by
      simp only [u₂, B, d2, neg_div, Complex.neg_im]
    have him_2b : (-(x * y) / (1 - u₂ t)).im = 0 := by
      have : -(x * y) / (1 - u₂ t) = ((-1 / t : ℝ) : ℂ) := by
        simp only [u₂]; push_cast; field_simp [hx_ne, hy_ne, ht_ne]; ring
      rw [this, Complex.ofReal_im]
    have him_3a : (((1 - x) * (x * y) / (u₂ t) ^ 2) / u₃ t).im = B := by
      have : ((1 - x) * (x * y) / d2 ^ 2) / ((1 - x) / d2) = (x * y) / d2 := by
        field_simp [h1x_ne, hd2_ne]
      exact congrArg Complex.im this
    have h1u3 : 1 - u₃ t = x * d1 / d2 := by
      show 1 - (1 - x) / d2 = x * d1 / d2
      rw [eq_div_iff hd2_ne, sub_mul, one_mul, div_mul_cancel₀ _ hd2_ne]
      dsimp only [d1, d2]
      ring
    have him_3b : (((1 - x) * (x * y) / (u₂ t) ^ 2) / (1 - u₃ t)).im = A - B := by
      have hq : ((1 - x) * (x * y) / (u₂ t) ^ 2) / (1 - u₃ t) = y / d1 - (x * y) / d2 := by
        rw [h1u3]
        change ((1 - x) * (x * y) / d2 ^ 2) / (x * d1 / d2) = y / d1 - (x * y) / d2
        field_simp [hx_ne, hd1_ne, hd2_ne]
        dsimp only [d1, d2]
        ring
      rw [hq, Complex.sub_im]
    have him_4a : ((-y * (1 - x) / (u₂ t) ^ 2) / u₄ t).im = -A + B := by
      have hq : (-y * (1 - x) / (u₂ t) ^ 2) / u₄ t = -(y / d1) + (x * y) / d2 := by
        change (-y * (1 - x) / d2 ^ 2) / (d1 / d2) = -(y / d1) + (x * y) / d2
        field_simp [hd1_ne, hd2_ne]
        dsimp only [d1, d2]
        ring
      rw [hq, Complex.add_im, Complex.neg_im]
    have h1u4 : 1 - u₄ t = (t : ℂ) * y * (1 - x) / d2 := by
      show 1 - d1 / d2 = (t : ℂ) * y * (1 - x) / d2
      rw [eq_div_iff hd2_ne, sub_mul, one_mul, div_mul_cancel₀ _ hd2_ne]
      dsimp only [d1, d2]
      ring
    have him_4b : ((-y * (1 - x) / (u₂ t) ^ 2) / (1 - u₄ t)).im = -B := by
      have hq : (-y * (1 - x) / (u₂ t) ^ 2) / (1 - u₄ t) =
          ((-1 / t : ℝ) : ℂ) - (x * y) / d2 := by
        rw [h1u4]
        change (-y * (1 - x) / d2 ^ 2) / ((t : ℂ) * y * (1 - x) / d2) =
          ((-1 / t : ℝ) : ℂ) - (x * y) / d2
        push_cast
        field_simp [ht_ne, hy_ne, h1x_ne, hd2_ne]
        dsimp only [d2]
        ring
      rw [hq, Complex.sub_im, Complex.ofReal_im, zero_sub]
    -- Simplify the 6 log-norm expressions into base logs
    have hn_t : ‖(t : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr ht_ne
    have hn_x : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx_ne
    have hn_y : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy_ne
    have hn_1x : ‖1 - x‖ ≠ 0 := norm_ne_zero_iff.mpr h1x_ne
    have hn_1ty : ‖d1‖ ≠ 0 := norm_ne_zero_iff.mpr hd1_ne
    have hn_1txy : ‖d2‖ ≠ 0 := norm_ne_zero_iff.mpr hd2_ne
    have hlog_u1 : Real.log ‖u₁ t‖ = Real.log ‖(t : ℂ)‖ + Real.log ‖y‖ := by
      simp only [u₁, norm_mul, Real.log_mul hn_t hn_y]
    have hlog_1u2 : Real.log ‖1 - u₂ t‖ = Real.log ‖(t : ℂ)‖ + Real.log ‖x‖ + Real.log ‖y‖ := by
      have hsub : 1 - u₂ t = (t : ℂ) * x * y := by simp [u₂]
      rw [hsub, norm_mul, norm_mul, Real.log_mul (mul_ne_zero hn_t hn_x) hn_y,
        Real.log_mul hn_t hn_x]
    have hlog_u3 : Real.log ‖u₃ t‖ = Real.log ‖1 - x‖ - Real.log ‖d2‖ := by
      simp only [u₃, d2, norm_div, Real.log_div hn_1x hn_1txy]
    have hlog_1u3 : Real.log ‖1 - u₃ t‖ =
        Real.log ‖x‖ + Real.log ‖d1‖ - Real.log ‖d2‖ := by
      rw [h1u3, norm_div, norm_mul, Real.log_div (mul_ne_zero hn_x hn_1ty) hn_1txy,
        Real.log_mul hn_x hn_1ty]
    have hlog_u4 : Real.log ‖u₄ t‖ =
        Real.log ‖d1‖ - Real.log ‖d2‖ := by
      simp only [u₄, d1, d2, norm_div, Real.log_div hn_1ty hn_1txy]
    have hlog_1u4 : Real.log ‖1 - u₄ t‖ =
        Real.log ‖(t : ℂ)‖ + Real.log ‖y‖ + Real.log ‖1 - x‖ - Real.log ‖d2‖ := by
      rw [h1u4, norm_div, norm_mul, norm_mul,
        Real.log_div (mul_ne_zero (mul_ne_zero hn_t hn_y) hn_1x) hn_1txy,
        Real.log_mul (mul_ne_zero hn_t hn_y) hn_1x, Real.log_mul hn_t hn_y]
    rw [him_1a, him_2a, him_2b, him_3a, him_3b, him_4a, him_4b,
      hlog_u1, hlog_1u2, hlog_u3, hlog_1u3, hlog_u4, hlog_1u4]
    ring
  have hconst := eq_of_hasDerivAt_zero zero_lt_one hg_cont hg_deriv
  have hg0 : g 0 = 0 := by
    have h01 : u₁ 0 = 0 := by simp [u₁]
    have h02 : u₂ 0 = 1 := by simp [u₂]
    have h03 : u₃ 0 = 1 - x := by simp [u₃]
    have h04 : u₄ 0 = 1 := by simp [u₄]
    simp only [g, h01, h02, h03, h04, BW_of_im_eq_zero (show (0 : ℂ).im = 0 by simp),
      BW_of_im_eq_zero (show (1 : ℂ).im = 0 by simp), BW_one_sub]
    ring
  have hg1 : g 1 = BW x + BW y + BW ((1 - x) / (1 - x * y)) + BW (1 - x * y) +
      BW ((1 - y) / (1 - x * y)) := by
    simp [g, u₁, u₂, u₃, u₄]
  linarith

/-! ### Section 5: Explicit algebraic verification in `ℚ(ω, √13)` and 5-relation telescoping -/

/-- `w = ω = e^(iπ/3) = (1 + i√3) / 2`. -/
noncomputable abbrev w : ℂ := OMA.S_mo_512892.ω

/-- `u = (1 + √13) / 2 ∈ ℝ ⊂ ℂ`. -/
noncomputable def u : ℂ := (((1 + Real.sqrt 13) / 2 : ℝ) : ℂ)

lemma w_eq : w = ((1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I := by
  unfold w OMA.S_mo_512892.ω
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_three, Real.sin_pi_div_three]

lemma w_re : w.re = 1 / 2 := by
  rw [w_eq]
  simp

lemma w_im : w.im = Real.sqrt 3 / 2 := by
  rw [w_eq]
  simp

lemma w_sq : w ^ 2 = w - 1 := by
  rw [w_eq]
  apply Complex.ext <;> simp [sq] <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

lemma w_conj : starRingEnd ℂ w = 1 - w := by
  rw [w_eq, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  apply Complex.ext
  · simp
    norm_num
  · simp

lemma u_re : u.re = (1 + Real.sqrt 13) / 2 := by
  simp [u]

lemma u_im : u.im = 0 := by
  simp [u]

lemma u_sq : u ^ 2 = u + 3 := by
  unfold u
  rw [← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_add]
  congr 1
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)]

lemma u_conj : starRingEnd ℂ u = u := by
  unfold u
  exact Complex.conj_ofReal _

lemma sqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

lemma sqrt13_gt : (36 / 10 : ℝ) < Real.sqrt 13 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

lemma sqrt13_lt : Real.sqrt 13 < (361 / 100 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

lemma sqrt39_eq : Real.sqrt 39 = Real.sqrt 3 * Real.sqrt 13 := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

lemma one_div_two_coe : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
lemma one_div_three_coe : (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by push_cast; rfl
lemma two_div_three_coe : (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) := by push_cast; rfl
lemma one_div_six_coe : (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) := by push_cast; rfl

lemma one_div_two_re : (1 / 2 : ℂ).re = 1 / 2 := by rw [one_div_two_coe, Complex.ofReal_re]
lemma one_div_two_im : (1 / 2 : ℂ).im = 0 := by rw [one_div_two_coe, Complex.ofReal_im]
lemma one_div_three_re : (1 / 3 : ℂ).re = 1 / 3 := by rw [one_div_three_coe, Complex.ofReal_re]
lemma one_div_three_im : (1 / 3 : ℂ).im = 0 := by rw [one_div_three_coe, Complex.ofReal_im]
lemma two_div_three_re : (2 / 3 : ℂ).re = 2 / 3 := by rw [two_div_three_coe, Complex.ofReal_re]
lemma two_div_three_im : (2 / 3 : ℂ).im = 0 := by rw [two_div_three_coe, Complex.ofReal_im]
lemma one_div_six_re : (1 / 6 : ℂ).re = 1 / 6 := by rw [one_div_six_coe, Complex.ofReal_re]
lemma one_div_six_im : (1 / 6 : ℂ).im = 0 := by rw [one_div_six_coe, Complex.ofReal_im]

lemma z_eq_wu :
    OMA.S_mo_512892.z = 1 + w - (1 / 3 : ℂ) * u - (1 / 3 : ℂ) * (w * u) := by
  unfold OMA.S_mo_512892.z OMA.S_mo_512892.r
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_six, Real.sin_pi_div_six]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.one_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im,
      one_div_three_re, one_div_three_im, w_re, w_im, u_re, u_im, sqrt39_eq]
    linear_combination ((5 - Real.sqrt 13) / 12) * hs3
  · simp only [Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_re,
      one_div_three_re, one_div_three_im, w_re, w_im, u_re, u_im, sqrt39_eq]
    ring

lemma norm_w_eq_one : ‖w‖ = 1 := by
  unfold w OMA.S_mo_512892.ω
  simpa using Complex.norm_exp_ofReal_mul_I (Real.pi / 3)

lemma norm_z_lt_one : ‖OMA.S_mo_512892.z‖ < 1 := by
  unfold OMA.S_mo_512892.z OMA.S_mo_512892.r
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h1 : 0 < 5 * Real.sqrt 3 - Real.sqrt 39 := by
    rw [sqrt39_eq]
    nlinarith [sqrt3_pos, sqrt13_lt]
  have h2 : (5 * Real.sqrt 3 - Real.sqrt 39) / 6 < 1 := by
    rw [sqrt39_eq]
    have hs3 : Real.sqrt 3 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    nlinarith [sqrt3_pos, sqrt13_gt, hs3]
  rw [abs_of_pos (by linarith)]
  exact h2

lemma z_re : OMA.S_mo_512892.z.re = (5 - Real.sqrt 13) / 4 := by
  rw [z_eq_wu]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re,
    one_div_three_re, one_div_three_im, w_re, w_im, u_re, u_im]
  ring

lemma z_im : OMA.S_mo_512892.z.im = Real.sqrt 3 * (5 - Real.sqrt 13) / 12 := by
  rw [z_eq_wu]
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.mul_re,
    Complex.one_im, one_div_three_re, one_div_three_im, w_re, w_im, u_re, u_im]
  ring

lemma z_im_ne_zero : OMA.S_mo_512892.z.im ≠ 0 := by
  rw [z_im]
  have h5 : 0 < 5 - Real.sqrt 13 := by linarith [sqrt13_lt]
  exact ne_of_gt (by positivity)

/-- Helper: `a / b` has nonzero imaginary part whenever `(a * conj b).im ≠ 0` and `b ≠ 0`. -/
lemma div_im_ne_zero {a b : ℂ} (hb : b ≠ 0) (hab : (a * starRingEnd ℂ b).im ≠ 0) :
    (a / b).im ≠ 0 := by
  have hdiv : a / b = (a * starRingEnd ℂ b) / (Complex.normSq b : ℂ) := by
    rw [div_eq_mul_inv, Complex.inv_def, Complex.ofReal_inv, ← div_eq_mul_inv, mul_div_assoc]
  rw [hdiv, Complex.div_ofReal_im]
  exact div_ne_zero hab (Complex.normSq_pos.mpr hb).ne'

/-- Helper: `(1 + w - u/3 - wu/3)` and all five relations' constants. -/
noncomputable def c3 : ℂ := -1 + w + u
noncomputable def c4 : ℂ := w + u
noncomputable def y3 : ℂ := -(1 / 2 : ℂ) + (1 / 2 : ℂ) * w + (1 / 3 : ℂ) * u - (1 / 6 : ℂ) * (w * u)
noncomputable def c6 : ℂ := 1 - 2 * w
noncomputable def c7 : ℂ := w + (1 / 3 : ℂ) * u - (2 / 3 : ℂ) * (w * u)
noncomputable def c8 : ℂ := (1 / 2 : ℂ) - (1 / 2 : ℂ) * w + (1 / 2 : ℂ) * (w * u)

lemma c3_re : c3.re = Real.sqrt 13 / 2 := by
  unfold c3
  simp only [Complex.add_re, Complex.neg_re, Complex.one_re, w_re, u_re]
  ring

lemma c3_im : c3.im = Real.sqrt 3 / 2 := by
  unfold c3
  simp only [Complex.add_im, Complex.neg_im, Complex.one_im, w_im, u_im]
  ring

lemma y3_re : y3.re = (-1 + Real.sqrt 13) / 8 := by
  unfold y3
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re,
    one_div_two_re, one_div_two_im, one_div_three_re, one_div_three_im,
    one_div_six_re, one_div_six_im, w_re, w_im, u_re, u_im]
  ring

lemma y3_im : y3.im = Real.sqrt 3 * (5 - Real.sqrt 13) / 24 := by
  unfold y3
  simp only [Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.mul_im, Complex.mul_re,
    one_div_two_re, one_div_two_im, one_div_three_re, one_div_three_im,
    one_div_six_re, one_div_six_im, w_re, w_im, u_re, u_im]
  ring

lemma c7_re : c7.re = 1 / 2 := by
  unfold c7
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re,
    one_div_three_re, one_div_three_im, two_div_three_re, two_div_three_im,
    w_re, w_im, u_re, u_im]
  ring

lemma c7_im : c7.im = Real.sqrt 3 * (2 - Real.sqrt 13) / 6 := by
  unfold c7
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.mul_re,
    one_div_three_re, one_div_three_im, two_div_three_re, two_div_three_im,
    w_re, w_im, u_re, u_im]
  ring

lemma rel1_BW :
    BW (-OMA.S_mo_512892.z) + BW c4 - BW OMA.S_mo_512892.z + BW c3 = 0 := by
  set z := OMA.S_mo_512892.z
  have hz_im_pos : 0 < z.im := by
    rw [show z.im = Real.sqrt 3 * (5 - Real.sqrt 13) / 12 from z_im]
    have h5 : 0 < 5 - Real.sqrt 13 := by linarith [sqrt13_lt]
    positivity
  have h5 := BW_five_term (-1 : ℂ) (-z)
    (fun t ht => by
      have : ((t : ℂ) * (-z)).im = -(t * z.im) := by simp
      rw [this]
      exact neg_ne_zero.mpr (mul_ne_zero ht.1.ne' hz_im_pos.ne'))
    (fun t ht => by
      have : (1 - (t : ℂ) * (-1) * (-z)).im = -(t * z.im) := by simp
      rw [this]
      exact neg_ne_zero.mpr (mul_ne_zero ht.1.ne' hz_im_pos.ne'))
    (fun t ht => by
      have hden_im : (1 - (t : ℂ) * (-1) * (-z)).im ≠ 0 := by
        have : (1 - (t : ℂ) * (-1) * (-z)).im = -(t * z.im) := by simp
        rw [this]
        exact neg_ne_zero.mpr (mul_ne_zero ht.1.ne' hz_im_pos.ne')
      refine div_im_ne_zero (fun h => hden_im (by rw [h, Complex.zero_im])) ?_
      have : ((1 - (-1 : ℂ)) * starRingEnd ℂ (1 - (t : ℂ) * (-1) * (-z))).im = 2 * t * z.im := by
        simp; ring
      rw [this]
      exact ne_of_gt (by have := ht.1; positivity))
    (fun t ht => by
      have hden_im : (1 - (t : ℂ) * (-1) * (-z)).im ≠ 0 := by
        have : (1 - (t : ℂ) * (-1) * (-z)).im = -(t * z.im) := by simp
        rw [this]
        exact neg_ne_zero.mpr (mul_ne_zero ht.1.ne' hz_im_pos.ne')
      refine div_im_ne_zero (fun h => hden_im (by rw [h, Complex.zero_im])) ?_
      have : ((1 - (t : ℂ) * (-z)) * starRingEnd ℂ (1 - (t : ℂ) * (-1) * (-z))).im =
          2 * t * z.im := by
        simp; ring
      rw [this]
      exact ne_of_gt (by have := ht.1; positivity))
  have h1z_ne : 1 - z ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp [hz_im_pos.ne'] at this
  have hmul_c4 : c4 * (1 - z) = 2 := by
    rw [show z = 1 + w - (1 / 3 : ℂ) * u - (1 / 3 : ℂ) * (w * u) from z_eq_wu]
    unfold c4
    linear_combination ((1 / 3 : ℂ) * u - 1) * w_sq +
      ((1 / 3 : ℂ) * w + (1 / 3 : ℂ)) * u_sq
  have hmul_c3 : c3 * (1 - z) = 1 + z := by
    rw [show z = 1 + w - (1 / 3 : ℂ) * u - (1 / 3 : ℂ) * (w * u) from z_eq_wu]
    unfold c3
    linear_combination ((1 / 3 : ℂ) * u - 1) * w_sq +
      ((1 / 3 : ℂ) * w + (1 / 3 : ℂ)) * u_sq
  have heq1 : (1 - (-1 : ℂ)) / (1 - (-1 : ℂ) * (-z)) = c4 := by
    have : 1 - (-1 : ℂ) * (-z) = 1 - z := by ring
    rw [this, div_eq_iff h1z_ne]
    linear_combination -hmul_c4
  have heq2 : 1 - (-1 : ℂ) * (-z) = 1 - z := by ring
  have heq3 : (1 - (-z)) / (1 - (-1 : ℂ) * (-z)) = c3 := by
    rw [heq2, div_eq_iff h1z_ne]
    linear_combination -hmul_c3
  rw [heq1, heq3, heq2, BW_of_im_eq_zero (show (-1 : ℂ).im = 0 by simp), BW_one_sub] at h5
  linarith

lemma rel2_BW : BW (w - 1) + 2 * BW c6 + BW w = 0 := by
  have hw_im_pos : 0 < w.im := by rw [w_im]; positivity
  have h5 := BW_five_term (-1 : ℂ) (w - 1)
    (fun t ht => by
      have : ((t : ℂ) * (w - 1)).im = t * w.im := by simp
      rw [this]
      exact mul_ne_zero ht.1.ne' hw_im_pos.ne')
    (fun t ht => by
      have : (1 - (t : ℂ) * (-1) * (w - 1)).im = t * w.im := by simp
      rw [this]
      exact mul_ne_zero ht.1.ne' hw_im_pos.ne')
    (fun t ht => by
      have hden_im : (1 - (t : ℂ) * (-1) * (w - 1)).im ≠ 0 := by
        have : (1 - (t : ℂ) * (-1) * (w - 1)).im = t * w.im := by simp
        rw [this]
        exact mul_ne_zero ht.1.ne' hw_im_pos.ne'
      refine div_im_ne_zero (fun h => hden_im (by rw [h, Complex.zero_im])) ?_
      have : ((1 - (-1 : ℂ)) * starRingEnd ℂ (1 - (t : ℂ) * (-1) * (w - 1))).im =
          -(2 * t * w.im) := by simp; ring
      rw [this]
      exact neg_ne_zero.mpr (ne_of_gt (by have := ht.1; positivity)))
    (fun t ht => by
      have hden_im : (1 - (t : ℂ) * (-1) * (w - 1)).im ≠ 0 := by
        have : (1 - (t : ℂ) * (-1) * (w - 1)).im = t * w.im := by simp
        rw [this]
        exact mul_ne_zero ht.1.ne' hw_im_pos.ne'
      refine div_im_ne_zero (fun h => hden_im (by rw [h, Complex.zero_im])) ?_
      have : ((1 - (t : ℂ) * (w - 1)) * starRingEnd ℂ (1 - (t : ℂ) * (-1) * (w - 1))).im =
          -(2 * t * w.im) := by simp; ring
      rw [this]
      exact neg_ne_zero.mpr (ne_of_gt (by have := ht.1; positivity)))
  have hw_ne : w ≠ 0 := fun h => hw_im_pos.ne' (by simp [h])
  have hden : 1 - (-1 : ℂ) * (w - 1) = w := by ring
  have hterm3 : (1 - (-1 : ℂ)) / (1 - (-1 : ℂ) * (w - 1)) = starRingEnd ℂ (1 - c6) := by
    rw [hden, div_eq_iff hw_ne]
    unfold c6
    simp only [map_sub, map_one, map_mul, map_ofNat, w_conj]
    linear_combination 2 * w_sq
  have hterm5 : (1 - (w - 1)) / (1 - (-1 : ℂ) * (w - 1)) = c6 := by
    rw [hden, div_eq_iff hw_ne]
    unfold c6
    linear_combination 2 * w_sq
  rw [hterm3, hterm5, hden, BW_of_im_eq_zero (show (-1 : ℂ).im = 0 by simp),
    BW_conj, BW_one_sub] at h5
  linarith

lemma rel3_BW : BW c3 + BW c4 + BW c6 + BW c7 + BW c8 = 0 := by
  have h5_pos : 0 < 5 - Real.sqrt 13 := by linarith [sqrt13_lt]
  have h13_2_pos : 0 < Real.sqrt 13 - 2 := by linarith [sqrt13_gt]
  have hc3y3 : c3 * y3 = 1 - c7 := by
    unfold c3 y3 c7
    linear_combination (-(1 / 6 : ℂ) * u + (1 / 2 : ℂ)) * w_sq +
      (-(1 / 6 : ℂ) * w + (1 / 3 : ℂ)) * u_sq
  have h1c3y3_im : ∀ t : ℝ, (1 - (t : ℂ) * c3 * y3).im =
      -(t * Real.sqrt 3 * (Real.sqrt 13 - 2) / 6) := by
    intro t
    have hmul : (t : ℂ) * c3 * y3 = (t : ℂ) * (1 - c7) := by rw [← hc3y3]; ring
    rw [hmul]
    simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, c7_im]
    ring
  have h5 := BW_five_term c3 y3
    (fun t ht => by
      have : ((t : ℂ) * y3).im = t * (Real.sqrt 3 * (5 - Real.sqrt 13) / 24) := by
        simp [y3_im]
      rw [this]
      exact ne_of_gt (by have := ht.1; have := sqrt3_pos; positivity))
    (fun t ht => by
      rw [h1c3y3_im t]
      exact neg_ne_zero.mpr (ne_of_gt (by have := ht.1; have := sqrt3_pos; positivity)))
    (fun t ht => by
      have hden_ne : 1 - (t : ℂ) * c3 * y3 ≠ 0 := fun h => by
        have h0 := congrArg Complex.im h
        rw [h1c3y3_im t, Complex.zero_im] at h0
        have hpos : 0 < t * Real.sqrt 3 * (Real.sqrt 13 - 2) / 6 := by
          have := ht.1; have := sqrt3_pos; positivity
        linarith
      refine div_im_ne_zero hden_ne ?_
      have hmul : (t : ℂ) * c3 * y3 = (t : ℂ) * (1 - c7) := by rw [← hc3y3]; ring
      rw [hmul]
      have him : ((1 - c3) * starRingEnd ℂ (1 - (t : ℂ) * (1 - c7))).im =
          -(Real.sqrt 3 * ((7 - 2 * Real.sqrt 13) * t + 3) / 6) := by
        simp only [Complex.mul_im, Complex.sub_im, Complex.sub_re, Complex.one_re, Complex.one_im,
          Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          c3_re, c3_im, c7_re, c7_im]
        linear_combination (-Real.sqrt 3 * t / 12) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)
      rw [him]
      have hpos : 0 < (7 - 2 * Real.sqrt 13) * t + 3 := by
        nlinarith [ht.1, ht.2, sqrt13_lt]
      exact neg_ne_zero.mpr (ne_of_gt (by have := sqrt3_pos; positivity)))
    (fun t ht => by
      have hden_ne : 1 - (t : ℂ) * c3 * y3 ≠ 0 := fun h => by
        have h0 := congrArg Complex.im h
        rw [h1c3y3_im t, Complex.zero_im] at h0
        have hpos : 0 < t * Real.sqrt 3 * (Real.sqrt 13 - 2) / 6 := by
          have := ht.1; have := sqrt3_pos; positivity
        linarith
      refine div_im_ne_zero hden_ne ?_
      have hmul : (t : ℂ) * c3 * y3 = (t : ℂ) * (1 - c7) := by rw [← hc3y3]; ring
      rw [hmul]
      have him : ((1 - (t : ℂ) * y3) * starRingEnd ℂ (1 - (t : ℂ) * (1 - c7))).im =
          t * Real.sqrt 3 * ((5 * Real.sqrt 13 - 13) - (5 - Real.sqrt 13) * t) / 24 := by
        simp only [Complex.mul_im, Complex.sub_im, Complex.sub_re, Complex.one_re, Complex.one_im,
          Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          y3_re, y3_im, c7_re, c7_im]
        linear_combination (-Real.sqrt 3 * t ^ 2 / 48) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)
      rw [him]
      have hpos : 0 < (5 * Real.sqrt 13 - 13) - (5 - Real.sqrt 13) * t := by
        nlinarith [ht.1, ht.2, sqrt13_gt, sqrt13_lt]
      exact ne_of_gt (by have := ht.1; have := sqrt3_pos; positivity))
  have hc7_ne : c7 ≠ 0 := fun h => by
    have h0 := congrArg Complex.im h
    rw [c7_im, Complex.zero_im] at h0
    have hpos : 0 < Real.sqrt 3 * (Real.sqrt 13 - 2) / 6 := by
      have := sqrt3_pos; positivity
    linarith
  have hy3_eq : y3 = starRingEnd ℂ c4⁻¹ := by
    rw [map_inv₀]
    apply eq_inv_of_mul_eq_one_left
    unfold y3 c4
    rw [map_add, w_conj, u_conj]
    linear_combination ((1 / 6 : ℂ) * u - (1 / 2 : ℂ)) * w_sq +
      (-(1 / 6 : ℂ) * w + (1 / 3 : ℂ)) * u_sq
  have h1c3y3 : 1 - c3 * y3 = c7 := by rw [hc3y3]; ring
  have hterm3 : (1 - c3) / (1 - c3 * y3) = c6 := by
    rw [h1c3y3, div_eq_iff hc7_ne]
    unfold c3 c6 c7
    linear_combination (2 - (4 / 3 : ℂ) * u) * w_sq
  have hterm5 : (1 - y3) / (1 - c3 * y3) = c8 := by
    rw [h1c3y3, div_eq_iff hc7_ne]
    unfold y3 c7 c8
    linear_combination ((1 / 3 : ℂ) * u ^ 2 - (5 / 6 : ℂ) * u + (1 / 2 : ℂ)) * w_sq +
      ((1 / 6 : ℂ) * w - (1 / 3 : ℂ)) * u_sq
  rw [hterm3, hterm5, h1c3y3, hy3_eq, BW_conj, BW_inv] at h5
  linarith

lemma rel4_BW : -3 * BW (w - 1) + 2 * BW w = 0 := by
  have hw_im_pos : 0 < w.im := by rw [w_im]; positivity
  have h5 := BW_five_term (-w) (-w)
    (fun t ht => by
      have : ((t : ℂ) * (-w)).im = -(t * w.im) := by simp
      rw [this]
      exact neg_ne_zero.mpr (mul_ne_zero ht.1.ne' hw_im_pos.ne'))
    (fun t ht => by
      have hsq : (-w) * (-w) = w - 1 := by linear_combination w_sq
      have : (1 - (t : ℂ) * (-w) * (-w)).im = -(t * w.im) := by
        rw [mul_assoc, hsq]; simp
      rw [this]
      exact neg_ne_zero.mpr (mul_ne_zero ht.1.ne' hw_im_pos.ne'))
    (fun t ht => by
      have hsq : (-w) * (-w) = w - 1 := by linear_combination w_sq
      have hden_ne : 1 - (t : ℂ) * (-w) * (-w) ≠ 0 := fun h => by
        have h0 := congrArg Complex.im h
        rw [mul_assoc, hsq] at h0
        have him : (1 - (t : ℂ) * (w - 1)).im = -(t * w.im) := by simp
        rw [him, Complex.zero_im] at h0
        exact neg_ne_zero.mpr (mul_ne_zero ht.1.ne' hw_im_pos.ne') h0
      refine div_im_ne_zero hden_ne ?_
      rw [mul_assoc, hsq]
      have : ((1 - (-w)) * starRingEnd ℂ (1 - (t : ℂ) * (w - 1))).im =
          Real.sqrt 3 * (2 * t + 1) / 2 := by
        simp [w_re, w_im]
        ring
      rw [this]
      exact ne_of_gt (by have := ht.1; have := sqrt3_pos; positivity))
    (fun t ht => by
      have hsq : (-w) * (-w) = w - 1 := by linear_combination w_sq
      have hden_ne : 1 - (t : ℂ) * (-w) * (-w) ≠ 0 := fun h => by
        have h0 := congrArg Complex.im h
        rw [mul_assoc, hsq] at h0
        have him : (1 - (t : ℂ) * (w - 1)).im = -(t * w.im) := by simp
        rw [him, Complex.zero_im] at h0
        exact neg_ne_zero.mpr (mul_ne_zero ht.1.ne' hw_im_pos.ne') h0
      refine div_im_ne_zero hden_ne ?_
      rw [mul_assoc, hsq]
      have : ((1 - (t : ℂ) * (-w)) * starRingEnd ℂ (1 - (t : ℂ) * (w - 1))).im =
          Real.sqrt 3 * t * (t + 2) / 2 := by
        simp [w_re, w_im]
        ring
      rw [this]
      exact ne_of_gt (by have := ht.1; have := sqrt3_pos; positivity))
  have h1wm1_ne : 1 - (w - 1) ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp [hw_im_pos.ne'] at this
  have hnegw : -w = (w - 1)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    linear_combination -w_sq
  have hden : 1 - (-w) * (-w) = 1 - (w - 1) := by
    linear_combination -w_sq
  have hterm3 : (1 - (-w)) / (1 - (-w) * (-w)) = w := by
    rw [hden, div_eq_iff h1wm1_ne]
    linear_combination w_sq
  rw [hterm3, hden, hnegw] at h5
  simp only [BW_inv, BW_one_sub] at h5
  linarith

lemma rel5_BW : -2 * BW OMA.S_mo_512892.z + BW w + BW c8 + BW c7 = 0 := by
  set z := OMA.S_mo_512892.z
  have hw_im_pos : 0 < w.im := by rw [w_im]; positivity
  have h5_pos : 0 < 5 - Real.sqrt 13 := by linarith [sqrt13_lt]
  have h13_2_pos : 0 < Real.sqrt 13 - 2 := by linarith [sqrt13_gt]
  have h1zw : (1 - z) * w = 1 - c7 := by
    rw [show z = 1 + w - (1 / 3 : ℂ) * u - (1 / 3 : ℂ) * (w * u) from z_eq_wu]
    unfold c7
    linear_combination ((1 / 3 : ℂ) * u - 1) * w_sq
  have hden_im : ∀ t : ℝ, (1 - (t : ℂ) * (1 - z) * w).im =
      -(t * Real.sqrt 3 * (Real.sqrt 13 - 2) / 6) := by
    intro t
    have hmul : (t : ℂ) * (1 - z) * w = (t : ℂ) * (1 - c7) := by rw [← h1zw]; ring
    rw [hmul]
    simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, c7_im]
    ring
  have h5 := BW_five_term (1 - z) w
    (fun t ht => by
      have : ((t : ℂ) * w).im = t * w.im := by simp
      rw [this]
      exact mul_ne_zero ht.1.ne' hw_im_pos.ne')
    (fun t ht => by
      rw [hden_im t]
      exact neg_ne_zero.mpr (ne_of_gt (by have := ht.1; have := sqrt3_pos; positivity)))
    (fun t ht => by
      have hden_ne : 1 - (t : ℂ) * (1 - z) * w ≠ 0 := fun h => by
        have h0 := congrArg Complex.im h
        rw [hden_im t, Complex.zero_im] at h0
        have hpos : 0 < t * Real.sqrt 3 * (Real.sqrt 13 - 2) / 6 := by
          have := ht.1; have := sqrt3_pos; positivity
        linarith
      refine div_im_ne_zero hden_ne ?_
      have hmul : (t : ℂ) * (1 - z) * w = (t : ℂ) * (1 - c7) := by rw [← h1zw]; ring
      rw [hmul, show 1 - (1 - z) = z by ring]
      have him : (z * starRingEnd ℂ (1 - (t : ℂ) * (1 - c7))).im =
          Real.sqrt 3 * ((5 - Real.sqrt 13) + (4 * Real.sqrt 13 - 14) * t) / 12 := by
        simp only [Complex.mul_im, Complex.sub_im, Complex.sub_re, Complex.one_re, Complex.one_im,
          Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          show z.re = (5 - Real.sqrt 13) / 4 from z_re,
          show z.im = Real.sqrt 3 * (5 - Real.sqrt 13) / 12 from z_im, c7_re, c7_im]
        linear_combination (-Real.sqrt 3 * t / 24) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)
      rw [him]
      have hpos : 0 < (5 - Real.sqrt 13) + (4 * Real.sqrt 13 - 14) * t := by
        nlinarith [ht.1, sqrt13_gt, sqrt13_lt]
      exact ne_of_gt (by have := sqrt3_pos; positivity))
    (fun t ht => by
      have hden_ne : 1 - (t : ℂ) * (1 - z) * w ≠ 0 := fun h => by
        have h0 := congrArg Complex.im h
        rw [hden_im t, Complex.zero_im] at h0
        have hpos : 0 < t * Real.sqrt 3 * (Real.sqrt 13 - 2) / 6 := by
          have := ht.1; have := sqrt3_pos; positivity
        linarith
      refine div_im_ne_zero hden_ne ?_
      have hmul : (t : ℂ) * (1 - z) * w = (t : ℂ) * (1 - c7) := by rw [← h1zw]; ring
      rw [hmul]
      have him : ((1 - (t : ℂ) * w) * starRingEnd ℂ (1 - (t : ℂ) * (1 - c7))).im =
          -(t * Real.sqrt 3 * (5 - Real.sqrt 13) * (2 - t) / 12) := by
        simp only [Complex.mul_im, Complex.sub_im, Complex.sub_re, Complex.one_re, Complex.one_im,
          Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          w_re, w_im, c7_re, c7_im]
        ring
      rw [him]
      have h2t : 0 < 2 - t := by linarith [ht.2]
      exact neg_ne_zero.mpr (ne_of_gt (by have := ht.1; have := sqrt3_pos; positivity)))
  have hc7_ne : c7 ≠ 0 := fun h => by
    have h0 := congrArg Complex.im h
    rw [c7_im, Complex.zero_im] at h0
    have hpos : 0 < Real.sqrt 3 * (Real.sqrt 13 - 2) / 6 := by
      have := sqrt3_pos; positivity
    linarith
  have h1z_ne : 1 - z ≠ 0 := fun h => by
    have h0 := congrArg Complex.im h
    simp at h0
    exact z_im_ne_zero h0
  have hden : 1 - (1 - z) * w = c7 := by rw [h1zw]; ring
  have hterm3 : (1 - (1 - z)) / (1 - (1 - z) * w) = starRingEnd ℂ (1 - c8) := by
    rw [hden, div_eq_iff hc7_ne]
    rw [show 1 - (1 - z) = z by ring,
      show z = 1 + w - (1 / 3 : ℂ) * u - (1 / 3 : ℂ) * (w * u) from z_eq_wu]
    unfold c7 c8
    rw [one_div_two_coe]
    simp only [map_sub, map_add, map_one, map_mul, Complex.conj_ofReal, w_conj, u_conj]
    rw [← one_div_two_coe]
    linear_combination ((1 / 3 : ℂ) * u ^ 2 - (5 / 6 : ℂ) * u + (1 / 2 : ℂ)) * w_sq +
      (-(1 / 6 : ℂ) * w - (1 / 6 : ℂ)) * u_sq
  have hterm5 : (1 - w) / (1 - (1 - z) * w) = starRingEnd ℂ (1 - z)⁻¹ := by
    rw [hden, map_inv₀, div_eq_iff hc7_ne]
    have hmul : starRingEnd ℂ (1 - z) * (1 - w) = c7 := by
      rw [show z = 1 + w - (1 / 3 : ℂ) * u - (1 / 3 : ℂ) * (w * u) from z_eq_wu]
      unfold c7
      rw [one_div_three_coe]
      simp only [map_sub, map_add, map_one, map_mul, Complex.conj_ofReal, w_conj, u_conj]
      rw [← one_div_three_coe]
      linear_combination ((1 / 3 : ℂ) * u - 1) * w_sq
    have hne : starRingEnd ℂ (1 - z) ≠ 0 := (map_ne_zero _).mpr h1z_ne
    rw [← hmul, inv_mul_cancel_left₀ hne]
  rw [hterm3, hterm5, hden] at h5
  simp only [BW_conj, BW_inv, BW_one_sub] at h5
  linarith

end OMA.P_mo_512892

theorem OMA.solution : type_of% @OMA.S_mo_512892.main := by
  have hz : OMA.P_mo_512892.BW OMA.S_mo_512892.z = OMA.S_mo_512892.D OMA.S_mo_512892.z :=
    OMA.P_mo_512892.BW_eq_D_of_norm_lt_one OMA.P_mo_512892.norm_z_lt_one OMA.P_mo_512892.z_im_ne_zero
  have hnz : OMA.P_mo_512892.BW (-OMA.S_mo_512892.z) = OMA.S_mo_512892.D (-OMA.S_mo_512892.z) :=
    OMA.P_mo_512892.BW_eq_D_of_norm_lt_one (by simpa using OMA.P_mo_512892.norm_z_lt_one)
      (by simp [OMA.P_mo_512892.z_im_ne_zero])
  have hw : OMA.P_mo_512892.BW OMA.S_mo_512892.ω = OMA.S_mo_512892.D OMA.S_mo_512892.ω :=
    OMA.P_mo_512892.BW_eq_D_of_norm_eq_one OMA.P_mo_512892.norm_w_eq_one
      (by rw [OMA.P_mo_512892.w_im]; positivity)
  have h1 := OMA.P_mo_512892.rel1_BW
  have h2 := OMA.P_mo_512892.rel2_BW
  have h3 := OMA.P_mo_512892.rel3_BW
  have h4 := OMA.P_mo_512892.rel4_BW
  have h5 := OMA.P_mo_512892.rel5_BW
  linarith
