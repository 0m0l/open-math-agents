import OMAStatements.S_mo_418204
import Mathlib

/-! mo-418204: for independent `V`, `Z` with `Z` standard normal and `a > 0`, the conditional
probabilities of `a V ≤ Z` and `Z ≤ a V` given `V + Z` agree a.s. iff `V` is normal with variance `1/a`. -/

namespace OMA.P_mo_418204

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

noncomputable def sgn (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1
noncomputable def gk (c t : ℝ) : ℝ := sgn t * exp (-(c * t ^ 2))
noncomputable def qk (c t : ℝ) : ℝ := c * |t| * exp (-(c * t ^ 2))
/-- continuous primitive of `qk c` -/
noncomputable def Φ (c w : ℝ) : ℝ := (exp (-(c * (min w 0) ^ 2)) - exp (-(c * (max w 0) ^ 2))) / 2
noncomputable def wt (a : ℝ≥0) (v : ℝ) : ℝ≥0 := Real.toNNReal (exp ((a : ℝ) * v ^ 2 / 2))
noncomputable def tilt (a : ℝ≥0) (ν : Measure ℝ) : Measure ℝ := ν.withDensity (fun v => (wt a v : ℝ≥0∞))
noncomputable def hd (c : ℝ) (μ : Measure ℝ) (x : ℝ) : ℝ≥0∞ := ∫⁻ v, ENNReal.ofReal (qk c (x - v)) ∂μ

/-! ## signed kernel increment -/

lemma continuous_Φ (c : ℝ) : Continuous (Φ c) := by unfold Φ; fun_prop
lemma continuous_qk (c : ℝ) : Continuous (qk c) := by unfold qk; fun_prop
lemma qk_nonneg {c : ℝ} (hc : 0 < c) (t : ℝ) : 0 ≤ qk c t := by unfold qk; positivity

lemma hasDerivAt_Φ {c : ℝ} (w : ℝ) (hw : w ≠ 0) : HasDerivAt (Φ c) (qk c w) w := by
  have h1 : HasDerivAt (fun y : ℝ => -(c * y ^ 2)) (-(c * (2 * w))) w := by
    exact (((hasDerivAt_pow 2 w).const_mul c).neg).congr_deriv (by norm_num)
  have h2 := h1.exp
  rcases lt_or_gt_of_ne hw with hw | hw
  · have h3 := (h2.sub (hasDerivAt_const w (1 : ℝ))).div_const 2
    refine (h3.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [gt_mem_nhds hw] with y hy
      simp [Φ, min_eq_left hy.le, max_eq_right hy.le]
    · simp only [qk, abs_of_neg hw]; ring
  · have h3 := ((hasDerivAt_const w (1 : ℝ)).sub h2).div_const 2
    refine (h3.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds hw] with y hy
      simp [Φ, min_eq_right hy.le, max_eq_left hy.le]
    · simp only [qk, abs_of_pos hw]; ring

lemma Φ_eq (c w : ℝ) : Φ c w = (sgn w - gk c w) / 2 := by
  unfold Φ gk sgn
  split_ifs with h
  · rw [min_eq_right h, max_eq_left h]; norm_num
  · rw [min_eq_left (not_le.1 h).le, max_eq_right (not_le.1 h).le]; norm_num <;> ring

lemma signed_kernel_increment {c : ℝ} {s t : ℝ} (hst : s ≤ t) (v : ℝ) :
    ∫ u in s..t, qk c (u - v) = (Ioc s t).indicator 1 v - (gk c (t - v) - gk c (s - v)) / 2 := by
  have hΦ : ∫ u in s..t, qk c (u - v) = Φ c (t - v) - Φ c (s - v) := by
    refine integral_eq_of_hasDerivAt_off_countable_of_le (fun u => Φ c (u - v))
      (fun u => qk c (u - v)) hst (countable_singleton v) ?_ ?_ ?_
    · exact ((continuous_Φ c).comp (continuous_id.sub continuous_const)).continuousOn
    · intro u hu
      have : u - v ≠ 0 := sub_ne_zero.2 (fun h => hu.2 h)
      exact (hasDerivAt_Φ (u - v) this).comp_sub_const u v
    · exact ((continuous_qk c).comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
  rw [hΦ, Φ_eq, Φ_eq]
  rcases le_or_gt v s with h1 | h1
  · have h2 : v ≤ t := h1.trans hst
    simp [indicator, sgn, sub_nonneg, h1, h2, not_lt.2 h1] <;> ring
  · rcases le_or_gt v t with h2 | h2
    · simp [indicator, sgn, sub_nonneg, h1, h2, not_le.2 h1] <;> ring
    · simp [indicator, sgn, sub_nonneg, not_le.2 h2, not_le.2 h1] <;> ring

/-! ## integrability against the tilted measure -/

lemma measurable_sgn : Measurable sgn := by
  unfold sgn; exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    measurable_const measurable_const

lemma measurable_gk (c : ℝ) : Measurable (gk c) := by
  unfold gk; exact measurable_sgn.mul (by fun_prop)

lemma abs_sgn (t : ℝ) : |sgn t| = 1 := by unfold sgn; split_ifs <;> simp

lemma measurable_wt (a : ℝ≥0) : Measurable (wt a) := by unfold wt; fun_prop

instance (a : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν] : SFinite (tilt a ν) := by
  unfold tilt; infer_instance

lemma tilt_Ioc_ne_top (a : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν] (s t : ℝ) :
    tilt a ν (Ioc s t) ≠ ∞ := by
  rw [tilt, withDensity_apply _ measurableSet_Ioc]
  refine ne_top_of_le_ne_top (b := ∫⁻ _ in Ioc s t, ENNReal.ofReal (exp ((a : ℝ) * (s ^ 2 + t ^ 2) / 2)) ∂ν)
    ?_ ?_
  · rw [setLIntegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  · refine setLIntegral_mono measurable_const ?_
    intro v hv
    simp only [wt, ENNReal.ofReal]
    refine ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal (exp_le_exp.2 ?_))
    have hv2 : v ^ 2 ≤ s ^ 2 + t ^ 2 := by
      rcases le_or_gt 0 v with h | h
      · nlinarith [hv.2, sq_nonneg s]
      · nlinarith [hv.1, sq_nonneg t]
    have : (0 : ℝ) ≤ a := a.2
    have := mul_le_mul_of_nonneg_left hv2 this
    linarith

lemma integrable_gk (a : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    Integrable (fun v => gk ((1 + a) / 2) (x - v)) (tilt a ν) := by
  rw [tilt, integrable_withDensity_iff_integrable_smul (measurable_wt a)]
  refine Integrable.mono' (integrable_const (exp ((a : ℝ) * (1 + a) * x ^ 2 / 2))) ?_ ?_
  · exact ((measurable_wt a).coe_nnreal_real.smul
      ((measurable_gk _).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  · refine Eventually.of_forall (fun v => ?_)
    simp only [NNReal.smul_def, smul_eq_mul, norm_mul, Real.norm_eq_abs, gk, abs_mul, abs_sgn,
      wt, Real.coe_toNNReal _ (exp_pos _).le, abs_of_pos (exp_pos _), one_mul, ← exp_add]
    refine exp_le_exp.2 ?_
    have ha : (0 : ℝ) ≤ a := a.2
    nlinarith [sq_nonneg (v - (1 + a) * x)]

/-! ## pivotal leaf -/

lemma tilted_measure_has_density (a : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h0 : ∀ x, ∫ v, gk ((1 + a) / 2) (x - v) ∂(tilt a ν) = 0) :
    tilt a ν = volume.withDensity (hd ((1 + a) / 2) (tilt a ν)) := by
  set c : ℝ := (1 + a) / 2 with hc_def
  have hc : 0 < c := by positivity
  set μ := tilt a ν with hμ_def
  refine Measure.ext_of_Ioc' μ _ (fun s t _ => tilt_Ioc_ne_top a ν s t) ?_
  intro s t hst
  rw [withDensity_apply _ measurableSet_Ioc]
  have hswap : ∫⁻ u in Ioc s t, hd c μ u
      = ∫⁻ v, (∫⁻ u in Ioc s t, ENNReal.ofReal (qk c (u - v))) ∂μ := by
    unfold hd
    exact lintegral_lintegral_swap (μ := (volume : Measure ℝ).restrict (Ioc s t)) (ν := μ)
      (f := fun u v => ENNReal.ofReal (qk c (u - v)))
      ((continuous_qk c).comp (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal.aemeasurable
  set F : ℝ → ℝ := fun v => (Ioc s t).indicator 1 v - (gk c (t - v) - gk c (s - v)) / 2 with hF
  have hinner : ∀ v, ∫⁻ u in Ioc s t, ENNReal.ofReal (qk c (u - v)) = ENNReal.ofReal (F v) := by
    intro v
    have hint : IntegrableOn (fun u => qk c (u - v)) (Ioc s t) :=
      (((continuous_qk c).comp (continuous_id.sub continuous_const)).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall (fun u => qk_nonneg hc _)), ← intervalIntegral.integral_of_le hst.le,
      signed_kernel_increment hst.le]
  have hFnn : ∀ v, 0 ≤ F v := by
    intro v
    rw [hF]; dsimp only
    rw [← signed_kernel_increment hst.le]
    exact intervalIntegral.integral_nonneg hst.le (fun u _ => qk_nonneg hc _)
  have hind : Integrable ((Ioc s t).indicator (1 : ℝ → ℝ)) μ :=
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (tilt_Ioc_ne_top a ν s t))
  have hgt := integrable_gk a ν t
  have hgs := integrable_gk a ν s
  have hFint : Integrable F μ := hind.sub ((hgt.sub hgs).div_const 2)
  have hFval : ∫ v, F v ∂μ = μ.real (Ioc s t) := by
    have e : ∫ v, F v ∂μ = ∫ v, (Ioc s t).indicator 1 v ∂μ
        - (∫ v, gk c (t - v) ∂μ - ∫ v, gk c (s - v) ∂μ) / 2 := by
      calc ∫ v, F v ∂μ
          = ∫ v, ((Ioc s t).indicator 1 v - (gk c (t - v) - gk c (s - v)) / 2) ∂μ := rfl
        _ = ∫ v, (Ioc s t).indicator 1 v ∂μ - ∫ v, (gk c (t - v) - gk c (s - v)) / 2 ∂μ :=
            integral_sub hind ((hgt.sub hgs).div_const 2)
        _ = ∫ v, (Ioc s t).indicator 1 v ∂μ - (∫ v, (gk c (t - v) - gk c (s - v)) ∂μ) / 2 := by
            rw [integral_div]
        _ = _ := by rw [integral_sub hgt hgs]
    rw [e, h0 t, h0 s, integral_indicator_one measurableSet_Ioc]
    simp
  rw [hswap]
  calc μ (Ioc s t) = ENNReal.ofReal (μ.real (Ioc s t)) :=
        (ENNReal.ofReal_toReal (tilt_Ioc_ne_top a ν s t)).symm
    _ = ENNReal.ofReal (∫ v, F v ∂μ) := by rw [hFval]
    _ = ∫⁻ v, ENNReal.ofReal (F v) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hFint (Eventually.of_forall hFnn)
    _ = _ := lintegral_congr (fun v => (hinner v).symm)

/-! ## fixed point and cutoff -/

lemma measurable_hd (c : ℝ) (μ : Measure ℝ) [SFinite μ] : Measurable (hd c μ) :=
  Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ => ENNReal.ofReal (qk c (p.1 - p.2)))
    ((continuous_qk c).comp (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal

lemma q_tilt_bound (a : ℝ≥0) (x v : ℝ) :
    qk ((1 + a) / 2) (x - v) * exp (a * v ^ 2 / 2) ≤ (1 + a) / 2 * exp ((1 + 2 * a) * a * x ^ 2 / 2) := by
  have ha : (0 : ℝ) ≤ a := a.2
  have e1 : |x - v| ≤ exp ((x - v) ^ 2 / 4) := by
    have := add_one_le_exp ((x - v) ^ 2 / 4)
    nlinarith [sq_abs (x - v), sq_nonneg (|x - v| - 2)]
  have e2 : -((1 + a) / 2 * (x - v) ^ 2) + a * v ^ 2 / 2
      ≤ -((x - v) ^ 2 / 4) + (1 + 2 * a) * a * x ^ 2 / 2 := by
    nlinarith [sq_nonneg (v - (1 + 2 * a) * x)]
  unfold qk
  calc (1 + a) / 2 * |x - v| * exp (-((1 + a) / 2 * (x - v) ^ 2)) * exp (a * v ^ 2 / 2)
      = (1 + a) / 2 * (|x - v| * exp (-((1 + a) / 2 * (x - v) ^ 2) + a * v ^ 2 / 2)) := by
        rw [exp_add]; ring
    _ ≤ (1 + a) / 2 * (exp ((x - v) ^ 2 / 4) * exp (-((x - v) ^ 2 / 4) + (1 + 2 * a) * a * x ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul e1 (exp_le_exp.2 e2) (exp_pos _).le (exp_pos _).le)
          (by positivity)
    _ = _ := by
        rw [← exp_add, show (x - v) ^ 2 / 4 + (-((x - v) ^ 2 / 4) + (1 + 2 * a) * a * x ^ 2 / 2)
          = (1 + 2 * a) * a * x ^ 2 / 2 by ring]

lemma hd_lt_top (a : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    hd ((1 + a) / 2) (tilt a ν) x < ∞ := by
  have hm : Measurable fun v => ENNReal.ofReal (qk ((1 + a) / 2) (x - v)) :=
    ((continuous_qk _).comp (continuous_const.sub continuous_id)).measurable.ennreal_ofReal
  rw [hd, tilt, lintegral_withDensity_eq_lintegral_mul _ (measurable_wt a).coe_nnreal_ennreal hm]
  calc _ ≤ ∫⁻ _, ENNReal.ofReal ((1 + a) / 2 * exp ((1 + 2 * a) * a * x ^ 2 / 2)) ∂ν := by
        refine lintegral_mono (fun v => ?_)
        simp only [Pi.mul_apply]
        show ENNReal.ofReal (exp _) * ENNReal.ofReal _ ≤ _
        rw [← ENNReal.ofReal_mul (exp_pos _).le]
        exact ENNReal.ofReal_le_ofReal (by rw [mul_comm]; exact q_tilt_bound a x v)
    _ < ∞ := by simp

lemma fixed_point {c : ℝ} (μ : Measure ℝ) (H : ℝ → ℝ≥0∞) (hH : Measurable H)
    (hμ : μ = volume.withDensity H) (x : ℝ) :
    hd c μ x = ∫⁻ v, ENNReal.ofReal (qk c (x - v)) * H v := by
  have hm : Measurable fun v => ENNReal.ofReal (qk c (x - v)) :=
    ((continuous_qk c).comp (continuous_const.sub continuous_id)).measurable.ennreal_ofReal
  rw [hd, hμ, lintegral_withDensity_eq_lintegral_mul _ hH hm]
  congr 1; ext v; simp [mul_comm]

noncomputable def wR (R x : ℝ) : ℝ := exp (-(R⁻¹ ^ 2) * x ^ 2)
noncomputable def Kop (c : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ v, qk c (x - v) * f v
noncomputable def Fr (t : ℝ) : ℝ := t / (1 + t)

lemma qk_abs (c t : ℝ) : qk c t = (fun s => c * (s * exp (-c * s ^ 2))) |t| := by
  simp only [qk, sq_abs]; ring_nf

lemma integrable_qk {c : ℝ} (hc : 0 < c) : Integrable (qk c) := by
  have := (integrable_mul_exp_neg_mul_sq hc).const_mul c
  refine this.norm.congr (Eventually.of_forall (fun t => ?_))
  simp only [qk, norm_mul, Real.norm_eq_abs, abs_of_pos hc, abs_of_pos (exp_pos _), neg_mul]
  ring

lemma integrable_qk_shift {c : ℝ} (hc : 0 < c) (x : ℝ) : Integrable (fun v => qk c (x - v)) :=
  (integrable_qk hc).comp_sub_left x

lemma integral_Ioi_mul_exp {b : ℝ} (hb : 0 < b) :
    ∫ r in Ioi (0 : ℝ), r * exp (-b * r ^ 2) = (2 * b)⁻¹ := by
  have h1 := integral_mul_cexp_neg_mul_sq (b := (b : ℂ)) (by simpa using hb)
  have h2 : ∫ r in Ioi (0 : ℝ), ((r * exp (-b * r ^ 2) : ℝ) : ℂ) = (2 * (b : ℂ))⁻¹ := by
    rw [← h1]
    refine setIntegral_congr_fun measurableSet_Ioi (fun r _ => ?_)
    push_cast; ring
  have h3 := (integral_ofReal (𝕜 := ℂ) (μ := (volume : Measure ℝ).restrict (Ioi 0))
    (f := fun r => r * exp (-b * r ^ 2))).symm.trans h2
  have h4 : ((∫ r in Ioi (0 : ℝ), r * exp (-b * r ^ 2) : ℝ) : ℂ) = (2 * (b : ℂ))⁻¹ := h3
  have h5 : ((∫ r in Ioi (0 : ℝ), r * exp (-b * r ^ 2) : ℝ) : ℂ) = (((2 * b)⁻¹ : ℝ) : ℂ) := by
    rw [h4]; push_cast; ring
  exact_mod_cast h5

lemma integral_qk {c : ℝ} (hc : 0 < c) : ∫ v, qk c v = 1 := by
  have e := integral_comp_abs (f := fun s => c * (s * exp (-c * s ^ 2)))
  have e2 : ∫ v, qk c v = ∫ v, c * (|v| * exp (-c * |v| ^ 2)) := by
    congr 1; ext v; simp only [qk, sq_abs]; ring
  rw [e2, e, integral_const_mul, integral_Ioi_mul_exp hc]
  field_simp

lemma integral_qk_shift {c : ℝ} (hc : 0 < c) (x : ℝ) : ∫ v, qk c (x - v) = 1 := by
  rw [integral_sub_left_eq_self (qk c) volume x]
  exact integral_qk hc

lemma integrable_qk_mul {c : ℝ} (hc : 0 < c) (x : ℝ) (u : ℝ → ℝ) (hu : Measurable u) (B : ℝ)
    (hB : ∀ v, |u v| ≤ B) : Integrable (fun v => qk c (x - v) * u v) :=
  (integrable_qk_shift hc x).mul_bdd hu.aestronglyMeasurable
    (Eventually.of_forall (fun v => by rw [Real.norm_eq_abs]; exact hB v))

lemma gap_identity {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Fr s + (t - s) / (1 + s) ^ 2 - Fr t = (t - s) ^ 2 / ((1 + s) ^ 2 * (1 + t)) := by
  unfold Fr
  field_simp
  ring


lemma integrable_wR {R : ℝ} (hR : 0 < R) : Integrable (wR R) :=
  integrable_exp_neg_mul_sq (by positivity)

lemma integral_wR {R : ℝ} (hR : 0 < R) : ∫ x, wR R x = √π * R := by
  simp only [wR]
  rw [integral_gaussian, inv_pow, div_inv_eq_mul, Real.sqrt_mul pi_pos.le, Real.sqrt_sq hR.le]

lemma wR_mono {R : ℝ} (hR : 1 ≤ R) (x : ℝ) : wR 1 x ≤ wR R x := by
  simp only [wR]
  refine exp_le_exp.2 ?_
  have h1 : R⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hR)
  nlinarith [sq_nonneg x]

lemma wR_pos (R x : ℝ) : 0 < wR R x := exp_pos _
lemma continuous_wR (R : ℝ) : Continuous (wR R) := by unfold wR; fun_prop
lemma wR_le_one (R x : ℝ) : wR R x ≤ 1 := by
  unfold wR; rw [exp_le_one_iff]
  have := sq_nonneg R⁻¹; have := sq_nonneg x; nlinarith
lemma abs_qk {c : ℝ} (hc : 0 < c) (t : ℝ) : |qk c t| = qk c t := abs_of_nonneg (qk_nonneg hc t)
lemma qk_sub_comm (c x v : ℝ) : qk c (v - x) = qk c (x - v) := by
  unfold qk; rw [abs_sub_comm, show (v - x) ^ 2 = (x - v) ^ 2 by ring]

lemma Kop_wR_ge {c : ℝ} (hc : 0 < c) {R : ℝ} (hR : 0 < R) (v : ℝ) :
    c / (c + R⁻¹ ^ 2) * wR R v ≤ Kop c (wR R) v := by
  have hb : 0 < R⁻¹ ^ 2 := by positivity
  have hsh : Kop c (wR R) v = ∫ z, qk c z * wR R (v - z) := by
    have := integral_sub_left_eq_self (fun z => qk c z * wR R (v - z)) (volume : Measure ℝ) v
    simp only [sub_sub_cancel] at this
    rw [Kop]; exact this
  have hrefl : ∫ z, qk c z * wR R (v - z) = ∫ z, qk c z * wR R (v + z) := by
    have := integral_neg_eq_self (fun z => qk c z * wR R (v - z)) (volume : Measure ℝ)
    rw [← this]; congr 1; ext z
    rw [show qk c (-z) = qk c z by simp [qk], sub_neg_eq_add]
  have hbound1 : ∀ w : ℝ → ℝ, Continuous w → (∀ z, |w z| ≤ 1) →
      Integrable (fun z => qk c z * w z) := fun w hw hw1 =>
    (integrable_qk hc).mul_bdd hw.measurable.aestronglyMeasurable
      (Eventually.of_forall (fun z => by rw [Real.norm_eq_abs]; exact hw1 z))
  have habs : ∀ y, |wR R y| ≤ 1 := fun y => by
    rw [abs_of_pos (wR_pos R y)]; exact wR_le_one R y
  have I1 : Integrable (fun z => qk c z * wR R (v - z)) :=
    hbound1 _ ((continuous_wR R).comp (continuous_const.sub continuous_id)) (fun z => habs _)
  have I2 : Integrable (fun z => qk c z * wR R (v + z)) :=
    hbound1 _ ((continuous_wR R).comp (continuous_const.add continuous_id)) (fun z => habs _)
  have I3 : Integrable (fun z => qk c z * wR R z) := hbound1 _ (continuous_wR R) habs
  have hbase : ∫ z, qk c z * wR R z = c / (c + R⁻¹ ^ 2) := by
    have e : ∀ z, qk c z * wR R z = c / (c + R⁻¹ ^ 2) * qk (c + R⁻¹ ^ 2) z := by
      intro z; simp only [qk, wR]
      rw [show -((c + R⁻¹ ^ 2) * z ^ 2) = -(c * z ^ 2) + -(R⁻¹ ^ 2) * z ^ 2 by ring, exp_add]
      field_simp
    rw [integral_congr_ae (Eventually.of_forall e), integral_const_mul,
      integral_qk (by positivity), mul_one]
  have hpair : ∀ z, 2 * wR R v * wR R z ≤ wR R (v - z) + wR R (v + z) := by
    intro z
    simp only [wR]
    set A := exp (-(R⁻¹ ^ 2) * (v - z) ^ 2 / 2)
    set B := exp (-(R⁻¹ ^ 2) * (v + z) ^ 2 / 2)
    have e1 : exp (-(R⁻¹ ^ 2) * v ^ 2) * exp (-(R⁻¹ ^ 2) * z ^ 2) = A * B := by
      simp only [A, B]; rw [← exp_add, ← exp_add]; congr 1; ring
    have e2 : exp (-(R⁻¹ ^ 2) * (v - z) ^ 2) = A * A := by
      simp only [A]; rw [← exp_add]; congr 1; ring
    have e3 : exp (-(R⁻¹ ^ 2) * (v + z) ^ 2) = B * B := by
      simp only [B]; rw [← exp_add]; congr 1; ring
    rw [e2, e3, mul_assoc, e1]
    nlinarith [sq_nonneg (A - B)]
  have hsum : ∫ z, qk c z * (wR R (v - z) + wR R (v + z))
      = (∫ z, qk c z * wR R (v - z)) + ∫ z, qk c z * wR R (v + z) := by
    rw [← integral_add I1 I2]; congr 1; ext z; ring
  have hconst : ∫ z, qk c z * (2 * wR R v * wR R z) = 2 * wR R v * (c / (c + R⁻¹ ^ 2)) := by
    rw [← hbase, ← integral_const_mul]; congr 1; ext z; ring
  have I4 : Integrable (fun z => qk c z * (2 * wR R v * wR R z)) :=
    (I3.const_mul (2 * wR R v)).congr (Eventually.of_forall (fun z => by beta_reduce; ring))
  have I12 : Integrable (fun z => qk c z * (wR R (v - z) + wR R (v + z))) :=
    (I1.add I2).congr (Eventually.of_forall (fun z => by simp only [Pi.add_apply]; ring))
  have hmono' : ∫ z, qk c z * (2 * wR R v * wR R z)
      ≤ ∫ z, qk c z * (wR R (v - z) + wR R (v + z)) :=
    integral_mono I4 I12 (fun z => mul_le_mul_of_nonneg_left (hpair z) (qk_nonneg hc z))
  rw [hconst, hsum, ← hrefl, ← hsh] at hmono'
  linarith

lemma Kop_symm {c : ℝ} (hc : 0 < c) {R : ℝ} (hR : 0 < R) (u : ℝ → ℝ) (hu : Measurable u)
    (hu0 : ∀ x, 0 ≤ u x) (hu1 : ∀ x, u x ≤ 1) :
    Integrable (fun v => u v * Kop c (wR R) v) ∧
    ∫ x, wR R x * Kop c u x = ∫ v, u v * Kop c (wR R) v := by
  have hqc : Continuous fun p : ℝ × ℝ => qk c (p.1 - p.2) :=
    (continuous_qk c).comp (continuous_fst.sub continuous_snd)
  have hGm : Measurable fun p : ℝ × ℝ => wR R p.1 * qk c (p.1 - p.2) :=
    (((continuous_wR R).comp continuous_fst).mul hqc).measurable
  have hFm : Measurable fun p : ℝ × ℝ => wR R p.1 * (qk c (p.1 - p.2) * u p.2) :=
    ((continuous_wR R).comp continuous_fst).measurable.mul
      (hqc.measurable.mul (hu.comp measurable_snd))
  have hGint : Integrable (fun p : ℝ × ℝ => wR R p.1 * qk c (p.1 - p.2))
      ((volume : Measure ℝ).prod volume) := by
    rw [integrable_prod_iff hGm.aestronglyMeasurable]
    constructor
    · exact Eventually.of_forall (fun x => (integrable_qk_shift hc x).const_mul (wR R x))
    · refine (integrable_wR hR).congr (Eventually.of_forall (fun x => ?_))
      show wR R x = ∫ v, ‖wR R x * qk c (x - v)‖
      simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (wR_pos R x), abs_qk hc]
      rw [integral_const_mul, integral_qk_shift hc x, mul_one]
  have hFint : Integrable (fun p : ℝ × ℝ => wR R p.1 * (qk c (p.1 - p.2) * u p.2))
      ((volume : Measure ℝ).prod volume) := by
    refine hGint.mono' hFm.aestronglyMeasurable (Eventually.of_forall (fun p => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (wR_pos R _), abs_qk hc,
      abs_of_nonneg (hu0 _)]
    rw [← mul_assoc]
    exact mul_le_of_le_one_right (mul_nonneg (wR_pos R _).le (qk_nonneg hc _)) (hu1 _)
  constructor
  · refine hFint.integral_prod_right.congr (Eventually.of_forall (fun v => ?_))
    show ∫ x, wR R x * (qk c (x - v) * u v) = u v * ∫ x, qk c (v - x) * wR R x
    rw [← integral_const_mul]; congr 1; ext x; rw [qk_sub_comm]; ring
  · calc ∫ x, wR R x * Kop c u x = ∫ x, ∫ v, wR R x * (qk c (x - v) * u v) := by
          refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
          show wR R x * ∫ v, qk c (x - v) * u v = _
          rw [← integral_const_mul]
      _ = ∫ v, ∫ x, wR R x * (qk c (x - v) * u v) :=
          integral_integral_swap (f := fun x v => wR R x * (qk c (x - v) * u v)) hFint
      _ = ∫ v, u v * Kop c (wR R) v := by
          refine integral_congr_ae (Eventually.of_forall (fun v => ?_))
          show ∫ x, wR R x * (qk c (x - v) * u v) = u v * ∫ x, qk c (v - x) * wR R x
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
          simp only [qk_sub_comm c x v]; ring

lemma measurable_Kop {c : ℝ} (f : ℝ → ℝ) (hf : Measurable f) : Measurable (Kop c f) :=
  (StronglyMeasurable.integral_prod_right' (ν := volume)
    (f := fun p : ℝ × ℝ => qk c (p.1 - p.2) * f p.2)
    (((continuous_qk c).comp (continuous_fst.sub continuous_snd)).measurable.mul
      (hf.comp measurable_snd)).stronglyMeasurable).measurable

lemma Kop_bounded {c : ℝ} (hc : 0 < c) (u : ℝ → ℝ) (hu : Measurable u)
    (hu0 : ∀ x, 0 ≤ u x) (hu1 : ∀ x, u x ≤ 1) (x : ℝ) : 0 ≤ Kop c u x ∧ Kop c u x ≤ 1 := by
  constructor
  · exact integral_nonneg (fun v => mul_nonneg (qk_nonneg hc _) (hu0 v))
  · calc Kop c u x ≤ ∫ v, qk c (x - v) :=
          integral_mono (integrable_qk_mul hc x u hu 1
            (fun v => by rw [abs_of_nonneg (hu0 v)]; exact hu1 v)) (integrable_qk_shift hc x)
            (fun v => mul_le_of_le_one_right (qk_nonneg hc _) (hu1 v))
      _ = 1 := integral_qk_shift hc x

/-- real form of the fixed point: `D = F(h) - K F(h)` is the integral of the squared gap -/
lemma gap_formula {c : ℝ} (hc : 0 < c) (h : ℝ → ℝ) (hh : Measurable h) (h0 : ∀ x, 0 ≤ h x)
    (hint : ∀ x, Integrable (fun v => qk c (x - v) * h v)) (hfix : ∀ x, h x = Kop c h x) (x : ℝ) :
    Fr (h x) - Kop c (fun v => Fr (h v)) x
      = ∫ v, qk c (x - v) * ((h v - h x) ^ 2 / ((1 + h x) ^ 2 * (1 + h v))) := by
  have I1 := integrable_qk_shift hc x
  have IF : Integrable (fun v => qk c (x - v) * Fr (h v)) :=
    integrable_qk_mul hc x _ (hh.div (measurable_const.add hh)) 1 (fun v => by
      have := h0 v; unfold Fr
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; linarith)
  have IA : Integrable (fun v => qk c (x - v) * Fr (h x)) := I1.mul_const _
  have IB : Integrable (fun v => (qk c (x - v) * h v - qk c (x - v) * h x) / (1 + h x) ^ 2) :=
    ((hint x).sub (I1.mul_const _)).div_const _
  have IAB : Integrable (fun v => qk c (x - v) * Fr (h x)
      + (qk c (x - v) * h v - qk c (x - v) * h x) / (1 + h x) ^ 2) := IA.add IB
  have hfx : ∫ v, qk c (x - v) * h v = h x := (hfix x).symm
  calc Fr (h x) - Kop c (fun v => Fr (h v)) x
      = ∫ v, (qk c (x - v) * Fr (h x) + (qk c (x - v) * h v - qk c (x - v) * h x) / (1 + h x) ^ 2
          - qk c (x - v) * Fr (h v)) := by
        rw [integral_sub IAB IF, integral_add IA IB, integral_div,
          integral_sub (hint x) (I1.mul_const _), integral_mul_const, integral_mul_const,
          integral_qk_shift hc x, hfx]
        simp only [Kop]; ring
    _ = _ := integral_congr_ae (Eventually.of_forall (fun v => by
        beta_reduce; rw [← gap_identity (h0 x) (h0 v)]; ring))

/-- the cutoff: `∫ w₁ D = 0` -/
lemma cutoff_integral_zero {c : ℝ} (hc : 0 < c) (u : ℝ → ℝ) (hu : Measurable u)
    (hu0 : ∀ x, 0 ≤ u x) (hu1 : ∀ x, u x ≤ 1) (hD : ∀ x, 0 ≤ u x - Kop c u x) :
    ∫ x, wR 1 x * (u x - Kop c u x) = 0 := by
  have hKm := measurable_Kop (c := c) u hu
  have hbD : ∀ R, 0 < R → Integrable fun x => wR R x * (u x - Kop c u x) := fun R hR =>
    (integrable_wR hR).mul_bdd (c := 2) (hu.sub hKm).aestronglyMeasurable
      (Eventually.of_forall (fun x => by
        have := Kop_bounded hc u hu hu0 hu1 x
        have := hu0 x; have := hu1 x
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith))
  set I := ∫ x, wR 1 x * (u x - Kop c u x) with hI
  have hmain : ∀ R, 1 ≤ R → I ≤ √π / (c * R) := by
    intro R hR
    have hRpos : (0 : ℝ) < R := by linarith
    set k := c / (c + R⁻¹ ^ 2) with hk_def
    have hk : 1 - k = R⁻¹ ^ 2 / (c + R⁻¹ ^ 2) := by
      rw [hk_def]; field_simp; ring
    obtain ⟨hint2, hsym⟩ := Kop_symm hc hRpos u hu hu0 hu1
    have hwRu : Integrable (fun x => wR R x * u x) :=
      (integrable_wR hRpos).mul_bdd hu.aestronglyMeasurable (Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hu0 x)]; exact hu1 x))
    have hwRK : Integrable (fun x => wR R x * Kop c u x) :=
      (integrable_wR hRpos).mul_bdd hKm.aestronglyMeasurable (Eventually.of_forall (fun x => by
        have := Kop_bounded hc u hu hu0 hu1 x
        rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2))
    have hku : Integrable (fun v => u v * (k * wR R v)) :=
      (hwRu.const_mul k).congr (Eventually.of_forall (fun v => by beta_reduce; ring))
    have f1 : I ≤ ∫ x, wR R x * (u x - Kop c u x) :=
      integral_mono (hbD 1 one_pos) (hbD R hRpos)
        (fun x => mul_le_mul_of_nonneg_right (wR_mono hR x) (hD x))
    have f2 : ∫ x, wR R x * (u x - Kop c u x)
        = (∫ x, wR R x * u x) - ∫ x, wR R x * Kop c u x := by
      have := integral_sub hwRu hwRK
      simp only [mul_sub]
      exact this
    have f3 : ∫ x, wR R x * Kop c u x = ∫ v, u v * Kop c (wR R) v := hsym
    have f4 : ∫ v, u v * (k * wR R v) ≤ ∫ v, u v * Kop c (wR R) v :=
      integral_mono hku hint2 (fun v => mul_le_mul_of_nonneg_left (Kop_wR_ge hc hRpos v) (hu0 v))
    have f5 : ∫ v, u v * (k * wR R v) = k * ∫ x, wR R x * u x := by
      calc ∫ v, u v * (k * wR R v) = ∫ v, k * (wR R v * u v) := by
            congr 1; ext v; ring
        _ = k * ∫ x, wR R x * u x := integral_const_mul k _
    have hk0 : 0 ≤ 1 - k := by rw [hk]; positivity
    have f6 : ∫ x, wR R x * u x ≤ ∫ x, wR R x :=
      integral_mono hwRu (integrable_wR hRpos) (fun x => mul_le_of_le_one_right (exp_pos _).le (hu1 x))
    have f9 : (1 - k) * ∫ x, wR R x * u x ≤ (1 - k) * (√π * R) := by
      rw [← integral_wR hRpos]; exact mul_le_mul_of_nonneg_left f6 hk0
    have f8 : (1 - k) * (√π * R) ≤ √π / (c * R) := by
      rw [hk]
      calc R⁻¹ ^ 2 / (c + R⁻¹ ^ 2) * (√π * R) ≤ R⁻¹ ^ 2 / c * (√π * R) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hc
              (le_add_of_nonneg_right (by positivity))) (by positivity)
        _ = √π / (c * R) := by field_simp
    nlinarith [f1, f2, f3, f4, f5, f9, f8]
  have hI0 : 0 ≤ I := integral_nonneg (fun x => mul_nonneg (exp_pos _).le (hD x))
  by_contra hne
  have hIpos : 0 < I := lt_of_le_of_ne hI0 (Ne.symm hne)
  have hsp : 0 < √π := Real.sqrt_pos.2 pi_pos
  set R := max 1 (2 * √π / (c * I)) with hR_def
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR2 : 2 * √π / (c * I) ≤ R := le_max_right _ _
  have hb := hmain R hR1
  rw [div_le_iff₀ (by positivity)] at hR2
  rw [le_div_iff₀ (by positivity)] at hb
  nlinarith

/-- zero gap at one point forces `h` constant a.e. -/
lemma gap_zero_const {c : ℝ} (hc : 0 < c) (h : ℝ → ℝ) (hh : Measurable h) (h0 : ∀ x, 0 ≤ h x)
    (hint : ∀ x, Integrable (fun v => qk c (x - v) * h v))
    (x : ℝ) (hz : ∫ v, qk c (x - v) * ((h v - h x) ^ 2 / ((1 + h x) ^ 2 * (1 + h v))) = 0) :
    h =ᵐ[volume] fun _ => h x := by
  have I1 := integrable_qk_shift hc x
  have IF : Integrable (fun v => qk c (x - v) * Fr (h v)) :=
    integrable_qk_mul hc x _ (hh.div (measurable_const.add hh)) 1 (fun v => by
      have := h0 v; unfold Fr
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; linarith)
  have IAB : Integrable (fun v => qk c (x - v) * Fr (h x)
      + (qk c (x - v) * h v - qk c (x - v) * h x) / (1 + h x) ^ 2) :=
    (I1.mul_const _).add (((hint x).sub (I1.mul_const _)).div_const _)
  have hG : Integrable (fun v => qk c (x - v) * ((h v - h x) ^ 2 / ((1 + h x) ^ 2 * (1 + h v)))) :=
    (IAB.sub IF).congr (Eventually.of_forall (fun v => by
      simp only [Pi.sub_apply]; rw [← gap_identity (h0 x) (h0 v)]; ring))
  have hnn : 0 ≤ fun v => qk c (x - v) * ((h v - h x) ^ 2 / ((1 + h x) ^ 2 * (1 + h v))) :=
    fun v => mul_nonneg (qk_nonneg hc _) (by have := h0 v; have := h0 x; positivity)
  have hae := (integral_eq_zero_iff_of_nonneg hnn hG).1 hz
  have hne : ∀ᵐ v ∂(volume : Measure ℝ), v ∈ ({x}ᶜ : Set ℝ) :=
    compl_mem_ae_iff.2 (measure_singleton x)
  filter_upwards [hae, hne] with v hv hv'
  have hvx : v ≠ x := hv'
  have hq : 0 < qk c (x - v) := by
    have : x - v ≠ 0 := sub_ne_zero.2 (Ne.symm hvx)
    unfold qk; have := abs_pos.2 this; positivity
  have hden : 0 < (1 + h x) ^ 2 * (1 + h v) := by have := h0 v; have := h0 x; positivity
  simp only [Pi.zero_apply] at hv
  rcases mul_eq_zero.1 hv with h1 | h1
  · linarith
  · rw [div_eq_zero_iff] at h1
    rcases h1 with h1 | h1
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
      show h v = h x; linarith
    · linarith

lemma cutoff_forces_constant {c : ℝ} (hc : 0 < c) (H : ℝ → ℝ≥0∞) (hH : Measurable H)
    (hfin : ∀ x, H x < ∞) (hfix : ∀ x, H x = ∫⁻ v, ENNReal.ofReal (qk c (x - v)) * H v) :
    ∃ C : ℝ≥0∞, H =ᵐ[volume] fun _ => C := by
  set h : ℝ → ℝ := fun x => (H x).toReal with hh_def
  have hH' : ∀ x, H x = ENNReal.ofReal (h x) := fun x => (ENNReal.ofReal_toReal (hfin x).ne).symm
  have hhm : Measurable h := hH.ennreal_toReal
  have h0 : ∀ x, 0 ≤ h x := fun x => ENNReal.toReal_nonneg
  have hlin : ∀ x, ∫⁻ v, ENNReal.ofReal (qk c (x - v) * h v) = H x := by
    intro x
    rw [hfix x]
    refine lintegral_congr (fun v => ?_)
    rw [ENNReal.ofReal_mul (qk_nonneg hc _), ← hH' v]
  have hmeas : ∀ x, Measurable fun v => qk c (x - v) * h v := fun x =>
    ((continuous_qk c).comp (continuous_const.sub continuous_id)).measurable.mul hhm
  have hint : ∀ x, Integrable (fun v => qk c (x - v) * h v) := by
    intro x
    refine ⟨(hmeas x).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall
      (fun v => mul_nonneg (qk_nonneg hc _) (h0 v))), hlin x]
    exact hfin x
  have hfixR : ∀ x, h x = Kop c h x := by
    intro x
    rw [Kop, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall
      (fun v => mul_nonneg (qk_nonneg hc _) (h0 v))) (hmeas x).aestronglyMeasurable, hlin x]
  set u : ℝ → ℝ := fun v => Fr (h v) with hu_def
  have hum : Measurable u := by
    simp only [hu_def, Fr]; exact hhm.div (measurable_const.add hhm)
  have hu0 : ∀ x, 0 ≤ u x := fun x => by simp only [hu_def, Fr]; have := h0 x; positivity
  have hu1 : ∀ x, u x ≤ 1 := fun x => by
    simp only [hu_def, Fr]; have := h0 x
    rw [div_le_one (by positivity)]; linarith
  have hgap := gap_formula hc h hhm h0 hint hfixR
  have hD : ∀ x, 0 ≤ u x - Kop c u x := by
    intro x
    rw [hgap x]
    refine integral_nonneg (fun v => mul_nonneg (qk_nonneg hc _) ?_)
    have := h0 v; have := h0 x; positivity
  have hzero := cutoff_integral_zero hc u hum hu0 hu1 hD
  have hDm : Measurable fun x => u x - Kop c u x := hum.sub (measurable_Kop u hum)
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), u x - Kop c u x = 0 := by
    have hint1 : Integrable fun x => wR 1 x * (u x - Kop c u x) := by
      refine (integrable_wR one_pos).mul_bdd (c := 2) hDm.aestronglyMeasurable
        (Eventually.of_forall (fun x => ?_))
      have := Kop_bounded hc u hum hu0 hu1 x
      have := hu0 x; have := hu1 x
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
    have := (integral_eq_zero_iff_of_nonneg
      (fun x => mul_nonneg (exp_pos _).le (hD x)) hint1).1 hzero
    filter_upwards [this] with x hx
    simpa [(exp_pos _).ne', wR] using hx
  obtain ⟨x, hx⟩ := hae.exists
  rw [hgap x] at hx
  have hc' := gap_zero_const hc h hhm h0 hint x hx
  refine ⟨ENNReal.ofReal (h x), ?_⟩
  filter_upwards [hc'] with v hv
  rw [hH' v, hv]

lemma untilt_and_normalize (a : ℝ≥0) (ha : 0 < a) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (C : ℝ≥0∞) (hC : tilt a ν = volume.withDensity (fun _ => C)) :
    ν = gaussianReal 0 a⁻¹ := by
  have ha' : (0 : ℝ) < a := ha
  set winv : ℝ → ℝ≥0∞ := fun v => ENNReal.ofReal (exp (-(a * v ^ 2 / 2))) with hwinv_def
  have hwinv : Measurable winv :=
    (by fun_prop : Measurable fun v : ℝ => exp (-(a * v ^ 2 / 2))).ennreal_ofReal
  have h1 : ν = (tilt a ν).withDensity winv := by
    rw [tilt, ← withDensity_mul _ (measurable_wt a).coe_nnreal_ennreal hwinv]
    conv_lhs => rw [← withDensity_one (μ := ν)]
    congr 1; funext v
    show 1 = (wt a v : ℝ≥0∞) * ENNReal.ofReal (exp (-(a * v ^ 2 / 2)))
    rw [show ((wt a v : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (exp (a * v ^ 2 / 2)) from rfl,
      ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, add_neg_cancel, exp_zero, ENNReal.ofReal_one]
  have h2 : ν = volume.withDensity (fun v => C * winv v) := by
    rw [h1, hC, ← withDensity_mul _ measurable_const hwinv]; rfl
  set K : ℝ≥0∞ := ENNReal.ofReal (√(2 * π * ((a⁻¹ : ℝ≥0) : ℝ)))⁻¹ with hK_def
  have hg : gaussianReal 0 a⁻¹ = volume.withDensity (fun v => K * winv v) := by
    rw [gaussianReal_of_var_ne_zero _ (inv_ne_zero ha.ne')]
    congr 1; funext v
    simp only [gaussianPDF, gaussianPDFReal, hwinv_def, hK_def]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 2
    push_cast
    field_simp
    rw [sub_zero]
  have hI : ∀ D : ℝ≥0∞, (volume.withDensity (fun v => D * winv v)) univ = D * ∫⁻ v, winv v := by
    intro D
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_const_mul _ hwinv]
  have hC1 : C * ∫⁻ v, winv v = 1 := by rw [← hI, ← h2, measure_univ]
  have hK1 : K * ∫⁻ v, winv v = 1 := by rw [← hI, ← hg, measure_univ]
  have hK0 : K ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hI0 : ∫⁻ v, winv v ≠ 0 := fun h => by
    rw [h, mul_zero] at hK1; exact zero_ne_one hK1
  have hIt : ∫⁻ v, winv v ≠ ∞ := fun h => by
    rw [h, ENNReal.mul_top hK0] at hK1; exact ENNReal.top_ne_one hK1
  have hCK : C = K := (ENNReal.mul_left_inj hI0 hIt).1 (hC1.trans hK1.symm)
  rw [h2, hg, hCK]

lemma core (a : ℝ≥0) (ha : 0 < a) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h0 : ∀ x, ∫ v, gk ((1 + a) / 2) (x - v) ∂(tilt a ν) = 0) :
    ν = gaussianReal 0 a⁻¹ := by
  have hc : (0 : ℝ) < (1 + a) / 2 := by positivity
  have hden := tilted_measure_has_density a ν h0
  set H := hd ((1 + a) / 2) (tilt a ν)
  have hH : Measurable H := measurable_hd _ _
  obtain ⟨C, hCae⟩ := cutoff_forces_constant hc H hH (hd_lt_top a ν)
    (fun x => fixed_point (tilt a ν) H hH hden x)
  refine untilt_and_normalize a ha ν C ?_
  rw [hden]
  exact withDensity_congr_ae hCae

/-! ## from the conditional expectations to the signed equation -/

/-- the signed Borel-test integrand `1{av ≤ z} - 1{z ≤ av}` -/
noncomputable def Dk (a v z : ℝ) : ℝ := (if a * v ≤ z then 1 else 0) - (if z ≤ a * v then 1 else 0)
/-- the Lebesgue density of the signed tests in `y = v + z` -/
noncomputable def Gk (a : ℝ) (ν : Measure ℝ) (y : ℝ) : ℝ :=
  ∫ v, gaussianPDFReal 0 1 (y - v) * sgn (y - (1 + a) * v) ∂ν

lemma abs_Dk_le (a v z : ℝ) : |Dk a v z| ≤ 1 := by
  unfold Dk; split_ifs <;> norm_num

lemma Dk_eq_sgn (a v z : ℝ) (h : z ≠ a * v) : Dk a v z = sgn (z - a * v) := by
  unfold Dk sgn
  rcases lt_or_gt_of_ne h with h | h
  · split_ifs <;> first | (exfalso; linarith) | norm_num
  · split_ifs <;> first | (exfalso; linarith) | norm_num

lemma abs_ind_le (E : Set ℝ) (y : ℝ) : |E.indicator (1 : ℝ → ℝ) y| ≤ 1 := by
  by_cases h : y ∈ E <;> simp [h]

lemma ind_mul (E : Set ℝ) (f : ℝ → ℝ) (y : ℝ) : E.indicator (1 : ℝ → ℝ) y * f y = E.indicator f y := by
  by_cases h : y ∈ E <;> simp [h]

lemma sgn_mul_pos {k : ℝ} (hk : 0 < k) (t : ℝ) : sgn (k * t) = sgn t := by
  unfold sgn; simp only [mul_nonneg_iff_of_pos_left hk]

lemma measurable_Dk (a : ℝ) : Measurable (fun p : ℝ × ℝ => Dk a p.1 p.2) := by
  unfold Dk
  refine Measurable.sub ?_ ?_
  · exact Measurable.ite (measurableSet_le (measurable_const.mul measurable_fst) measurable_snd)
      measurable_const measurable_const
  · exact Measurable.ite (measurableSet_le measurable_snd (measurable_const.mul measurable_fst))
      measurable_const measurable_const

lemma integrable_phi_prod (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Integrable (fun p : ℝ × ℝ => gaussianPDFReal 0 1 (p.2 - p.1)) (ν.prod volume) := by
  have hm : Measurable (fun p : ℝ × ℝ => gaussianPDFReal 0 1 (p.2 - p.1)) :=
    (measurable_gaussianPDFReal 0 1).comp (measurable_snd.sub measurable_fst)
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · exact Eventually.of_forall (fun v => (integrable_gaussianPDFReal 0 1).comp_sub_right v)
  · refine (integrable_const (1 : ℝ)).congr (Eventually.of_forall (fun v => ?_))
    show (1 : ℝ) = ∫ y, ‖gaussianPDFReal 0 1 (y - v)‖
    simp only [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    rw [integral_sub_right_eq_self (fun y => gaussianPDFReal 0 1 y) v,
      integral_gaussianPDFReal_eq_one 0 one_ne_zero]

lemma integrable_signed_prod (a : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (b : ℝ × ℝ → ℝ)
    (hb : Measurable b) (hb1 : ∀ p, |b p| ≤ 1) :
    Integrable (fun p : ℝ × ℝ => b p * (gaussianPDFReal 0 1 (p.2 - p.1) * sgn (p.2 - (1 + a) * p.1)))
      (ν.prod volume) := by
  refine (integrable_phi_prod ν).mono' ?_ (Eventually.of_forall (fun p => ?_))
  · exact (hb.mul (((measurable_gaussianPDFReal 0 1).comp (measurable_snd.sub measurable_fst)).mul
      (measurable_sgn.comp (measurable_snd.sub (measurable_const.mul measurable_fst))))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_sgn, mul_one,
      abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    exact mul_le_of_le_one_left (gaussianPDFReal_nonneg _ _ _) (hb1 p)

lemma integrable_Gk (a : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] : Integrable (Gk a ν) := by
  have := (integrable_signed_prod a ν (fun _ => 1) measurable_const (fun _ => by simp)).integral_prod_right
  refine this.congr (Eventually.of_forall (fun y => ?_))
  simp only [one_mul, Gk]

/-- product law, Gaussian density, translation and Fubini -/
lemma tests_formula {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (V Z : Ω → ℝ) (hV : Measurable V) (hZ : Measurable Z) (hind : IndepFun V Z P)
    (hZlaw : P.map Z = gaussianReal 0 1) (a : ℝ) (E : Set ℝ) (hE : MeasurableSet E) :
    ∫ ω, E.indicator 1 (V ω + Z ω) * Dk a (V ω) (Z ω) ∂P = ∫ y, E.indicator 1 y * Gk a (P.map V) y := by
  set ν := P.map V with hν
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hV.aemeasurable
  set k : ℝ × ℝ → ℝ := fun p => E.indicator 1 (p.1 + p.2) * Dk a p.1 p.2 with hk
  have hkm : Measurable k :=
    ((measurable_one.indicator hE).comp (measurable_fst.add measurable_snd)).mul (measurable_Dk a)
  have hpair : P.map (fun ω => (V ω, Z ω)) = ν.prod (gaussianReal 0 1) := by
    rw [← hZlaw]; exact (indepFun_iff_map_prod_eq_prod_map_map hV.aemeasurable hZ.aemeasurable).1 hind
  have s1 : ∫ ω, E.indicator 1 (V ω + Z ω) * Dk a (V ω) (Z ω) ∂P
      = ∫ p, k p ∂(ν.prod (gaussianReal 0 1)) := by
    rw [← hpair, integral_map (hV.prodMk hZ).aemeasurable hkm.aestronglyMeasurable]
  have hkint : Integrable k (ν.prod (gaussianReal 0 1)) :=
    (integrable_const (1 : ℝ)).mono' hkm.aestronglyMeasurable (Eventually.of_forall (fun p => by
      rw [Real.norm_eq_abs, hk, abs_mul]
      exact mul_le_one₀ (abs_ind_le _ _) (abs_nonneg _) (abs_Dk_le _ _ _)))
  have hinner : ∀ v, ∫ z, k (v, z) ∂(gaussianReal 0 1)
      = ∫ y, E.indicator 1 y * (gaussianPDFReal 0 1 (y - v) * sgn (y - (1 + a) * v)) := by
    intro v
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hs := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
      (fun z => gaussianPDFReal 0 1 z • k (v, z)) v
    beta_reduce at hs
    rw [← hs]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton ((1 + a) * v))] with y hy
    have hy' : y ≠ (1 + a) * v := hy
    have hD : Dk a v (y - v) = sgn (y - (1 + a) * v) := by
      rw [Dk_eq_sgn a v (y - v) (fun h => hy' (by linarith))]
      congr 1; ring
    simp only [hk, smul_eq_mul, show v + (y - v) = y by ring, hD]
    ring
  rw [s1, integral_prod k hkint]
  simp only [hinner]
  have hint := integrable_signed_prod a ν (fun p => E.indicator 1 p.2)
    ((measurable_one.indicator hE).comp measurable_snd) (fun p => abs_ind_le _ _)
  rw [integral_integral_swap (f := fun v y => E.indicator 1 y *
    (gaussianPDFReal 0 1 (y - v) * sgn (y - (1 + a) * v))) hint]
  refine integral_congr_ae (Eventually.of_forall (fun y => ?_))
  show ∫ v, E.indicator 1 y * (gaussianPDFReal 0 1 (y - v) * sgn (y - (1 + a) * v)) ∂ν
    = E.indicator 1 y * Gk a ν y
  rw [Gk, integral_const_mul]

lemma setIntegral_tests {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (V Z : Ω → ℝ) (hV : Measurable V) (hZ : Measurable Z) (hind : IndepFun V Z P)
    (hZlaw : P.map Z = gaussianReal 0 1) (a : ℝ) (E : Set ℝ) (hE : MeasurableSet E) :
    ∫ ω in (fun ω => V ω + Z ω) ⁻¹' E, ({ω | a * V ω ≤ Z ω}.indicator (fun _ => (1 : ℝ)) ω
        - {ω | Z ω ≤ a * V ω}.indicator (fun _ => (1 : ℝ)) ω) ∂P
      = ∫ y, E.indicator 1 y * Gk a (P.map V) y := by
  have hSm : MeasurableSet ((fun ω => V ω + Z ω) ⁻¹' E) := (hV.add hZ) hE
  rw [← tests_formula P V Z hV hZ hind hZlaw a E hE, ← integral_indicator hSm]
  refine integral_congr_ae (Eventually.of_forall (fun ω => ?_))
  classical
  by_cases hY : V ω + Z ω ∈ E
  · rw [Set.indicator_of_mem (show ω ∈ (fun ω => V ω + Z ω) ⁻¹' E from hY)]
    dsimp only
    rw [Set.indicator_of_mem hY]
    simp only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply, Dk]
    split_ifs <;> ring
  · have hY' : ω ∉ (fun ω => V ω + Z ω) ⁻¹' E := hY
    simp only [Set.indicator, hY, hY', if_false, zero_mul]

lemma Gk_rescale (a : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    Gk a ν ((1 + a) * x) = (√(2 * π))⁻¹ * exp (-(a * (1 + a) * x ^ 2 / 2))
      * ∫ v, gk ((1 + a) / 2) (x - v) ∂(tilt a ν) := by
  have ha : (0 : ℝ) ≤ a := a.2
  rw [tilt, integral_withDensity_eq_integral_smul (measurable_wt a), ← integral_const_mul]
  unfold Gk
  refine integral_congr_ae (Eventually.of_forall (fun v => ?_))
  simp only [NNReal.smul_def, smul_eq_mul, wt, Real.coe_toNNReal _ (exp_pos _).le, gk,
    gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  rw [show (1 + (a : ℝ)) * x - (1 + a) * v = (1 + a) * (x - v) by ring, sgn_mul_pos (by positivity)]
  have e : exp (-((1 + a) * x - v) ^ 2 / 2)
      = exp (-(a * (1 + a) * x ^ 2 / 2)) * (exp (a * v ^ 2 / 2) * exp (-((1 + a) / 2 * (x - v) ^ 2))) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  rw [e]; ring

lemma borel_tests_signed {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (V Z : Ω → ℝ) (hV : Measurable V) (hZ : Measurable Z) (hind : IndepFun V Z P)
    (hZlaw : P.map Z = gaussianReal 0 1) (a : ℝ≥0) (ha : 0 < a)
    (hce : condExp (MeasurableSpace.comap (fun ω => V ω + Z ω) inferInstance) P
          ({ω | (a : ℝ) * V ω ≤ Z ω}.indicator (fun _ => (1 : ℝ))) =ᵐ[P]
        condExp (MeasurableSpace.comap (fun ω => V ω + Z ω) inferInstance) P
          ({ω | Z ω ≤ (a : ℝ) * V ω}.indicator (fun _ => (1 : ℝ)))) :
    ∀ᵐ x ∂(volume : Measure ℝ), ∫ v, gk ((1 + a) / 2) (x - v) ∂(tilt a (P.map V)) = 0 := by
  have : IsProbabilityMeasure (P.map V) := Measure.isProbabilityMeasure_map hV.aemeasurable
  have hm : MeasurableSpace.comap (fun ω => V ω + Z ω) inferInstance ≤ ‹MeasurableSpace Ω› :=
    (hV.add hZ).comap_le
  have hAm : MeasurableSet {ω | (a : ℝ) * V ω ≤ Z ω} := measurableSet_le (measurable_const.mul hV) hZ
  have hBm : MeasurableSet {ω | Z ω ≤ (a : ℝ) * V ω} := measurableSet_le hZ (measurable_const.mul hV)
  have iA : Integrable ({ω | (a : ℝ) * V ω ≤ Z ω}.indicator (fun _ => (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hAm
  have iB : Integrable ({ω | Z ω ≤ (a : ℝ) * V ω}.indicator (fun _ => (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hBm
  have htest : ∀ E : Set ℝ, MeasurableSet E → ∫ y, E.indicator 1 y * Gk a (P.map V) y = 0 := by
    intro E hE
    have hS : MeasurableSet[MeasurableSpace.comap (fun ω => V ω + Z ω) inferInstance]
        ((fun ω => V ω + Z ω) ⁻¹' E) := ⟨E, hE, rfl⟩
    have h1 := setIntegral_condExp hm iA hS
    have h2 := setIntegral_condExp hm iB hS
    have h3 := integral_congr_ae (ae_restrict_of_ae (s := (fun ω => V ω + Z ω) ⁻¹' E) hce)
    rw [← setIntegral_tests P V Z hV hZ hind hZlaw a E hE,
      integral_sub iA.integrableOn iB.integrableOn, ← h1, ← h2, h3, sub_self]
  have hG0 : Gk a (P.map V) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
      (fun s _ _ => (integrable_Gk a (P.map V)).integrableOn) (fun s hs _ => ?_)
    rw [← integral_indicator hs, ← htest s hs]
    exact integral_congr_ae (Eventually.of_forall (fun y => (ind_mul s _ y).symm))
  have hk : (1 + (a : ℝ)) ≠ 0 := by positivity
  have hsc : ∀ᵐ x ∂(volume : Measure ℝ), Gk a (P.map V) ((1 + a) * x) = 0 := by
    refine ae_of_ae_map (μ := (volume : Measure ℝ)) (f := fun x : ℝ => (1 + (a : ℝ)) * x)
      (p := fun y => Gk a (P.map V) y = 0) (measurable_const_mul _).aemeasurable ?_
    rw [Real.map_volume_mul_left hk]
    exact Measure.ae_smul_measure hG0 _
  filter_upwards [hsc] with x hx
  rw [Gk_rescale] at hx
  have hpos : (√(2 * π))⁻¹ * exp (-(a * (1 + a) * x ^ 2 / 2)) ≠ 0 := by
    have : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
    positivity
  exact (mul_eq_zero.1 hx).resolve_left hpos

lemma right_continuous_signed (a : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h : ∀ᵐ x ∂(volume : Measure ℝ), ∫ v, gk ((1 + a) / 2) (x - v) ∂(tilt a ν) = 0) :
    ∀ x, ∫ v, gk ((1 + a) / 2) (x - v) ∂(tilt a ν) = 0 := by
  have ha : (0 : ℝ) ≤ a := a.2
  have hconv : ∀ x, ∫ v, gk ((1 + a) / 2) (x - v) ∂(tilt a ν)
      = ∫ v, (wt a v : ℝ) * gk ((1 + a) / 2) (x - v) ∂ν := by
    intro x; rw [tilt, integral_withDensity_eq_integral_smul (measurable_wt a)]
    simp only [NNReal.smul_def, smul_eq_mul]
  intro x0
  have hlim : Tendsto (fun x => ∫ v, gk ((1 + a) / 2) (x - v) ∂(tilt a ν)) (𝓝[>] x0)
      (𝓝 (∫ v, gk ((1 + a) / 2) (x0 - v) ∂(tilt a ν))) := by
    simp only [hconv]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => exp (a * (1 + a) * (|x0| + 1) ^ 2 / 2)) ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall (fun x => ((measurable_wt a).coe_nnreal_real.mul
        ((measurable_gk _).comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
    · filter_upwards [Ioo_mem_nhdsGT (show x0 < x0 + 1 by linarith)] with x hx
      refine Eventually.of_forall (fun v => ?_)
      simp only [norm_mul, Real.norm_eq_abs, gk, abs_mul, abs_sgn, wt,
        Real.coe_toNNReal _ (exp_pos _).le, abs_of_pos (exp_pos _), one_mul, ← exp_add]
      refine exp_le_exp.2 ?_
      have hx2 : x ^ 2 ≤ (|x0| + 1) ^ 2 := by
        have h1 := hx.1; have h2 := hx.2
        have := le_abs_self x0; have := neg_abs_le x0
        nlinarith
      have := mul_le_mul_of_nonneg_left hx2 (by positivity : (0 : ℝ) ≤ a * (1 + a))
      nlinarith [sq_nonneg (v - (1 + a) * x)]
    · refine Eventually.of_forall (fun v => tendsto_const_nhds.mul ?_)
      have hs : ∀ᶠ x in 𝓝[>] x0, sgn (x - v) = sgn (x0 - v) := by
        by_cases h : 0 ≤ x0 - v
        · filter_upwards [self_mem_nhdsWithin] with x hx
          have hx' : x0 < x := hx
          simp [sgn, h, show 0 ≤ x - v by linarith]
        · have : x0 < v := by linarith
          filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds this)] with x hx
          simp [sgn, h, show ¬ 0 ≤ x - v by linarith]
      have hexp : Tendsto (fun x => exp (-((1 + a) / 2 * (x - v) ^ 2))) (𝓝[>] x0)
          (𝓝 (exp (-((1 + a) / 2 * (x0 - v) ^ 2)))) :=
        ((by fun_prop : Continuous fun x : ℝ => exp (-((1 + a) / 2 * (x - v) ^ 2))).tendsto x0).mono_left
          nhdsWithin_le_nhds
      exact (tendsto_const_nhds.congr' (hs.mono (fun x hx => hx.symm))).mul hexp
  have hfreq : ∃ᶠ x in 𝓝[>] x0, (∫ v, gk ((1 + a) / 2) (x - v) ∂(tilt a ν)) ∈ ({0} : Set ℝ) := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hU
    have hb' : x0 < b := hb
    have hne : (volume : Measure ℝ).restrict (Ioo x0 b) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo]; simp [hb']
    haveI := ae_neBot.2 hne
    obtain ⟨x, hx1, hx2⟩ := ((ae_restrict_of_ae (s := Ioo x0 b) h).and
      (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := x0) (b := b)))).exists
    exact ⟨x, hsub hx2, hx1⟩
  exact isClosed_singleton.mem_of_frequently_of_tendsto hfreq hlim

lemma integral_gk_shift_zero (c x : ℝ) : ∫ v, gk c (x - v) = 0 := by
  rw [integral_sub_left_eq_self (gk c) volume x]
  have h1 := integral_neg_eq_self (gk c) (volume : Measure ℝ)
  have h2 : ∫ t, gk c (-t) = -∫ t, gk c t := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht
    have ht' : t ≠ 0 := ht
    simp only [gk, sgn, neg_sq]
    rcases lt_or_gt_of_ne ht' with h | h
    · split_ifs <;> first | (exfalso; linarith) | ring
    · split_ifs <;> first | (exfalso; linarith) | ring
  linarith

lemma tilt_gaussian (a : ℝ≥0) (ha : 0 < a) :
    tilt a (gaussianReal 0 a⁻¹) = ENNReal.ofReal (√(2 * π * ((a⁻¹ : ℝ≥0) : ℝ)))⁻¹ • volume := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [tilt, gaussianReal_of_var_ne_zero _ (inv_ne_zero ha.ne'),
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (measurable_wt a).coe_nnreal_ennreal,
    ← withDensity_const]
  congr 1; funext v
  show ENNReal.ofReal (gaussianPDFReal 0 a⁻¹ v) * ENNReal.ofReal (exp (a * v ^ 2 / 2)) = _
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal_def]
  dsimp only
  rw [mul_assoc, ← exp_add]
  have e : -(v - 0) ^ 2 / (2 * ((a⁻¹ : ℝ≥0) : ℝ)) + a * v ^ 2 / 2 = 0 := by
    push_cast; field_simp; ring
  rw [e, exp_zero, mul_one]

lemma gaussian_converse {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (V Z : Ω → ℝ) (hV : Measurable V) (hZ : Measurable Z) (hind : IndepFun V Z P)
    (hZlaw : P.map Z = gaussianReal 0 1) (a : ℝ≥0) (ha : 0 < a)
    (hlaw : P.map V = gaussianReal 0 a⁻¹) :
    condExp (MeasurableSpace.comap (fun ω => V ω + Z ω) inferInstance) P
          ({ω | (a : ℝ) * V ω ≤ Z ω}.indicator (fun _ => (1 : ℝ))) =ᵐ[P]
        condExp (MeasurableSpace.comap (fun ω => V ω + Z ω) inferInstance) P
          ({ω | Z ω ≤ (a : ℝ) * V ω}.indicator (fun _ => (1 : ℝ))) := by
  have : IsProbabilityMeasure (P.map V) := Measure.isProbabilityMeasure_map hV.aemeasurable
  have hm : MeasurableSpace.comap (fun ω => V ω + Z ω) inferInstance ≤ ‹MeasurableSpace Ω› :=
    (hV.add hZ).comap_le
  have hAm : MeasurableSet {ω | (a : ℝ) * V ω ≤ Z ω} := measurableSet_le (measurable_const.mul hV) hZ
  have hBm : MeasurableSet {ω | Z ω ≤ (a : ℝ) * V ω} := measurableSet_le hZ (measurable_const.mul hV)
  have iA : Integrable ({ω | (a : ℝ) * V ω ≤ Z ω}.indicator (fun _ => (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hAm
  have iB : Integrable ({ω | Z ω ≤ (a : ℝ) * V ω}.indicator (fun _ => (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hBm
  have hG : ∀ y, Gk a (P.map V) y = 0 := by
    intro y
    have hk : (1 + (a : ℝ)) ≠ 0 := by positivity
    have hy : y = (1 + a) * (y / (1 + a)) := by field_simp
    rw [hy, Gk_rescale, hlaw, tilt_gaussian a ha, integral_smul_measure, integral_gk_shift_zero,
      smul_zero, mul_zero]
  have hzero : (0 : Ω → ℝ) =ᵐ[P] condExp (MeasurableSpace.comap (fun ω => V ω + Z ω) inferInstance) P
      ({ω | (a : ℝ) * V ω ≤ Z ω}.indicator (fun _ => (1 : ℝ))
        - {ω | Z ω ≤ (a : ℝ) * V ω}.indicator (fun _ => (1 : ℝ))) := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm (iA.sub iB)
      (fun s _ _ => (integrable_zero Ω ℝ P).integrableOn) (fun s hs _ => ?_)
      stronglyMeasurable_zero.aestronglyMeasurable
    obtain ⟨E, hE, rfl⟩ := hs
    simp only [Pi.zero_apply, integral_zero, Pi.sub_apply]
    rw [setIntegral_tests P V Z hV hZ hind hZlaw a E hE]
    simp [hG]
  have hsub := condExp_sub iA iB (MeasurableSpace.comap (fun ω => V ω + Z ω) inferInstance)
  filter_upwards [hzero, hsub] with ω h1 h2
  rw [h2] at h1
  simp only [Pi.zero_apply, Pi.sub_apply] at h1
  linarith

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (V Z : Ω → ℝ), Measurable V → Measurable Z →
    ProbabilityTheory.IndepFun V Z P → P.map Z = ProbabilityTheory.gaussianReal 0 1 →
    ∀ a : NNReal, 0 < a →
      (MeasureTheory.condExp (MeasurableSpace.comap (fun ω => V ω + Z ω) inferInstance) P
          ({ω | (a : ℝ) * V ω ≤ Z ω}.indicator (fun _ => (1 : ℝ))) =ᵐ[P]
        MeasureTheory.condExp (MeasurableSpace.comap (fun ω => V ω + Z ω) inferInstance) P
          ({ω | Z ω ≤ (a : ℝ) * V ω}.indicator (fun _ => (1 : ℝ))) ↔
      P.map V = ProbabilityTheory.gaussianReal 0 a⁻¹) := by
  intro Ω _ P _ V Z hV hZ hind hZlaw a ha
  have : IsProbabilityMeasure (P.map V) := Measure.isProbabilityMeasure_map hV.aemeasurable
  constructor
  · intro hce
    exact core a ha (P.map V) (right_continuous_signed a (P.map V)
      (borel_tests_signed P V Z hV hZ hind hZlaw a ha hce))
  · intro hlaw
    exact gaussian_converse P V Z hV hZ hind hZlaw a ha hlaw

end OMA.P_mo_418204

theorem OMA.solution : type_of% @OMA.S_mo_418204.main :=
  OMA.P_mo_418204.main
