import OMAStatements.S_mo_414562

open Set Filter MeasureTheory Metric
open scoped Topology Interval ComplexConjugate BoundedContinuousFunction

namespace OMA.P_mo_414562

open Complex

private def strip : Set ℂ := {s | 0 < s.re ∧ s.re < 1}
private def rightHalf : Set ℂ := {s | 0 < s.re}

private noncomputable def power (s : ℂ) (t : ℝ) : ℂ := (t : ℂ) ^ (s - 1)
private noncomputable def integrand (s z : ℂ) (t : ℝ) : ℂ :=
  power s t * Complex.exp (-z * (t : ℂ))

private noncomputable def symbol (s : ℂ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) / 2 * I * s) * Gamma s

private lemma power_cont (s : ℂ) : ContinuousOn (power s) (Ioi 0) := by
  intro t ht
  exact (Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr (ne_of_gt ht))).continuousWithinAt

private lemma integrand_meas (s z : ℂ) {a : ℝ} (ha : 0 ≤ a) :
    AEStronglyMeasurable (integrand s z) (volume.restrict (Ioi a)) :=
  ((power_cont s).mul (by fun_prop : ContinuousOn
      (fun t : ℝ => Complex.exp (-z * (t : ℂ))) (Ioi 0))).mono
    (Ioi_subset_Ioi ha) |>.aestronglyMeasurable measurableSet_Ioi

private lemma norm_integrand {s z : ℂ} {t : ℝ} (ht : 0 < t) :
    ‖integrand s z t‖ = Real.exp (-z.re * t) * t ^ (s.re - 1) := by
  simp [integrand, power, Complex.norm_exp,
    Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.mul_re, mul_comm]

private lemma exp_bound_integrable {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => Real.exp (-r * t) * t ^ (a - 1)) (Ioi 0) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff
    (fun t : ℝ => Real.exp (-t) * t ^ (a - 1)) 0 hr).2
      (by simpa using Real.GammaIntegral_convergent ha)
  refine IntegrableOn.congr_fun (h.const_mul (r ^ (a - 1))⁻¹) ?_ measurableSet_Ioi
  intro t ht
  rw [mem_Ioi] at ht
  simp only [Real.mul_rpow hr.le ht.le, neg_mul]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hr (a - 1))]

private lemma laplace_integrable {s z : ℂ} (hs : 0 < s.re) (hz : 0 < z.re) :
    IntegrableOn (integrand s z) (Ioi 0) := by
  apply (exp_bound_integrable hs hz).mono' (integrand_meas s z le_rfl)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact le_of_eq (norm_integrand ht)

private lemma ofReal_laplace_deriv (s z : ℂ) (t : ℝ) :
    HasDerivAt (fun w : ℂ => integrand s w t) (-(t : ℂ) * integrand s z t) z := by
  have hw : HasDerivAt (fun w : ℂ => -w * (t : ℂ)) (-(t : ℂ)) z := by
    simpa only [Pi.neg_apply, id_eq, neg_one_mul] using (hasDerivAt_id z).neg.mul_const (t : ℂ)
  have hd := ((Complex.hasDerivAt_exp (-z * (t : ℂ))).comp z hw).const_mul (power s t)
  change HasDerivAt (fun w => integrand s w t)
    (power s t * (Complex.exp (-z * (t : ℂ)) * -(t : ℂ))) z at hd
  convert hd using 1
  unfold integrand
  ring

private noncomputable def laplace (s z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), integrand s z t

private lemma laplace_diff {s : ℂ} (hs : 0 < s.re) :
    DifferentiableOn ℂ (laplace s) rightHalf := by
  intro z hz
  have hz' : 0 < z.re := hz
  let δ := z.re / 2
  have hδ : 0 < δ := half_pos hz'
  have hn : {w : ℂ | δ < w.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by change δ < z.re; dsimp [δ]; linarith)
  have hm (w : ℂ) : AEStronglyMeasurable
      (fun t : ℝ => -(t : ℂ) * integrand s w t) (volume.restrict (Ioi 0)) :=
    continuous_ofReal.neg.aestronglyMeasurable.mul (integrand_meas s w le_rfl)
  have hb : ∀ᵐ (t : ℝ) ∂volume.restrict (Ioi (0 : ℝ)), ∀ w ∈ {w : ℂ | δ < w.re},
      ‖-(t : ℂ) * integrand s w t‖ ≤ Real.exp (-δ * t) * t ^ s.re := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
    have ht' : 0 < t := ht
    have hw' : δ < w.re := hw
    rw [_root_.norm_mul, norm_neg, Complex.norm_of_nonneg ht'.le, norm_integrand ht']
    calc
      t * (Real.exp (-w.re * t) * t ^ (s.re - 1)) =
          Real.exp (-w.re * t) * t ^ s.re := by
        rw [mul_left_comm]
        congr 1
        nth_rewrite 1 [← Real.rpow_one t]
        rw [← Real.rpow_add ht']
        congr 1
        ring
      _ ≤ _ := by
        gcongr
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-δ * t) * t ^ s.re) (Ioi 0) := by
    simpa using exp_bound_integrable (a := s.re + 1) (by linarith) hδ
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn
    (Eventually.of_forall (fun w => integrand_meas s w le_rfl))
    (laplace_integrable hs hz') (hm z) hb hi
    (Eventually.of_forall (fun t w _ => ofReal_laplace_deriv s w t))).2.differentiableAt.differentiableWithinAt

-- The Laplace formula for positive real parameters extends to the right half-plane.
private lemma laplace_eval {s z : ℂ} (hs : 0 < s.re) (hz : 0 < z.re) :
    laplace s z = z ^ (-s) * Gamma s := by
  have ho : IsOpen rightHalf := isOpen_lt continuous_const Complex.continuous_re
  have hp : IsPreconnected rightHalf := (convex_halfSpace_re_gt 0).isPreconnected
  have hy : AnalyticOnNhd ℂ (fun w : ℂ => w ^ (-s) * Gamma s) rightHalf := by
    intro w hw
    exact (analyticAt_id.cpow analyticAt_const (Or.inl hw)).mul analyticAt_const
  have hreal (r : ℝ) (hr : 0 < r) : laplace s r = (r : ℂ) ^ (-s) * Gamma s := by
    rw [laplace]
    convert integral_cpow_mul_exp_neg_mul_Ioi hs hr using 1
    · simp [integrand, power]
    · rw [cpow_def_of_ne_zero (by exact_mod_cast hr.ne'), cpow_def_of_ne_zero
        (one_div_ne_zero (by exact_mod_cast hr.ne'))]
      congr 2
      rw [one_div, Complex.log_inv _ (Complex.slitPlane_arg_ne_pi (ofReal_mem_slitPlane.mpr hr))]
      ring
  have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    have h0 := (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using h0.mono_left (nhdsWithin_le_nhds : 𝓝[>] (1 : ℝ) ≤ 𝓝 1)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      simpa using ne_of_gt hr
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), laplace s w = w ^ (-s) * Gamma s := by
    have hf : ∀ᶠ r : ℝ in 𝓝[>] (1 : ℝ), laplace s r = (r : ℂ) ^ (-s) * Gamma s :=
      (eventually_mem_nhdsWithin (s := Ioi (1 : ℝ))).mono fun r hr =>
        hreal r (zero_lt_one.trans hr)
    exact ht.frequently hf.frequently
  exact ((laplace_diff hs).analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq hy hp
    (by simp [rightHalf]) hfreq hz


private def closedRight : Set ℂ := {z | 0 ≤ z.re}

private lemma norm_exp_bound {z : ℂ} {t : ℝ} (hz : z ∈ closedRight) (ht : 0 ≤ t) :
    ‖Complex.exp (-z * (t : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp, ← Real.exp_zero, Real.exp_le_exp]
  simpa using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) ht

private lemma integrand_intOn {s z : ℂ} {S : Set ℝ} (hS : MeasurableSet S)
    (hpos : S ⊆ Ioi 0) (hs : IntegrableOn (fun t => ‖power s t‖) S)
    (hz : z ∈ closedRight) : IntegrableOn (integrand s z) S := by
  refine hs.mono' ((integrand_meas s z le_rfl).mono_ac (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hpos le_rfl))) ?_
  filter_upwards [ae_restrict_mem hS] with t ht
  rw [integrand, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_exp_bound hz (le_of_lt (hpos ht)))

private lemma integrand_int_interval {s z : ℂ} (hs : 0 < s.re) (R : ℝ) :
    IntervalIntegrable (integrand s z) volume 0 R := by
  exact (intervalIntegral.intervalIntegrable_cpow' (r := s - 1) (by simp; linarith)).mul_continuousOn
    (by fun_prop)

private lemma integration_by_parts {s z : ℂ} (hs : s ∈ strip) (hz : z ≠ 0)
    {R : ℝ} (hR : 1 ≤ R) :
    (∫ t in (1 : ℝ)..R, integrand s z t) =
      ((s - 1) * (∫ t in (1 : ℝ)..R, integrand (s - 1) z t) +
        Complex.exp (-z) - integrand s z R) / z := by
  have hsub : s - 1 ≠ 0 := by
    intro h
    have := congr_arg re h
    simp only [sub_re, one_re, zero_re] at this
    exact (ne_of_lt hs.2 (by linarith))
  have hp (t : ℝ) (ht : 0 < t) : HasDerivAt (power s)
      ((s - 1) * power (s - 1) t) t := hasDerivAt_ofReal_cpow_const ht.ne' hsub
  let v := fun t : ℝ => Complex.exp (-z * (t : ℂ)) / (-z)
  have hv (t : ℝ) : HasDerivAt v (Complex.exp (-z * (t : ℂ))) t := by
    have hd := (((hasDerivAt_id (t : ℂ)).const_mul (-z)).cexp.div_const (-z)).comp_ofReal
    simpa [v, mul_div_cancel_right₀, hz, mul_comm] using hd
  have hA (t : ℝ) (ht : t ∈ [[(1 : ℝ), R]]) : t ∈ Ioi (0 : ℝ) := by
    rw [uIcc_of_le hR] at ht
    exact zero_lt_one.trans_le ht.1
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    ((power_cont s).mono hA) (show ContinuousOn v [[(1 : ℝ), R]] by fun_prop)
    (fun t ht => hp t (zero_lt_one.trans_le (le_trans (le_min le_rfl hR) ht.1.le)))
    (fun t _ => hv t)
    (show IntervalIntegrable (fun t => (s - 1) * power (s - 1) t) volume 1 R from
      ((power_cont (s - 1)).mono hA).intervalIntegrable.const_mul _)
    (show IntervalIntegrable (fun t : ℝ => Complex.exp (-z * (t : ℂ))) volume 1 R from
      (show Continuous (fun t : ℝ => Complex.exp (-z * (t : ℂ))) by fun_prop).intervalIntegrable _ _)
  simp only [v, power, ofReal_one, mul_one, one_cpow, one_mul] at h
  change (∫ t in (1 : ℝ)..R, integrand s z t) = _ at h
  have hi : (fun t : ℝ => (s - 1) * (t : ℂ) ^ (s - 1 - 1) *
        (Complex.exp (-z * (t : ℂ)) / (-z))) =
      (fun t : ℝ => ((s - 1) / (-z)) * integrand (s - 1) z t) := by
    funext t
    simp only [integrand, power]
    ring
  rw [hi, intervalIntegral.integral_const_mul] at h
  rw [h]
  simp only [integrand, power]
  ring

-- Integration by parts on the tail gives an absolutely convergent boundary formula.
private noncomputable def boundaryLaplace (s z : ℂ) :=
  (∫ t in (0 : ℝ)..1, integrand s z t) +
    ((s - 1) * (∫ t in Ioi (1 : ℝ), integrand (s - 1) z t) +
      Complex.exp (-z)) / z

private lemma boundary_bound_integrable {s : ℂ} (hs : s ∈ strip) :
    IntegrableOn (fun t => ‖power (s - 1) t‖) (Ioi 1) := by
  apply integrableOn_Ioi_norm_cpow_of_lt _ zero_lt_one
  simp only [sub_re, one_re]
  linarith [hs.2]

private lemma boundary_tendsto {s z : ℂ} (hs : s ∈ strip) (hz : z ∈ closedRight)
    (hz' : z ≠ 0) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, integrand s z t) atTop (𝓝 (boundaryLaplace s z)) := by
  have htail := intervalIntegral_tendsto_integral_Ioi 1
    (integrand_intOn measurableSet_Ioi (Ioi_subset_Ioi zero_le_one)
      (boundary_bound_integrable hs) hz) (b := id) tendsto_id
  have hend : Tendsto (integrand s z) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hp' : Tendsto (fun t : ℝ => t ^ (s.re - 1)) atTop (𝓝 0) := by
      simpa only [neg_sub] using tendsto_rpow_neg_atTop (y := 1 - s.re) (by linarith [hs.2])
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp'
      (Eventually.of_forall fun t => norm_nonneg _) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    calc
      ‖integrand s z t‖ ≤ ‖power s t‖ := by
        rw [integrand, norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (norm_exp_bound hz ht.le)
      _ = _ := by simp [power, norm_cpow_eq_rpow_re_of_pos ht]
  have hlim := tendsto_const_nhds (x := ∫ t in (0 : ℝ)..1, integrand s z t) |>.add
    ((((htail.const_mul (s - 1)).add_const (Complex.exp (-z))).sub hend).div_const z)
  refine Tendsto.congr' ?_ (by simpa only [boundaryLaplace, sub_zero] using hlim)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  dsimp only [id_eq]
  rw [← integration_by_parts hs hz' hR]
  exact intervalIntegral.integral_add_adjacent_intervals
    (integrand_int_interval hs.1 1)
    ((integrand_int_interval hs.1 1).symm.trans (integrand_int_interval hs.1 R))

private lemma boundary_cont {s z : ℂ} (hs : s ∈ strip) (hz : z ≠ 0) :
    ContinuousWithinAt (boundaryLaplace s) closedRight z := by
  have help {p : ℂ} {S : Set ℝ} (hS : MeasurableSet S) (hpos : S ⊆ Ioi 0)
      (hB : IntegrableOn (fun t => ‖power p t‖) S) :
      ContinuousWithinAt (fun w => ∫ t in S, integrand p w t) closedRight z := by
    apply continuousWithinAt_of_dominated (bound := fun t => ‖power p t‖) ?_ ?_ hB ?_
    · exact Eventually.of_forall fun w =>
        (integrand_meas p w le_rfl).mono_ac (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hpos le_rfl))
    · filter_upwards [self_mem_nhdsWithin] with w hw
      filter_upwards [ae_restrict_mem hS] with t ht
      rw [integrand, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_exp_bound hw (le_of_lt (hpos ht)))
    · exact Eventually.of_forall fun t => (show Continuous (fun w => integrand p w t) by
        unfold integrand
        fun_prop).continuousWithinAt
  have hhead : ContinuousWithinAt (fun w => ∫ t in (0 : ℝ)..1, integrand s w t) closedRight z := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    apply help measurableSet_Ioc Ioc_subset_Ioi_self
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_cpow' (r := s - 1) (by simp; linarith [hs.1])).norm
  have htail := help measurableSet_Ioi (Ioi_subset_Ioi zero_le_one) (boundary_bound_integrable hs)
  unfold boundaryLaplace
  exact hhead.add (((htail.const_mul _).add (by fun_prop)).div continuousWithinAt_id hz)

private lemma boundary_eval {s : ℂ} (hs : s ∈ strip) {x : ℝ} (hx : 0 < x) :
    boundaryLaplace s ((x : ℂ) * I) = ((x : ℂ) * I) ^ (-s) * Gamma s := by
  let z : ℂ := (x : ℂ) * I
  have hz : z ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hx.ne') I_ne_zero
  have hre : z.re = 0 := by simp [z, Complex.mul_re]
  have him : z.im = x := by simp [z, Complex.mul_im]
  have ht : Tendsto (fun r : ℝ => (r : ℂ) + z) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    have h0 : ContinuousAt (fun r : ℝ => (r : ℂ) + z) 0 := by fun_prop
    simpa using h0.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hm : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), (0 : ℝ) < ((r : ℂ) + z).re := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    simpa [hre] using hr
  have ht' : Tendsto (fun r : ℝ => (r : ℂ) + z) (𝓝[>] (0 : ℝ)) (𝓝[closedRight] z) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht (hm.mono fun _ h => h.le)
  apply tendsto_nhds_unique ((boundary_cont hs hz).tendsto.comp ht')
  refine Tendsto.congr' ?_ (((continuousAt_cpow_const
    (Or.inr (by simpa [him] using hx.ne') : z ∈ slitPlane)).mul
    continuousAt_const).tendsto.comp ht)
  filter_upwards [hm] with r hr
  have hb := boundary_tendsto hs (show (r : ℂ) + z ∈ closedRight from hr.le)
    (fun e => by simp [e] at hr)
  have hl := intervalIntegral_tendsto_integral_Ioi 0 (laplace_integrable hs.1 hr) tendsto_id
  change ((r : ℂ) + z) ^ (-s) * Gamma s = boundaryLaplace s ((r : ℂ) + z)
  rw [← laplace_eval hs.1 hr]
  exact tendsto_nhds_unique hl hb

private lemma power_transform {s : ℂ} (hs : s ∈ strip) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, OMA.S_mo_414562.kernel (power s) x t) atTop
      (𝓝 (symbol s * ((x⁻¹ : ℝ) : ℂ) * power s x⁻¹)) := by
  have he : (OMA.S_mo_414562.kernel (power s) x) = integrand s ((x : ℂ) * I) := by
    funext t
    unfold OMA.S_mo_414562.kernel integrand
    congr 2
    ring
  rw [he]
  have h := boundary_tendsto hs (z := (x : ℂ) * I)
    (by simp [closedRight, Complex.mul_re]) (mul_ne_zero (ofReal_ne_zero.mpr hx.ne') I_ne_zero)
  rw [boundary_eval hs hx] at h
  convert h using 2
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hxinv : ((x⁻¹ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (inv_ne_zero hx.ne')
  have ha : ((x⁻¹ : ℝ) : ℂ) * power s x⁻¹ = ((x⁻¹ : ℝ) : ℂ) ^ s := by
    unfold power
    nth_rewrite 1 [← cpow_one ((x⁻¹ : ℝ) : ℂ)]
    rw [← cpow_add _ _ hxinv, show (1 : ℂ) + (s - 1) = s by ring]
  rw [symbol, mul_assoc (_ * _), ha, cpow_def_of_ne_zero hxinv,
    cpow_def_of_ne_zero (mul_ne_zero hx' I_ne_zero),
    ← Complex.ofReal_log (inv_nonneg.mpr hx.le), Real.log_inv,
    Complex.log_ofReal_mul hx I_ne_zero, Complex.log_I, Complex.ofReal_neg,
    mul_right_comm _ (Gamma s), ← exp_add]
  congr 2
  ring


private def upper : Set ℂ := strip ∩ {z | 1 < z.im}

private lemma strip_open : IsOpen strip :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

private lemma strip_convex : Convex ℝ strip :=
  (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)

private lemma upper_open : IsOpen upper :=
  strip_open.inter (isOpen_lt continuous_const Complex.continuous_im)

private lemma upper_convex : Convex ℝ upper := strip_convex.inter (convex_halfSpace_im_gt 1)

private lemma symbol_diff : DifferentiableOn ℂ symbol strip := by
  intro z hz
  have hG : DifferentiableAt ℂ Gamma z := differentiableAt_Gamma z fun n h => by
    have hp := hz.1
    rw [h] at hp
    simp at hp
    exact (Nat.cast_nonneg n).not_gt hp
  exact ((by fun_prop : DifferentiableAt ℂ
    (fun z => Complex.exp (-(Real.pi : ℂ) / 2 * I * z)) z).mul hG).differentiableWithinAt

private lemma symbol_ne_zero {s : ℂ} (hs : s ∈ strip) : symbol s ≠ 0 :=
  mul_ne_zero (exp_ne_zero _) (Gamma_ne_zero_of_re_pos hs.1)

private noncomputable def centre (t : ℝ) : ℂ := (1 : ℂ) / 2 + (t : ℂ) * I

private lemma centre_re (t : ℝ) : (centre t).re = 1 / 2 := by
  simp [centre, Complex.mul_re]

private lemma centre_im (t : ℝ) : (centre t).im = t := by
  simp [centre, Complex.mul_im]

private lemma centre_norm_sq (t : ℝ) :
    ‖symbol (centre t)‖ ^ 2 = 2 * Real.pi / (1 + Real.exp (-(2 * Real.pi * t))) := by
  have hconj : 1 - centre t = conj (centre t) := by
    apply Complex.ext
    · simp [centre_re, sub_re, Complex.conj_re]
      norm_num
    · simp [centre_im, sub_im, Complex.conj_im]
  have hsin : sin ((Real.pi : ℂ) * centre t) = (Real.cosh (Real.pi * t) : ℂ) := by
    rw [Complex.sin_eq]
    simp [Complex.mul_re, Complex.mul_im, centre_re, centre_im, ← div_eq_mul_inv,
      Complex.ofReal_mul]
  have hG := congr_arg norm (Gamma_mul_Gamma_one_sub (centre t))
  rw [hconj, Gamma_conj, hsin, _root_.norm_mul, Complex.norm_conj, ← sq,
    norm_div, Complex.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_of_nonneg (Real.cosh_pos _).le] at hG
  have he : (-(Real.pi : ℂ) / 2 * I * centre t).re = Real.pi * t / 2 := by
    simp [Complex.mul_re, Complex.mul_im, centre_im]
    ring
  rw [symbol, _root_.norm_mul, mul_pow, Complex.norm_exp, he, hG, ← Real.exp_nat_mul,
    show ((2 : ℕ) : ℝ) * (Real.pi * t / 2) = Real.pi * t by push_cast; ring, Real.cosh_eq,
    show -(2 * Real.pi * t) = -(Real.pi * t) - Real.pi * t by ring, Real.exp_sub]
  field_simp [Real.exp_ne_zero]

private lemma centre_bounds {t : ℝ} (ht : 0 ≤ t) :
    Real.pi ≤ ‖symbol (centre t)‖ ^ 2 ∧ ‖symbol (centre t)‖ ^ 2 ≤ 2 * Real.pi := by
  rw [centre_norm_sq]
  have hp : 0 < Real.exp (-(2 * Real.pi * t)) := Real.exp_pos _
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have he : Real.exp (-(2 * Real.pi * t)) ≤ 1 :=
      (Real.exp_le_one_iff).2 (neg_nonpos.mpr (by positivity))
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr he)]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg Real.pi_pos.le hp.le]

private lemma symbol_dup (s : ℂ) :
    symbol s * symbol (s + 1 / 2) =
      (2 : ℂ) ^ (1 - 2 * s) * (Complex.exp (-(Real.pi : ℂ) / 4 * I) * ↑(√Real.pi)) *
        symbol (2 * s) := by
  unfold symbol
  rw [mul_mul_mul_comm, Gamma_mul_Gamma_add_half, ← Complex.exp_add]
  rw [show -(Real.pi : ℂ) / 2 * I * s + -(Real.pi : ℂ) / 2 * I * (s + 1 / 2) =
    -(Real.pi : ℂ) / 4 * I + -(Real.pi : ℂ) / 2 * I * (2 * s) by ring, Complex.exp_add]
  ring

private lemma open_image_under_inj {f : ℂ → ℂ} {U : Set ℂ} (hd : DifferentiableOn ℂ f U)
    (ho : IsOpen U) (hc : IsPreconnected U) (hi : InjOn f U)
    (hn : ∃ a ∈ U, ∃ b ∈ U, a ≠ b) :
    ∀ S ⊆ U, IsOpen S → IsOpen (f '' S) := by
  refine ((hd.analyticOnNhd ho).is_constant_or_isOpen hc).resolve_left ?_
  rintro ⟨c, hc⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hn
  exact hab (hi ha hb ((hc a ha).trans (hc b hb).symm))

private lemma strip_two : ∃ a ∈ strip, ∃ b ∈ strip, a ≠ b := by
  refine ⟨centre 0, ?_, centre 1, ?_, ?_⟩
  · change 0 < (centre 0).re ∧ (centre 0).re < 1
    norm_num [centre_re]
  · change 0 < (centre 1).re ∧ (centre 1).re < 1
    norm_num [centre_re]
  · intro h
    have := congr_arg im h
    norm_num [centre_im] at this

private lemma centre_upper {t : ℝ} (ht : 1 < t) : centre t ∈ upper := by
  change (0 < (centre t).re ∧ (centre t).re < 1) ∧ 1 < (centre t).im
  norm_num [centre_re, centre_im, ht]

private lemma upper_two : ∃ a ∈ upper, ∃ b ∈ upper, a ≠ b := by
  refine ⟨centre 2, centre_upper (by norm_num), centre 3, centre_upper (by norm_num), ?_⟩
  intro h
  have := congr_arg im h
  norm_num [centre_im] at this

private lemma shift_mem_upper {t : ℝ} (ht : 3 ≤ t) {z : ℂ} (hz : ‖z‖ ≤ 5 / 12) :
    z + centre t ∈ upper := by
  change (0 < (z + centre t).re ∧ (z + centre t).re < 1) ∧ 1 < (z + centre t).im
  simp only [add_re, add_im, centre_re, centre_im]
  have hr := (abs_le.mp (abs_re_le_norm z)).1
  have hr' := (abs_le.mp (abs_re_le_norm z)).2
  have hi := (abs_le.mp (abs_im_le_norm z)).1
  constructor
  · constructor <;> linarith
  · linarith

-- Bounded translates have locally uniform subsequential limits. Injectivity forces each limit
-- to take values outside the original image, and open mapping makes it constant.
private lemma translate_subseq {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f upper)
    (hi : InjOn f upper) {M : ℝ} (hM : 0 < M) (hb : ∀ z ∈ upper, ‖f z‖ ≤ M)
    (u : ℕ → ℝ) (hu : ∀ n, 3 ≤ u n) (hut : Tendsto u atTop atTop) :
    ∃ (a : ℂ) (k : ℕ → ℕ), StrictMono k ∧ ∀ z ∈ ball (0 : ℂ) (1 / 3),
      Tendsto (fun n => f (z + centre (u (k n)))) atTop (𝓝 a) := by
  classical
  let D := closedBall (0 : ℂ) (1 / 3)
  let D' := ball (0 : ℂ) (1 / 3)
  let : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hD {z : ℂ} (hz : z ∈ D) : ‖z‖ ≤ 1 / 3 := by simpa [D] using hz
  have hd' (n : ℕ) : DifferentiableOn ℂ (fun z => f (z + centre (u n)))
      (closedBall (0 : ℂ) (5 / 12)) := by
    apply hd.comp (by fun_prop)
    intro z hz
    exact shift_mem_upper (hu n) (by simpa using hz)
  let F (n : ℕ) : D →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact
    ⟨fun z => f ((z : ℂ) + centre (u n)), (hd' n).continuousOn.comp_continuous
      continuous_subtype_val (fun z => by
        simpa using (hD z.property).trans (by norm_num : (1 : ℝ) / 3 ≤ 5 / 12))⟩
  have hFb (n : ℕ) (z : D) : ‖F n z‖ ≤ M :=
    hb _ (shift_mem_upper (hu n) ((hD z.property).trans (by norm_num)))
  have hdist (n : ℕ) (z w : D) : dist (F n z) (F n w) ≤ (2 * M / (1 / 12)) * dist z w := by
    have hb' (v : ℂ) (hv : v ∈ ball (w : ℂ) (1 / 12)) : ‖v‖ ≤ 5 / 12 := by
      have hv' := mem_ball_iff_norm.mp hv
      linarith [norm_le_norm_sub_add v (w : ℂ), hD w.property]
    by_cases h : dist z w < (1 : ℝ) / 12
    · apply Complex.dist_le_div_mul_dist_of_mapsTo_ball
        ((hd' n).mono (fun v hv => by simpa using hb' v hv)) ?_ h
      intro v hv
      rw [mem_closedBall, dist_eq_norm]
      exact (norm_sub_le _ _).trans
        (by exact add_le_add (hb _ (shift_mem_upper (hu n) (hb' v hv))) (hFb n w) |>.trans_eq (by ring))
    · calc
        dist (F n z) (F n w) ≤ 2 * M := by
          rw [dist_eq_norm]
          linarith [norm_sub_le (F n z) (F n w), hFb n z, hFb n w]
        _ ≤ _ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 12)]
          gcongr
          exact le_of_not_gt h
  have hcompact : IsCompact (closure (range F)) := by
    apply BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℂ) M)
      (isCompact_closedBall _ _)
    · rintro _ z ⟨n, rfl⟩
      simpa using hFb n z
    · apply equicontinuous_of_continuity_modulus (fun d => (2 * M / (1 / 12)) * d)
      · simpa using (tendsto_const_nhds.mul tendsto_id :
          Tendsto (fun d : ℝ => (2 * M / (1 / 12)) * d) (𝓝 0) (𝓝 ((2 * M / (1 / 12)) * 0)))
      · rintro z w ⟨g, ⟨n, rfl⟩⟩
        exact hdist n z w
  obtain ⟨G, _, k, hk, hG⟩ := hcompact.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  let g (z : ℂ) : ℂ := if hz : z ∈ D then G ⟨z, hz⟩ else 0
  have hlocal : TendstoUniformlyOn (fun n z => f (z + centre (u (k n)))) g atTop D' := by
    have hUn := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hG
    rw [Metric.tendstoUniformly_iff] at hUn
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hUn ε hε] with n hn z hz
    have hz' : z ∈ D := ball_subset_closedBall hz
    simpa [F, g, hz', Function.comp_def, dist_comm] using hn ⟨z, hz'⟩
  have hg : AnalyticOnNhd ℂ g D' :=
    (hlocal.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n => (hd' (k n)).mono
        (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))))
      isOpen_ball).analyticOnNhd isOpen_ball
  have hoge := open_image_under_inj hd upper_open upper_convex.isPreconnected hi upper_two
  have hout : ∀ z ∈ D', g z ∉ f '' upper := by
    intro z hz
    rintro ⟨p, hp, hpz⟩
    let V := upper ∩ {w : ℂ | w.im < p.im + 1}
    have hv : IsOpen (f '' V) :=
      hoge V inter_subset_left (upper_open.inter (isOpen_lt Complex.continuous_im continuous_const))
    have hpv : g z ∈ f '' V := ⟨p, ⟨hp, by change p.im < p.im + 1; linarith⟩, hpz⟩
    have hh := (hlocal.tendsto_at hz).eventually (hv.mem_nhds hpv)
    have ht := (hut.comp hk.tendsto_atTop).eventually (eventually_gt_atTop (p.im + 1 - z.im))
    obtain ⟨n, hn, hn'⟩ := (hh.and ht).exists
    change p.im + 1 - z.im < u (k n) at hn'
    obtain ⟨w, hw, he⟩ := hn
    have hzu := shift_mem_upper (hu (k n)) ((hD (ball_subset_closedBall hz)).trans (by norm_num))
    have hw' : w.im < p.im + 1 := hw.2
    rw [hi hw.1 hzu he, add_im, centre_im] at hw'
    linarith
  have hzero : (0 : ℂ) ∈ D' := mem_ball_self (by norm_num)
  have hcl : g 0 ∈ closure (f '' upper) := by
    apply isClosed_closure.mem_of_tendsto (hlocal.tendsto_at hzero)
    exact Eventually.of_forall fun n => subset_closure
      ⟨_, shift_mem_upper (hu (k n)) (by norm_num), rfl⟩
  obtain ⟨a, ha⟩ | hopen := hg.is_constant_or_isOpen (convex_ball _ _).isPreconnected
  · exact ⟨a, k, hk, fun z hz => (ha z hz) ▸ hlocal.tendsto_at hz⟩
  · have hn := (hopen D' Subset.rfl isOpen_ball).mem_nhds (mem_image_of_mem g hzero)
    obtain ⟨y, ⟨z, hz, rfl⟩, hy⟩ := mem_closure_iff_nhds.mp hcl _ hn
    exact False.elim (hout z hz hy)


private lemma symbol_subseq (hinj : InjOn symbol strip)
    (u : ℕ → ℝ) (hu : ∀ n, 3 ≤ u n) (hut : Tendsto u atTop atTop) :
    ∃ (a : ℂ) (k : ℕ → ℕ), a ≠ 0 ∧ StrictMono k ∧ ∀ z ∈ ball (0 : ℂ) (1 / 3),
      Tendsto (fun n => symbol (z + centre (u (k n)))) atTop (𝓝 a) := by
  let p := centre 0
  let c := symbol p
  let V := strip ∩ {z : ℂ | z.im < 1}
  have hV : IsOpen (symbol '' V) :=
    open_image_under_inj symbol_diff strip_open strip_convex.isPreconnected hinj strip_two
      V inter_subset_left (strip_open.inter (isOpen_lt Complex.continuous_im continuous_const))
  have hp : p ∈ V := by
    change (0 < (centre 0).re ∧ (centre 0).re < 1) ∧ (centre 0).im < 1
    norm_num [centre_re, centre_im]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (mem_image_of_mem symbol hp))
  have hsep (z : ℂ) (hz : z ∈ upper) : δ ≤ ‖symbol z - c‖ := by
    by_contra! h
    obtain ⟨w, hw, he⟩ := hball (mem_ball_iff_norm.mpr h)
    have hw' : w.im < 1 := hw.2
    rw [hinj hw.1 hz.1 he] at hw'
    have hz' : 1 < z.im := hz.2
    linarith
  let f (z : ℂ) := (symbol z - c)⁻¹
  have hnz {z : ℂ} (hz : z ∈ upper) : symbol z - c ≠ 0 :=
    norm_pos_iff.mp (hδ.trans_le (hsep z hz))
  have hf : DifferentiableOn ℂ f upper :=
    ((symbol_diff.mono inter_subset_left).sub_const c).inv fun _ hz => hnz hz
  have hfi : InjOn f upper := by
    intro a ha b hb he
    exact hinj ha.1 hb.1 (sub_left_inj.mp (inv_injective he))
  have hfb (z : ℂ) (hz : z ∈ upper) : ‖f z‖ ≤ δ⁻¹ := by
    change ‖(symbol z - c)⁻¹‖ ≤ _
    rw [norm_inv]
    exact inv_anti₀ hδ (hsep z hz)
  obtain ⟨L, k, hk, hlim⟩ := translate_subseq hf hfi (inv_pos.mpr hδ) hfb u hu hut
  have hcen := hlim 0 (mem_ball_self (by norm_num))
  simp only [zero_add] at hcen
  let B := 2 * Real.pi + 1 + ‖c‖
  have hB : 0 < B := by dsimp [B]; positivity
  have hb (n : ℕ) : B⁻¹ ≤ ‖f (centre (u (k n)))‖ := by
    change _ ≤ ‖(symbol (centre (u (k n))) - c)⁻¹‖
    rw [norm_inv]
    have hzu := centre_upper (show 1 < u (k n) by linarith [hu (k n)])
    apply inv_anti₀ (norm_pos_iff.mpr (hnz hzu))
    have hn := (centre_bounds (show 0 ≤ u (k n) by linarith [hu (k n)])).2
    dsimp [B]
    nlinarith [norm_sub_le (symbol (centre (u (k n)))) c,
      norm_nonneg (symbol (centre (u (k n)))),
      sq_nonneg (‖symbol (centre (u (k n)))‖ - 1)]
  have hL : L ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr hB).trans_le
    (ge_of_tendsto hcen.norm (Eventually.of_forall hb)))
  have hres (z : ℂ) (hz : z ∈ ball (0 : ℂ) (1 / 3)) :
      Tendsto (fun n => symbol (z + centre (u (k n)))) atTop (𝓝 (L⁻¹ + c)) := by
    simpa [f] using ((hlim z hz).inv₀ hL).add_const c
  have hres0 := hres 0 (mem_ball_self (by norm_num))
  have hpos : Real.pi ≤ ‖L⁻¹ + c‖ ^ 2 :=
    ge_of_tendsto (hres0.norm.pow 2) (Eventually.of_forall fun n => by
      simpa using (centre_bounds (show 0 ≤ u (k n) by linarith [hu (k n)])).1)
  refine ⟨L⁻¹ + c, k, ?_, hk, hres⟩
  intro h
  simp [h, Real.pi_pos.not_ge] at hpos

private lemma phase_ne_one :
    (2 : ℂ) ^ (-(2 * (I / 16))) ≠ 1 := by
  rw [cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
  have hlog : log (2 : ℂ) = (Real.log 2 : ℂ) := by
    symm
    simpa only [Complex.ofReal_ofNat] using Complex.ofReal_log (show (0 : ℝ) ≤ 2 by norm_num)
  rw [hlog]
  let q := (Real.log 2 : ℂ) * -(2 * (I / 16))
  have hi : q.im = -Real.log 2 / 8 := by
    have hq : q = ((-(Real.log 2) / 8 : ℝ) : ℂ) * I := by
      simp only [q, ofReal_div, ofReal_neg, ofReal_ofNat]
      ring
    rw [hq, Complex.mul_im]
    simp only [I_im, I_re, mul_one, mul_zero, add_zero, ofReal_re]
  have h1 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h2 := Real.log_two_lt_d9
  have hpi := Real.pi_gt_three
  intro h
  have hq : q = 0 := Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (by rw [hi]; linarith) (by rw [hi]; linarith)
    (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]) (h.trans Complex.exp_zero.symm)
  have hh := congr_arg im hq
  rw [hi, zero_im] at hh
  linarith

-- A vertical translation changes the factor in the duplication formula by a fixed
-- phase. A constant nonzero limit at both heights cannot satisfy that identity.
private lemma same_symbol :
    ∃ a ∈ strip, ∃ b ∈ strip, a ≠ b ∧ symbol a = symbol b := by
  by_contra! h
  have hi : InjOn symbol strip := fun a ha b hb he => not_ne_iff.mp (fun hn => h a ha b hb hn he)
  let u (n : ℕ) : ℝ := (n : ℝ) + 3
  have hu (n : ℕ) : 3 ≤ u n := by simp [u]
  have ht : Tendsto u atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  obtain ⟨A, k, hA, hk, hAl⟩ := symbol_subseq hi u hu ht
  let v (n : ℕ) := 2 * u (k n)
  have hvt : Tendsto v atTop atTop := by
    exact tendsto_atTop_mono (fun n => by dsimp [v]; linarith [hu (k n)])
      (ht.comp hk.tendsto_atTop)
  obtain ⟨B, j, hB, hj, hBl⟩ := symbol_subseq hi v
    (fun n => by dsimp [v]; linarith [hu (k n)]) hvt
  let t (n : ℕ) := u (k (j n))
  let a : ℂ := -(1 / 4)
  let b : ℂ := 1 / 4
  let d : ℂ := I / 16
  have hab : ‖a‖ = 1 / 4 ∧ ‖b‖ = 1 / 4 := by norm_num [a, b, norm_div]
  have hd : ‖d‖ = 1 / 16 := by norm_num [d, norm_div]
  have ha : a ∈ ball (0 : ℂ) (1 / 3) := by
    rw [mem_ball_zero_iff, hab.1]
    norm_num
  have hb : b ∈ ball (0 : ℂ) (1 / 3) := by
    rw [mem_ball_zero_iff, hab.2]
    norm_num
  have had : a + d ∈ ball (0 : ℂ) (1 / 3) := by
    rw [mem_ball_zero_iff]
    linarith [norm_add_le a d, hab.1, hd]
  have hbd : b + d ∈ ball (0 : ℂ) (1 / 3) := by
    rw [mem_ball_zero_iff]
    linarith [norm_add_le b d, hab.2, hd]
  have hd2 : 2 * d ∈ ball (0 : ℂ) (1 / 3) := by
    rw [mem_ball_zero_iff, _root_.norm_mul, hd]
    norm_num
  let s (n : ℕ) := a + centre (t n)
  have hs2 (n : ℕ) : 2 * s n = centre (v (j n)) := by
    simp [s, a, centre, t, v, Complex.ofReal_mul]
    ring
  have hsB (n : ℕ) : s n + 1 / 2 = b + centre (t n) := by
    simp [s, a, b]
    ring
  have h1 : Tendsto (fun n => symbol (s n)) atTop (𝓝 A) := (hAl a ha).comp hj.tendsto_atTop
  have h2 : Tendsto (fun n => symbol (s n + 1 / 2)) atTop (𝓝 A) := by
    simp only [hsB]
    exact (hAl b hb).comp hj.tendsto_atTop
  have h3 : Tendsto (fun n => symbol (s n + d)) atTop (𝓝 A) := by
    simpa [s, Function.comp_def, t, add_right_comm] using (hAl (a + d) had).comp hj.tendsto_atTop
  have h4 : Tendsto (fun n => symbol (s n + d + 1 / 2)) atTop (𝓝 A) := by
    have hshift (n : ℕ) : s n + d + 1 / 2 = (b + d) + centre (t n) := by
      rw [add_right_comm, hsB, add_right_comm b]
    simp only [hshift]
    exact (hAl (b + d) hbd).comp hj.tendsto_atTop
  have h5 : Tendsto (fun n => symbol (2 * s n)) atTop (𝓝 B) := by
    simpa [hs2] using hBl 0 (mem_ball_self (by norm_num))
  have h6 : Tendsto (fun n => symbol (2 * (s n + d))) atTop (𝓝 B) := by
    simpa [mul_add, hs2, add_comm] using hBl (2 * d) hd2
  let phase : ℂ := (2 : ℂ) ^ (-(2 * d))
  have he (w : ℂ) :
      (symbol (w + d) * symbol (w + d + 1 / 2)) * symbol (2 * w) =
      phase * (symbol w * symbol (w + 1 / 2)) * symbol (2 * (w + d)) := by
    rw [symbol_dup (w + d), symbol_dup w,
      show 1 - 2 * (w + d) = (1 - 2 * w) + -(2 * d) by ring,
      cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]
    dsimp [phase]
    ring
  have hEq := tendsto_nhds_unique ((h3.mul h4).mul h5)
    (Tendsto.congr' (Eventually.of_forall fun n => (he (s n)).symm)
      (((h1.mul h2).const_mul phase).mul h6))
  have hc : A * A * B ≠ 0 := mul_ne_zero (mul_ne_zero hA hA) hB
  have hh : phase = 1 := mul_right_cancel₀ hc (by rw [one_mul]; linear_combination -hEq)
  exact phase_ne_one hh

private lemma power_exp (a : ℂ) (u : ℝ) :
    ((Real.exp u : ℝ) : ℂ) ^ a = Complex.exp ((u : ℂ) * a) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
    ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]

private lemma two_powers {a b : ℂ} (hab : a ≠ b) (c d : ℂ) :
    ∃ x : ℝ, 0 < x ∧ power a x + power b x ≠ c * (x : ℂ) ^ d := by
  by_contra! h
  have hc : c = 2 := by simpa [power, one_add_one_eq_two] using (h 1 zero_lt_one).symm
  have he (u : ℝ) : Complex.exp ((u : ℂ) * (a - 1)) + Complex.exp ((u : ℂ) * (b - 1)) =
      2 * Complex.exp ((u : ℂ) * d) := by
    simpa only [power, power_exp, hc] using h (Real.exp u) (Real.exp_pos _)
  have heq (u : ℝ) : Complex.exp ((u : ℂ) * (a - 1)) =
      Complex.exp ((u : ℂ) * (b - 1)) := by
    have h₂ := he (u + u)
    simp only [Complex.ofReal_add, add_mul, Complex.exp_add] at h₂
    have hsq : (Complex.exp ((u : ℂ) * (a - 1)) -
        Complex.exp ((u : ℂ) * (b - 1))) ^ 2 = 0 := by
      linear_combination 2 * h₂ -
        (Complex.exp ((u : ℂ) * (a - 1)) + Complex.exp ((u : ℂ) * (b - 1)) +
          2 * Complex.exp ((u : ℂ) * d)) * he u
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hder (r : ℂ) : HasDerivAt (fun u : ℝ => Complex.exp ((u : ℂ) * r)) r 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).mul_const r).cexp.comp_ofReal)
  have hi := (hder (a - 1)).deriv.symm.trans
    ((congr_arg (fun f : ℝ → ℂ => deriv f 0) (funext heq)).trans (hder (b - 1)).deriv)
  exact hab (sub_left_inj.mp hi)

theorem exists_solution : type_of% @OMA.S_mo_414562.main := by
  obtain ⟨a, ha, b, hb, hab, he⟩ := same_symbol
  refine ⟨fun t => power a t + power b t, symbol a, symbol_ne_zero ha,
    (power_cont a).add (power_cont b), ?_, two_powers hab⟩
  intro x hx
  have hk (s : ℂ) : OMA.S_mo_414562.kernel (power s) x = integrand s ((x : ℂ) * I) := by
    funext t
    unfold OMA.S_mo_414562.kernel integrand
    congr 2
    ring
  have hint (R : ℝ) (s : ℂ) (hs : s ∈ strip) :
      IntervalIntegrable (OMA.S_mo_414562.kernel (power s) x) volume 0 R :=
    hk s ▸ integrand_int_interval hs.1 R
  have hfun : OMA.S_mo_414562.kernel (fun t => power a t + power b t) x =
      fun t => OMA.S_mo_414562.kernel (power a) x t + OMA.S_mo_414562.kernel (power b) x t := by
    funext t
    exact add_mul _ _ _
  rw [hfun]
  refine ⟨fun R _ => (hint R a ha).add (hint R b hb), ?_⟩
  simp_rw [intervalIntegral.integral_add (hint _ a ha) (hint _ b hb)]
  simpa only [← he, ← mul_add] using (power_transform ha hx).add (power_transform hb hx)

end OMA.P_mo_414562

theorem OMA.solution : type_of% @OMA.S_mo_414562.main := OMA.P_mo_414562.exists_solution
