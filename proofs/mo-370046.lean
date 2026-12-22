import OMAStatements.S_mo_370046
import Mathlib.Analysis.Complex.SqrtDeriv

open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace ComplexOrder
namespace OMA.S_mo_370046

lemma oma_tail (r : ℝ) (hr : 0 < r) : IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Ioi r) := by
  apply ((integrableOn_exp_neg_Ioi r).const_mul r⁻¹).mono'
  · exact (by fun_prop : Measurable (fun t : ℝ => Real.exp (-t) / t)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : r < t := ht
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (hr.trans ht').le)]
    exact (div_le_iff₀ (hr.trans ht')).2 (by
      calc
        Real.exp (-t) = r⁻¹ * Real.exp (-t) * r := by field_simp
        _ ≤ r⁻¹ * Real.exp (-t) * t := by gcongr)

lemma oma_H_deriv (r : ℝ) (hr : 0 < r) : HasDerivAt H (Real.exp (-r) / r) r := by
  let g : ℝ → ℝ := fun t => Real.exp (-t) / t
  have hm : Measurable g := by fun_prop
  have hc : ContinuousAt g r := (Real.continuous_exp.continuousAt.comp continuous_neg.continuousAt).div continuousAt_id hr.ne'
  have hi : IntervalIntegrable g volume (r/2) r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (show r/2 ≤ r by linarith)]
    exact (oma_tail (r/2) (by positivity)).mono_set Ioc_subset_Ioi_self
  have hd := intervalIntegral.integral_hasDerivAt_right hi hm.stronglyMeasurable.stronglyMeasurableAtFilter hc
  apply (hd.sub_const (∫ t in Ioi (r/2), g t)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show r/2 < r by linarith)] with t ht
  have ht' : r/2 ≤ t := le_of_lt ht
  have he := setIntegral_union (μ := volume) (f := g) (s := Ioc (r/2) t) (t := Ioi t)
    (by rw [Set.disjoint_left]; intro z hz hz'; exact (not_lt_of_ge hz.2) hz')
    measurableSet_Ioi
    ((oma_tail (r/2) (by positivity)).mono_set Ioc_subset_Ioi_self)
    (oma_tail t (by linarith [show r / 2 < t from ht] : 0 < t))
  rw [Ioc_union_Ioi_eq_Ioi ht'] at he
  rw [intervalIntegral.integral_of_le ht', he]
  unfold H
  change _ = (∫ x in Ioc (r / 2) t, g x) - ((∫ x in Ioc (r / 2) t, g x) + ∫ x in Ioi t, g x)
  ring

lemma oma_kernel (n : Plane → Plane) (f : Plane → ℝ) (x y : Plane) (h : y ≠ x) :
    hIntegrand n f x y = Real.exp (-‖y-x‖) / ‖y-x‖^2 * inner ℝ (y-x) (n y) * f y := by
  have hp : 0 < ‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).norm_sq
  have hs := (Real.hasDerivAt_sqrt (show ‖y-x‖^2 ≠ 0 by positivity)).comp_hasFDerivAt y hd
  have hf : Real.sqrt ∘ (fun z : Plane => ‖id z-x‖^2) = (fun z : Plane => ‖z-x‖) := by
    funext z
    exact Real.sqrt_sq (norm_nonneg (z-x))
  rw [hf] at hs
  have hcl : (1 / (2 * Real.sqrt (‖y-x‖^2))) • (2 • innerSL ℝ (id y-x) ∘SL ContinuousLinearMap.id ℝ Plane) = (‖y-x‖⁻¹ • innerSL ℝ (y-x)) := by
    ext z
    simp [Real.sqrt_sq (norm_nonneg (y-x))]
    field_simp
  rw [hcl] at hs
  have hg := (oma_H_deriv ‖y-x‖ hp).comp_hasFDerivAt y hs
  have he : (fun z : Plane => H (dist x z)) = H ∘ (fun z : Plane => ‖z-x‖) := by
    ext z
    rw [dist_comm, dist_eq_norm]
    rfl
  unfold hIntegrand gradient
  rw [he, hg.fderiv]
  have hc' : (Real.exp (-‖y-x‖) / ‖y-x‖) • (‖y-x‖⁻¹ • innerSL ℝ (y-x)) = InnerProductSpace.toDual ℝ Plane ((Real.exp (-‖y-x‖) / ‖y-x‖ ^ 2) • (y-x)) := by
    ext z
    simp [InnerProductSpace.toDual_apply_apply]
    field_simp
  rw [hc', LinearIsometryEquiv.symm_apply_apply, real_inner_smul_left]

lemma oma_support {Ω : Set Plane} {a y N : Plane} {d : ℝ} (hd : 0 < d)
    (hb : Metric.ball a (2*d) ⊆ Ω) (hN : ‖N‖ = 1)
    (hs : ∀ z ∈ Ω, inner ℝ (z-y) N ≤ 0) : d ≤ inner ℝ (y-a) N := by
  have hmem : a + d • N ∈ Metric.ball a (2*d) := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hN, mul_one, Real.norm_of_nonneg hd.le]
    linarith
  have hh := hs _ (hb hmem)
  rw [show a + d • N - y = (a-y) + d • N by abel, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hN] at hh
  rw [← neg_sub, inner_neg_left] at hh
  linarith

lemma oma_cauchy_bound {g : ℂ → ℂ} {c : ℂ} {r M : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ g (Metric.closedBall c r))
    (hb : ∀ z ∈ Metric.sphere c r, ‖g z‖ ≤ M) : ‖deriv g c‖ ≤ M / r := by
  have h := congrArg norm (hd.deriv_eq_smul_circleIntegral hr)
  have hpi := Real.pi_pos
  simp only [norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpi.le] at h
  have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [htwo] at h
  have hh := circleIntegral.norm_integral_le_of_norm_le_const (f := fun z => (1 / (z-c)^2) • g z) (C := M/r^2) hr.le (by
    intro z hz
    have hc : ‖z-c‖ = r := by simpa only [Metric.mem_sphere, dist_eq_norm] using hz
    dsimp
    rw [norm_mul, norm_div, norm_one, norm_pow, hc]
    simpa [div_eq_mul_inv, mul_comm] using div_le_div_of_nonneg_right (hb z hz) (sq_nonneg r))
  rw [h, show 2 * Real.pi * r * (M / r^2) = 2 * Real.pi * (M/r) by field_simp] at hh
  exact le_of_mul_le_mul_left hh (by positivity : 0 < 2*Real.pi)

lemma oma_holo {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {F : ℂ → Y → ℂ}
    {B : Y → ℝ} {R : ℝ} (hR : 0 < R) (hB : Integrable B μ)
    (hm : ∀ z, AEStronglyMeasurable (F z) μ)
    (hd : ∀ᵐ y ∂μ, ∀ z ∈ Metric.ball (0 : ℂ) R, DifferentiableAt ℂ (fun w => F w y) z)
    (hb : ∀ᵐ y ∂μ, ∀ z ∈ Metric.ball (0 : ℂ) R, ‖F z y‖ ≤ B y) :
    AnalyticAt ℂ (fun z => ∫ y, F z y ∂μ) 0 := by
  apply (show AnalyticOnNhd ℂ (fun z => ∫ y, F z y ∂μ) (Metric.ball 0 (R/2)) from ?_) 0 (Metric.mem_ball_self (by positivity))
  apply DifferentiableOn.analyticOnNhd ?_ Metric.isOpen_ball
  intro c hc
  have hs : Metric.ball (0 : ℂ) (R/2) ∈ 𝓝 c := Metric.isOpen_ball.mem_nhds hc
  have hsub : ∀ z ∈ Metric.ball (0 : ℂ) (R/2), Metric.closedBall z (R/2) ⊆ Metric.ball 0 R := by
    intro z hz w hw
    simp only [Metric.mem_closedBall, Metric.mem_ball, dist_zero_right] at hz hw ⊢
    have ht := dist_triangle w z 0
    rw [dist_zero_right, dist_zero_right] at ht
    linarith
  have hdiff : ∀ᵐ y ∂μ, ∀ z ∈ Metric.ball (0 : ℂ) (R/2), HasDerivAt (fun w => F w y) (deriv (fun w => F w y) z) z := by
    filter_upwards [hd] with y hy z hz
    exact (hy z (hsub z hz (Metric.mem_closedBall_self (by positivity)))).hasDerivAt
  have hcI : Integrable (F c) μ := hB.mono' (hm c) (hb.mono fun y hy => hy c (hsub c hc (Metric.mem_closedBall_self (by positivity))))
  have hmeas : AEStronglyMeasurable (fun y => deriv (fun w => F w y) c) μ := by
    let t : ℕ → ℂ := fun k => k
    have ht : Tendsto (fun k => ‖t k‖) atTop atTop := by
      simpa [t] using (tendsto_natCast_atTop_atTop (R := ℝ))
    apply aestronglyMeasurable_of_tendsto_ae atTop (f := fun k y => t k * (F (c+(t k)⁻¹) y - F c y))
    · intro k
      exact aestronglyMeasurable_const.mul ((hm _).sub (hm c))
    · filter_upwards [hdiff] with y hy
      have hh := (hy c hc).hasFDerivAt.lim (1 : ℂ) ht
      simpa [smul_eq_mul] using hh
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs (Eventually.of_forall hm) hcI hmeas ?_ (hB.div_const (R/2)) hdiff).2.differentiableAt.differentiableWithinAt
  filter_upwards [hd, hb] with y hdy hby z hz
  exact oma_cauchy_bound (by positivity) (fun w hw => (hdy w (hsub z hz hw)).differentiableWithinAt)
    (fun w hw => hby w (hsub z hz (Metric.sphere_subset_closedBall hw)))

noncomputable def oma_q (w v : Plane) (z : ℂ) : ℂ := (‖w‖ : ℂ)^2 - (2 * (inner ℝ w v : ℝ) : ℂ) * z + (‖v‖ : ℂ)^2 * z^2

lemma oma_q_real (w v : Plane) (t : ℝ) : oma_q w v t = (‖w-t • v‖ : ℂ)^2 := by
  rw [← Complex.ofReal_pow, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  unfold oma_q
  push_cast
  ring

lemma oma_sqrt_sq {q : ℂ} (hq : q ≠ 0) : q.sqrt ^ 2 = q := by
  change (q ^ (2⁻¹ : ℂ)) ^ 2 = q
  rw [Complex.cpow_def_of_ne_zero hq, pow_two, ← Complex.exp_add, show Complex.log q * 2⁻¹ + Complex.log q * 2⁻¹ = Complex.log q by ring, Complex.exp_log hq]

lemma oma_sqrt_real (r : ℝ) (hr : 0 ≤ r) : ((r : ℂ)^2).sqrt = (r : ℂ) := by
  rw [← Complex.ofReal_pow]
  have hp : 0 ≤ r ^ 2 := sq_nonneg _
  have hh : (0 : ℂ) ≤ ((r^2 : ℝ) : ℂ) := by exact_mod_cast hp
  rw [Complex.sqrt_of_nonneg hh, Complex.ofReal_re, Real.sqrt_sq hr]

lemma oma_meas_sqrt : Measurable Complex.sqrt := by
  rw [show Complex.sqrt = (fun a : ℂ => (Real.sqrt ((‖a‖ + a.re) / 2) : ℂ) + (if 0 ≤ a.im then 1 else -1) * (Real.sqrt ((‖a‖ - a.re) / 2) : ℂ) * Complex.I) from funext fun _ => Complex.sqrt_eq_real_add_ite]
  apply Measurable.add (by fun_prop)
  apply Measurable.mul (by apply Measurable.mul; exacts [Measurable.ite (measurableSet_le measurable_const Complex.measurable_im) measurable_const measurable_const, by fun_prop]) measurable_const

lemma oma_q_bound (w v : Plane) (z : ℂ) (hk : ‖z‖ * ‖v‖ ≤ ‖w‖/8) :
    ‖oma_q w v z - (‖w‖ : ℂ)^2‖ ≤ 3 * ‖w‖ * (‖z‖ * ‖v‖) := by
  unfold oma_q
  rw [show (‖w‖ : ℂ)^2 - (2 * (inner ℝ w v : ℝ) : ℂ) * z + (‖v‖ : ℂ)^2 * z^2 - (‖w‖ : ℂ)^2 = -((2 * (inner ℝ w v : ℝ) : ℂ) * z) + (‖v‖ : ℂ)^2 * z^2 by ring]
  apply (norm_add_le _ _).trans
  have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  simp only [norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_norm, htwo]
  have hi : |inner ℝ w v| ≤ ‖w‖ * ‖v‖ := abs_real_inner_le_norm _ _
  have hk' : ‖z‖ * ‖v‖ ≤ ‖w‖ := by linarith [norm_nonneg w]
  nlinarith [mul_le_mul_of_nonneg_right hi (norm_nonneg z), mul_le_mul_of_nonneg_right hk' (show 0 ≤ ‖z‖ * ‖v‖ by positivity)]

lemma oma_q_control (w v : Plane) (z : ℂ) (hw : 0 < ‖w‖) (hk : ‖z‖ * ‖v‖ ≤ ‖w‖/8) (hk' : ‖z‖ * ‖v‖ ≤ 1/8) :
    ‖w‖^2/2 ≤ (oma_q w v z).re ∧ ‖(‖w‖ : ℂ) - (oma_q w v z).sqrt‖ ≤ 1 := by
  let q := oma_q w v z
  have hd : ‖q - (‖w‖ : ℂ)^2‖ ≤ 3 * ‖w‖ * (‖z‖ * ‖v‖) := oma_q_bound w v z hk
  have hh := (neg_le_abs (q - (‖w‖ : ℂ)^2).re).trans ((Complex.abs_re_le_norm _).trans hd)
  rw [Complex.sub_re, ← Complex.ofReal_pow, Complex.ofReal_re] at hh
  have hq : ‖w‖^2/2 ≤ q.re := by
    nlinarith [mul_le_mul_of_nonneg_left hk (norm_nonneg w)]
  have hq0 : q ≠ 0 := by
    intro he
    rw [he, Complex.zero_re] at hq
    nlinarith
  refine ⟨hq, ?_⟩
  have hre : 0 ≤ q.sqrt.re := by
    rw [Complex.sqrt_eq_real_add_ite]
    split_ifs <;> simp [Complex.add_re, Complex.mul_re] <;> positivity
  have hsum : ‖w‖ ≤ ‖(‖w‖ : ℂ) + q.sqrt‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    simp [Complex.add_re, hre]
  have hprod : ‖(‖w‖ : ℂ) - q.sqrt‖ * ‖((‖w‖ : ℂ) + q.sqrt)‖ ≤ 3 * ‖w‖ * (‖z‖ * ‖v‖) := by
    rw [← norm_mul, show ((‖w‖ : ℂ) - q.sqrt) * ((‖w‖ : ℂ) + q.sqrt) = (‖w‖ : ℂ)^2 - q.sqrt^2 by ring, oma_sqrt_sq hq0, norm_sub_rev]
    exact hd
  have hm := (mul_le_mul_of_nonneg_left hsum (norm_nonneg ((‖w‖ : ℂ) - q.sqrt))).trans hprod
  nlinarith [mul_le_mul_of_nonneg_left hk' (norm_nonneg w)]

noncomputable def oma_F (a v : Plane) (n : Plane → Plane) (b : Plane → ℝ) (z : ℂ) (y : Plane) : ℂ :=
  (b y : ℂ) * (1 - z * ((inner ℝ v (n y) / inner ℝ (y-a) (n y) : ℝ) : ℂ)) *
    ((‖y-a‖ : ℂ)^2 / oma_q (y-a) v z) * Complex.exp ((‖y-a‖ : ℂ) - (oma_q (y-a) v z).sqrt)

lemma oma_F_bound {a v : Plane} {n : Plane → Plane} {b : Plane → ℝ} {d : ℝ}
    (hd : 0 < d) {z : ℂ} {y : Plane} (hk : ‖z‖ * ‖v‖ ≤ d/8)
    (hN : ‖n y‖ = 1) (hD : d ≤ inner ℝ (y-a) (n y))
    (hq : ‖y-a‖^2/2 ≤ (oma_q (y-a) v z).re)
    (he : ‖(‖y-a‖ : ℂ) - (oma_q (y-a) v z).sqrt‖ ≤ 1) :
    ‖oma_F a v n b z y‖ ≤ (4 * Real.exp 1) * ‖b y‖ := by
  have hn : |inner ℝ v (n y)| ≤ ‖v‖ := by simpa [hN] using abs_real_inner_le_norm v (n y)
  have hden : 0 < inner ℝ (y-a) (n y) := hd.trans_le hD
  have hb : ‖1 - z * ((inner ℝ v (n y) / inner ℝ (y-a) (n y) : ℝ) : ℂ)‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hden, ← mul_div_assoc]
    have hk' : ‖z‖ * |inner ℝ v (n y)| ≤ inner ℝ (y-a) (n y) := by
      calc
        _ ≤ ‖z‖ * ‖v‖ := by gcongr
        _ ≤ _ := by linarith
    have hh := (div_le_one hden).2 hk'
    linarith
  have hq' := hq.trans (Complex.re_le_norm _)
  have hr : d ≤ ‖y-a‖ := by
    have h := real_inner_le_norm (y-a) (n y)
    simpa [hN] using hD.trans h
  have hq0 : 0 < ‖oma_q (y-a) v z‖ := by nlinarith
  have hc : ‖((‖y-a‖ : ℂ)^2 / oma_q (y-a) v z)‖ ≤ 2 := by
    rw [norm_div, norm_pow, Complex.norm_of_nonneg (norm_nonneg _)]
    exact (div_le_iff₀ hq0).2 (by linarith)
  have hf : ‖Complex.exp ((‖y-a‖ : ℂ) - (oma_q (y-a) v z).sqrt)‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans he)
  unfold oma_F
  simp only [norm_mul, Complex.norm_real]
  calc
    _ ≤ ‖b y‖ * 2 * 2 * Real.exp 1 := by gcongr
    _ = _ := by ring

lemma oma_F_diff (a v : Plane) (n : Plane → Plane) (b : Plane → ℝ) (y : Plane) (z : ℂ)
    (hq : 0 < (oma_q (y-a) v z).re) : DifferentiableAt ℂ (fun z => oma_F a v n b z y) z := by
  have hq0 : oma_q (y-a) v z ≠ 0 := by intro hh; rw [hh, Complex.zero_re] at hq; exact (lt_irrefl _ hq)
  have hs := Complex.differentiableAt_sqrt (Complex.mem_slitPlane_iff.mpr (Or.inl hq))
  have hp : DifferentiableAt ℂ (oma_q (y-a) v) z := by unfold oma_q; fun_prop
  have hs' : DifferentiableAt ℂ (fun w => (oma_q (y-a) v w).sqrt) z := hs.comp z hp
  unfold oma_F
  exact ((by fun_prop : DifferentiableAt ℂ (fun w : ℂ => (b y : ℂ) * (1 - w * ((inner ℝ v (n y) / inner ℝ (y-a) (n y) : ℝ) : ℂ))) z).mul ((differentiableAt_const _).div hp hq0)).mul (Complex.differentiableAt_exp.comp z ((differentiableAt_const _).sub hs'))

lemma oma_F_meas {μ : Measure Plane} (a v : Plane) (n : Plane → Plane) (b : Plane → ℝ)
    (hn : AEMeasurable n μ) (hb : AEStronglyMeasurable b μ) (z : ℂ) : AEStronglyMeasurable (oma_F a v n b z) μ := by
  apply AEMeasurable.aestronglyMeasurable
  have hnum : AEMeasurable (fun y => inner ℝ v (n y)) μ := (by fun_prop : Continuous (fun w : Plane => inner ℝ v w)).measurable.comp_aemeasurable hn
  have hw : AEMeasurable (fun y : Plane => y-a) μ := (by fun_prop : Continuous (fun y : Plane => y-a)).aemeasurable
  have hden : AEMeasurable (fun y => inner ℝ (y-a) (n y)) μ := ((by fun_prop : Continuous (fun p : Plane × Plane => inner ℝ p.1 p.2)).measurable).comp_aemeasurable (hw.prodMk hn)
  have hq : Measurable (fun y => oma_q (y-a) v z) := by unfold oma_q; fun_prop
  have hr : Measurable (fun y : Plane => (‖y-a‖ : ℂ)) := by fun_prop
  unfold oma_F
  exact (((Complex.continuous_ofReal.measurable.comp_aemeasurable hb.aemeasurable).mul (aemeasurable_const.sub (aemeasurable_const.mul (Complex.continuous_ofReal.measurable.comp_aemeasurable (hnum.div hden))))).mul (((hr.pow_const 2).div hq).aemeasurable)).mul ((Complex.continuous_exp.measurable.comp (hr.sub (oma_meas_sqrt.comp hq))).aemeasurable)

lemma oma_F_real (a v : Plane) (n : Plane → Plane) (f : Plane → ℝ) (t : ℝ) (y : Plane)
    (hya : y ≠ a) (hyt : y ≠ a+t • v) (hd : 0 < inner ℝ (y-a) (n y)) :
    oma_F a v n (hIntegrand n f a) t y = (hIntegrand n f (a+t • v) y : ℂ) := by
  have hvec : y-(a+t • v) = y-a-t • v := by abel
  have hi : inner ℝ (y-(a+t • v)) (n y) = inner ℝ (y-a) (n y) - t * inner ℝ v (n y) := by
    rw [hvec, inner_sub_left, real_inner_smul_left]
  have hr : ‖y-a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hya)
  have hs : ‖y-(a+t • v)‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyt)
  unfold oma_F
  rw [oma_q_real, oma_sqrt_real _ (norm_nonneg _), ← hvec, oma_kernel n f a y hya, oma_kernel n f (a+t • v) y hyt, hi]
  have he : Real.exp (-‖y-a‖) / ‖y-a‖^2 * inner ℝ (y-a) (n y) * f y *
      (1 - t * (inner ℝ v (n y) / inner ℝ (y-a) (n y))) * (‖y-a‖^2 / ‖y-(a+t • v)‖^2) *
      Real.exp (‖y-a‖ - ‖y-(a+t • v)‖) = Real.exp (-‖y-(a+t • v)‖) / ‖y-(a+t • v)‖^2 *
      (inner ℝ (y-a) (n y) - t * inner ℝ v (n y)) * f y := by
    rw [Real.exp_sub, Real.exp_neg, Real.exp_neg]
    field_simp [Real.exp_ne_zero, hr, hs, hd.ne']
  exact_mod_cast he

lemma oma_restrict_analytic {F : ℂ → ℂ} (ha : AnalyticAt ℂ F 0) : AnalyticAt ℝ (fun t : ℝ => (F (t : ℂ)).re) 0 := by
  have hh : AnalyticAt ℝ F (Complex.ofRealCLM 0) := by simpa using ha.restrictScalars (𝕜 := ℝ)
  have hcomp := hh.compContinuousLinearMap
  change AnalyticAt ℝ (Complex.reCLM ∘ (F ∘ Complex.ofRealCLM)) 0
  exact (Complex.reCLM.analyticAt (F 0)).comp (f := F ∘ Complex.ofRealCLM) hcomp

lemma oma_analytic_line {Ω : Set Plane} (ho : IsOpen Ω) (n : Plane → Plane)
    (hn : AEMeasurable n (boundaryMeasure Ω))
    (hs : ∀ᵐ y ∂(boundaryMeasure Ω), ‖n y‖ = 1 ∧ ∀ z ∈ Ω, inner ℝ (z-y) (n y) ≤ 0)
    (f u : Plane → ℝ) (hi : ∀ x ∈ Ω, Integrable (hIntegrand n f x) (boundaryMeasure Ω))
    (hu : ∀ x ∈ Ω, u x = ∫ y, hIntegrand n f x y ∂(boundaryMeasure Ω))
    (a : Plane) (ha : a ∈ Ω) (v : Plane) : AnalyticAt ℝ (fun t : ℝ => u (a+t • v)) 0 := by
  let μ := boundaryMeasure Ω
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho a ha
  let d := min (ε/2) 1
  have hd : 0 < d := lt_min (by positivity) zero_lt_one
  have hd1 : d ≤ 1 := min_le_right _ _
  have hball' : Metric.ball a (2*d) ⊆ Ω := (Metric.ball_subset_ball (by linarith [min_le_left (ε/2) 1])).trans hball
  let R := d / (8 * (‖v‖+1))
  have hR : 0 < R := by dsimp [R]; positivity
  let b := hIntegrand n f a
  let F := oma_F a v n b
  have hI : Integrable b μ := hi a ha
  have hdata : ∀ᵐ y ∂μ, ‖n y‖ = 1 ∧ d ≤ inner ℝ (y-a) (n y) := by
    filter_upwards [hs] with y hy
    exact ⟨hy.1, oma_support hd hball' hy.1 hy.2⟩
  have hcontrol : ∀ᵐ y ∂μ, ∀ z ∈ Metric.ball (0 : ℂ) R,
      0 < (oma_q (y-a) v z).re ∧ ‖F z y‖ ≤ (4 * Real.exp 1) * ‖b y‖ := by
    filter_upwards [hdata] with y hy z hz
    have hr : d ≤ ‖y-a‖ := by
      simpa [hy.1] using hy.2.trans (real_inner_le_norm (y-a) (n y))
    have hz' : ‖z‖ ≤ R := by simpa [dist_zero_right] using (le_of_lt (show dist z 0 < R from hz))
    have hrv : R * (‖v‖ + 1) = d/8 := by dsimp [R]; field_simp
    have hk : ‖z‖ * ‖v‖ ≤ d/8 := by
      calc
        _ ≤ R * (‖v‖+1) := by gcongr; linarith
        _ = _ := hrv
    obtain ⟨hq, he⟩ := oma_q_control (y-a) v z (hd.trans_le hr) (by linarith) (by linarith)
    exact ⟨(div_pos (pow_pos (hd.trans_le hr) 2) (by norm_num : (0:ℝ)<2)).trans_le hq, oma_F_bound hd hk hy.1 hy.2 hq he⟩
  have hana : AnalyticAt ℂ (fun z => ∫ y, F z y ∂μ) 0 :=
    oma_holo hR (hI.norm.const_mul (4 * Real.exp 1)) (oma_F_meas a v n b hn hI.aestronglyMeasurable)
      (hcontrol.mono (fun y hy z hz => oma_F_diff a v n b y z (hy z hz).1))
      (hcontrol.mono (fun y hy z hz => (hy z hz).2))
  apply (oma_restrict_analytic hana).congr
  have hl : Continuous (fun t : ℝ => a+t • v) := by fun_prop
  have ha' : a + (0 : ℝ) • v ∈ Ω := by simpa using ha
  have hmem : ∀ᶠ t : ℝ in 𝓝 0, a+t • v ∈ Ω := hl.continuousAt (ho.mem_nhds ha')
  have hfront : ∀ᵐ y ∂μ, y ∈ frontier Ω := ae_restrict_mem isClosed_frontier.measurableSet
  have hne : ∀ {x y : Plane}, x ∈ Ω → y ∈ frontier Ω → y ≠ x := by
    intro x y hx hy he
    subst y
    rw [frontier, ho.interior_eq] at hy
    exact hy.2 hx
  filter_upwards [hmem] with t ht
  have hEq : F (t : ℂ) =ᵐ[μ] fun y => (hIntegrand n f (a+t • v) y : ℂ) := by
    filter_upwards [hdata, hfront] with y hy hy'
    exact oma_F_real a v n f t y (hne ha hy') (hne ht hy') (hd.trans_le hy.2)
  rw [integral_congr_ae hEq, integral_complex_ofReal, Complex.ofReal_re, hu _ ht]

lemma oma_local_to_global {Ω : Set Plane} {u : Plane → ℝ}
    (h : ∀ a ∈ Ω, ∀ v : Plane, AnalyticAt ℝ (fun t : ℝ => u (a+t • v)) 0)
    (hc : Convex ℝ Ω) {V : Set Plane} (hv : IsOpen V) (hV : V.Nonempty) (hs : V ⊆ Ω)
    (hz : ∀ x ∈ V, u x = 0) (x : Plane) (hx : x ∈ Ω) : u x = 0 := by
  obtain ⟨a, ha⟩ := hV
  let v := x-a
  let l : ℝ → Plane := fun t => a + t • v
  have hl : Continuous l := by fun_prop
  have h0 : l 0 = a := by simp [l]
  have h1 : l 1 = x := by simp [l, v]
  have hpath : ∀ t ∈ Icc (0 : ℝ) 1, l t ∈ Ω := by
    intro t ht
    have he : l t = (1-t) • a + t • x := by dsimp [l, v]; module
    rw [he]
    exact hc (hs ha) hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hana : AnalyticOnNhd ℝ (u ∘ l) (Icc (0 : ℝ) 1) := by
    intro t ht
    have hh := h (l t) (hpath t ht) v
    have hh' : AnalyticAt ℝ (fun s : ℝ => s-t) t := by fun_prop
    have he : (fun s : ℝ => u (l t + s • v)) ∘ (fun s : ℝ => s-t) = u ∘ l := by
      funext s
      change u ((a + t • v) + (s-t) • v) = u (a + s • v)
      congr 1
      module
    rw [← he]
    exact hh.comp_of_eq hh' (sub_self t)
  have hz' : u ∘ l =ᶠ[𝓝 0] 0 := by
    have hmem : l 0 ∈ V := h0 ▸ ha
    filter_upwards [hl.continuousAt (hv.mem_nhds hmem)] with t ht
    exact hz (l t) ht
  have he := hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_Icc (0 : ℝ) 1).isPreconnected (left_mem_Icc.mpr zero_le_one) hz'
  simpa [Function.comp_apply, h1] using he (right_mem_Icc.mpr zero_le_one)

end OMA.S_mo_370046

open OMA.S_mo_370046

theorem OMA.solution : type_of% @OMA.S_mo_370046.main := by
  intro Ω ho hc hΩ n hn hs f u hi hu V hv hV hsub hz x hx
  exact oma_local_to_global (oma_analytic_line ho n hn hs f u hi hu) hc hv hV hsub hz x hx