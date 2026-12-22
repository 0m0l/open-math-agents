import OMAStatements.S_mo_138278

open MeasureTheory Set Filter Topology Real
open scoped FourierTransform ContDiff InnerProductSpace

namespace OMA.Aux

lemma gauss (t : ℝ) (ht : 0 < t) (v : ℂ) :
    ∫ p : ℂ, Complex.exp (-(t:ℂ) * ‖p‖ ^ 2 + Complex.I * ⟪v, p⟫_ℝ) =
      (π / t : ℂ) * Complex.exp (-(‖v‖ ^ 2 / (4 * t) : ℝ)) := by
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by simpa using ht)]
  simp only [Complex.finrank_real_complex]
  norm_num
  ring_nf
  simp

lemma exp_Ioi (c : ℝ) (hc : 0 < c) : ∫ t in Ioi (0:ℝ), Real.exp (-(c * t)) = 1 / c := by
  have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) one_pos hc
  simpa using this


/-- Frullani kernel. -/
noncomputable def gk (a b t : ℝ) : ℝ := t⁻¹ * (Real.exp (-a / t) - Real.exp (-b / t))

lemma gk_nonneg {a b t : ℝ} (hab : a ≤ b) (ht : 0 < t) : 0 ≤ gk a b t := by
  unfold gk
  apply mul_nonneg (inv_nonneg.2 ht.le)
  rw [sub_nonneg]
  apply Real.exp_le_exp.2
  exact div_le_div_of_nonneg_right (by linarith) ht.le

lemma gk_le {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t) :
    gk a b t ≤ 2 * (1 / a + (b - a)) * (1 + t ^ 2)⁻¹ := by
  unfold gk
  have h1 : Real.exp (-a / t) ≤ t / a := by
    have := Real.add_one_le_exp (a / t)
    have hpos : 0 < a / t := div_pos ha ht
    rw [show -a / t = -(a / t) by ring, Real.exp_neg]
    rw [show t / a = (a / t)⁻¹ by field_simp]
    exact inv_anti₀ hpos (by linarith)
  have h2 : Real.exp (-a / t) - Real.exp (-b / t) ≤ (b - a) / t := by
    have e : Real.exp (-b / t) = Real.exp (-a / t) * Real.exp (-((b - a) / t)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 := Real.add_one_le_exp (-((b - a) / t))
    have h4 : Real.exp (-a / t) ≤ 1 := by
      rw [Real.exp_le_one_iff]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) ht.le
    have h5 : 0 ≤ Real.exp (-a / t) := (Real.exp_pos _).le
    rw [e]
    have : 0 ≤ 1 - Real.exp (-((b - a) / t)) := by
      rw [sub_nonneg, Real.exp_le_one_iff]
      exact neg_nonpos.2 (div_nonneg (by linarith) ht.le)
    nlinarith
  have hD : 0 ≤ Real.exp (-a / t) - Real.exp (-b / t) := by
    rw [sub_nonneg]; apply Real.exp_le_exp.2
    exact div_le_div_of_nonneg_right (by linarith) ht.le
  have hpos : 0 < 1 + t ^ 2 := by positivity
  rw [← div_eq_inv_mul, ← div_eq_mul_inv, div_le_div_iff₀ ht hpos]
  rcases le_total t 1 with h | h
  · have : Real.exp (-a / t) - Real.exp (-b / t) ≤ t / a := by
      linarith [(Real.exp_pos (-b / t)).le]
    have hta : t / a * a = t := by field_simp
    have : (Real.exp (-a / t) - Real.exp (-b / t)) * a ≤ t := by
      calc _ ≤ t / a * a := by gcongr
        _ = t := hta
    have hba : 0 ≤ b - a := by linarith
    have : 2 * (1 / a + (b - a)) * t = 2 * t / a + 2 * (b - a) * t := by ring
    rw [this]
    have h6 : (Real.exp (-a / t) - Real.exp (-b / t)) * (1 + t ^ 2) ≤ 2 * t / a := by
      rw [le_div_iff₀ ha]
      nlinarith
    nlinarith [mul_nonneg hba ht.le]
  · have h7 : (Real.exp (-a / t) - Real.exp (-b / t)) * t ≤ b - a := by
      have := mul_le_mul_of_nonneg_right h2 ht.le
      rwa [div_mul_cancel₀ _ ht.ne'] at this
    have h8 : 0 ≤ 1 / a := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h7 (show 0 ≤ 1 + t ^ 2 by positivity)]

lemma gk_meas (a b : ℝ) : Measurable (gk a b) := by
  unfold gk; fun_prop

lemma gk_int_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : IntegrableOn (gk a b) (Ioi 0) := by
  refine Integrable.mono' ((integrable_inv_one_add_sq.const_mul (2 * (1 / a + (b - a)))).integrableOn)
    (gk_meas a b).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_)
  rw [Real.norm_of_nonneg (gk_nonneg hab ht)]
  exact gk_le ha hab ht

lemma gk_integral_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in Ioi 0, gk a b t = Real.log b - Real.log a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hf : LocallyIntegrableOn (fun x : ℝ => Real.exp (-1 / x)) (Ioi 0) := by
    apply ContinuousOn.locallyIntegrableOn _ measurableSet_Ioi
    apply ContinuousOn.rexp
    exact ContinuousOn.div continuousOn_const continuousOn_id (fun x hx => ne_of_gt hx)
  have hL : Tendsto (fun x : ℝ => Real.exp (-1 / x)) (𝓝[>] 0) (𝓝 0) := by
    have := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero)
    refine this.congr (fun x => ?_)
    simp [neg_div]
  have hR : Tendsto (fun x : ℝ => Real.exp (-1 / x)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun x : ℝ => -1 / x) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds tendsto_id
    have := (Real.continuous_exp.tendsto 0).comp h0
    simpa [Function.comp_def] using this
  have key : ∀ x : ℝ, x⁻¹ • (Real.exp (-1 / (a⁻¹ * x)) - Real.exp (-1 / (b⁻¹ * x))) = gk a b x := by
    intro x
    unfold gk
    rw [smul_eq_mul, div_mul_eq_div_div, div_mul_eq_div_div, div_inv_eq_mul, div_inv_eq_mul,
      neg_one_mul, neg_one_mul]
  have hint : IntegrableOn (fun x : ℝ => x⁻¹ • (Real.exp (-1 / (a⁻¹ * x)) - Real.exp (-1 / (b⁻¹ * x))))
      (Ioi 0) := by
    simp_rw [key]; exact gk_int_le ha hab
  have := Frullani.integral_Ioi_eq hf (inv_pos.2 ha) (inv_pos.2 hb) hL hR hint
  simp_rw [key] at this
  rw [this, smul_eq_mul, div_inv_eq_mul, inv_mul_eq_div, Real.log_div ha.ne' hb.ne']
  ring

lemma gk_swap (a b : ℝ) : gk b a = fun t => - gk a b t := by
  funext t; unfold gk; ring

lemma gk_int {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IntegrableOn (gk a b) (Ioi 0) := by
  rcases le_total a b with h | h
  · exact gk_int_le ha h
  · have := (gk_int_le hb h).neg
    rw [gk_swap b a]
    exact this

lemma gk_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Ioi 0, gk a b t = Real.log b - Real.log a := by
  rcases le_total a b with h | h
  · exact gk_integral_le ha h
  · have := gk_integral_le hb h
    rw [gk_swap b a, integral_neg]
    linarith

lemma gk_integral_norm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Ioi 0, ‖gk a b t‖ = |Real.log b - Real.log a| := by
  rcases le_total a b with h | h
  · rw [setIntegral_congr_fun measurableSet_Ioi (g := gk a b)
      (fun t ht => Real.norm_of_nonneg (gk_nonneg h ht)), gk_integral ha hb,
      abs_of_nonneg (by linarith [Real.log_le_log ha h])]
  · rw [setIntegral_congr_fun measurableSet_Ioi (g := gk b a)
      (fun t ht => by rw [gk_swap b a, norm_neg]; exact Real.norm_of_nonneg (gk_nonneg h ht)),
      gk_integral hb ha, abs_of_nonpos (by linarith [Real.log_le_log hb h])]
    ring

lemma gauss_int (t : ℝ) (ht : 0 < t) : Integrable (fun p : ℂ => Real.exp (-(t * ‖p‖ ^ 2))) := by
  have := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ) (b := (t:ℂ))
    (by simpa using ht) 0 0).norm
  refine this.congr (Eventually.of_forall (fun p => ?_))
  simp [Complex.norm_exp, ← Complex.ofReal_pow]

lemma swap_nonneg {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    (h : α → β → ℝ) (hm : StronglyMeasurable (Function.uncurry h)) (hpos : ∀ a b, 0 ≤ h a b)
    (h1 : ∀ᵐ a ∂μ, Integrable (h a) ν) (h2 : ∀ᵐ b ∂ν, Integrable (fun a => h a b) μ) :
    ∫ a, ∫ b, h a b ∂ν ∂μ = ∫ b, ∫ a, h a b ∂μ ∂ν := by
  have m1 : StronglyMeasurable (fun a => ∫ b, h a b ∂ν) := hm.integral_prod_right
  have hm' : StronglyMeasurable (Function.uncurry (fun b a => h a b)) := by
    have := hm.comp_measurable measurable_swap
    exact this
  have m2 : StronglyMeasurable (fun b => ∫ a, h a b ∂μ) := hm'.integral_prod_right
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall
      (fun a => integral_nonneg (fun b => hpos a b))) m1.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall
      (fun b => integral_nonneg (fun a => hpos a b))) m2.aestronglyMeasurable]
  congr 1
  rw [lintegral_congr_ae (h1.mono (fun a ha => ofReal_integral_eq_lintegral_ofReal ha
      (Eventually.of_forall (fun b => hpos a b)))),
    lintegral_congr_ae (h2.mono (fun b hb => ofReal_integral_eq_lintegral_ofReal hb
      (Eventually.of_forall (fun a => hpos a b))))]
  exact lintegral_lintegral_swap (hm.measurable.ennreal_ofReal.aemeasurable)

lemma normsq_F (f : ℂ → ℝ) (p : ℂ) :
    (((‖𝓕 (fun z : ℂ => (f z : ℂ)) (p / (2 * π))‖ ^ 2 : ℝ)) : ℂ) =
      ∫ x : ℂ × ℂ, ((f x.1 * f x.2 : ℝ) : ℂ) * Complex.exp (Complex.I * ⟪x.2 - x.1, p⟫_ℝ) := by
  rw [Complex.sq_norm, ← Complex.mul_conj, Real.fourier_eq', ← integral_conj]
  rw [← integral_prod_mul (μ := (volume : Measure ℂ)) (ν := (volume : Measure ℂ))]
  congr 1
  funext x
  simp only [smul_eq_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  rw [show ∀ a b c d : ℂ, a * b * (c * d) = (b * d) * (a * c) from fun a b c d => by ring,
    ← Complex.exp_add]
  push_cast
  congr 2
  have hq : ∀ y : ℂ, ⟪y, p / (2 * π)⟫_ℝ = (2 * π)⁻¹ * ⟪y, p⟫_ℝ := by
    intro y
    rw [show p / (2 * (π : ℂ)) = ((2 * π)⁻¹ : ℝ) • p by rw [Complex.real_smul]; push_cast; ring,
      real_inner_smul_right]
  rw [inner_sub_left, hq, hq]
  push_cast
  field_simp
  simp only [Complex.conj_I]
  ring

lemma I_eq (f : ℂ → ℝ) (hfc : Continuous f) (hfi : Integrable f) (t : ℝ) (ht : 0 < t) :
    ∫ p : ℂ, ‖𝓕 (fun z : ℂ => (f z : ℂ)) (p / (2 * π))‖ ^ 2 * Real.exp (-(t * ‖p‖ ^ 2)) =
      π / t * ∫ x : ℂ × ℂ, f x.1 * f x.2 * Real.exp (-(‖x.1 - x.2‖ ^ 2 / (4 * t))) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_mul, ← integral_complex_ofReal,
    ← integral_const_mul]
  let G : ℂ → ℂ × ℂ → ℂ := fun p x =>
    ((f x.1 * f x.2 : ℝ) : ℂ) * Complex.exp (-(t:ℂ) * ‖p‖ ^ 2 + Complex.I * ⟪x.2 - x.1, p⟫_ℝ)
  have hG : ∀ p : ℂ, (((‖𝓕 (fun z : ℂ => (f z : ℂ)) (p / (2 * π))‖ ^ 2 *
      Real.exp (-(t * ‖p‖ ^ 2)) : ℝ)) : ℂ) = ∫ x, G p x := by
    intro p
    rw [Complex.ofReal_mul, normsq_F f p, ← integral_mul_const]
    congr 1; funext x
    rw [Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
    show _ = ((f x.1 * f x.2 : ℝ) : ℂ) * Complex.exp (-(t:ℂ) * ‖p‖ ^ 2 + Complex.I * ⟪x.2 - x.1, p⟫_ℝ)
    push_cast
    ring_nf
  simp_rw [hG]
  have hint : Integrable (Function.uncurry G) ((volume : Measure ℂ).prod (volume : Measure (ℂ × ℂ))) := by
    refine Integrable.mono' ((gauss_int t ht).mul_prod (hfi.norm.mul_prod hfi.norm)) ?_ ?_
    · apply Continuous.aestronglyMeasurable
      show Continuous (fun y : ℂ × (ℂ × ℂ) => ((f y.2.1 * f y.2.2 : ℝ) : ℂ) * Complex.exp (-(t:ℂ) * ‖y.1‖ ^ 2 + Complex.I * ⟪y.2.2 - y.2.1, y.1⟫_ℝ))
      fun_prop
    · refine Eventually.of_forall (fun y => ?_)
      show ‖((f y.2.1 * f y.2.2 : ℝ) : ℂ) * Complex.exp (-(t:ℂ) * ‖y.1‖ ^ 2 + Complex.I * ⟪y.2.2 - y.2.1, y.1⟫_ℝ)‖ ≤ _
      simp only [norm_mul, Complex.norm_real, Complex.norm_exp]
      rw [mul_comm]
      gcongr
      simp [← Complex.ofReal_pow]
  rw [integral_integral_swap hint]
  congr 1; funext x
  show ∫ p : ℂ, ((f x.1 * f x.2 : ℝ) : ℂ) * Complex.exp (-(t:ℂ) * ‖p‖ ^ 2 + Complex.I * ⟪x.2 - x.1, p⟫_ℝ) = _
  rw [integral_const_mul, gauss t ht]
  push_cast
  rw [norm_sub_rev]
  ring

lemma F_cont (f : ℂ → ℝ) (hfi : Integrable f) : Continuous (𝓕 (fun z : ℂ => (f z : ℂ))) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner
    hfi.ofReal

lemma F_bound (f : ℂ → ℝ) (q : ℂ) : ‖𝓕 (fun z : ℂ => (f z : ℂ)) q‖ ≤ ∫ z, ‖f z‖ := by
  rw [Real.fourier_eq]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; funext z
  simp

lemma diag_null : ∀ᵐ x : ℂ × ℂ ∂((volume : Measure ℂ).prod (volume : Measure ℂ)), x.1 ≠ x.2 := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  apply Measure.measure_prod_null_of_ae_null (measurableSet_eq_fun measurable_fst measurable_snd)
  refine Eventually.of_forall (fun z => ?_)
  have : Prod.mk z ⁻¹' {x : ℂ × ℂ | x.1 = x.2} = {z} := by
    ext w; simp [eq_comm]
  simp only [Pi.zero_apply]
  rw [this, measure_singleton]

lemma log_int_ball (r : ℝ) : IntegrableOn (fun y : ℂ => Real.log ‖y‖) (Metric.ball 0 r) := by
  have h := (integrableOn_fun_norm_addHaar (E := ℂ) (μ := volume) (f := Real.log) (r := r)).2
  apply h
  simp only [Complex.finrank_real_complex, smul_eq_mul]
  norm_num
  exact (Real.continuous_mul_log.integrableOn_Icc (a := 0) (b := r)).mono_set Ioo_subset_Icc_self

lemma log_int (f : ℂ → ℝ) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    Integrable (fun x : ℂ × ℂ => f x.1 * f x.2 * Real.log ‖x.1 - x.2‖)
      ((volume : Measure ℂ).prod (volume : Measure ℂ)) := by
  obtain ⟨R, hR, hRf⟩ := hfs.exists_pos_le_norm
  obtain ⟨M, hM⟩ := hfc.bounded_above_of_compact_support hfs
  have hfi : Integrable f := hfc.integrable_of_hasCompactSupport hfs
  have hfm : Measurable f := hfc.measurable
  set g : ℂ → ℝ := (Metric.ball (0:ℂ) (2 * R)).indicator (fun y => Real.log ‖y‖) with hg
  have hgi : Integrable g := (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2
    (log_int_ball _)
  have hconv := Integrable.convolution_integrand (L := ContinuousLinearMap.mul ℝ ℝ)
    (μ := (volume : Measure ℂ)) (ν := (volume : Measure ℂ)) hfi.norm hgi.norm
  refine Integrable.mono' (hconv.const_mul M) (by fun_prop : Measurable _).aestronglyMeasurable ?_
  refine Eventually.of_forall (fun x => ?_)
  simp only [ContinuousLinearMap.mul_apply', norm_mul]
  by_cases h1 : R ≤ ‖x.1‖
  · rw [hRf _ h1]; simp only [norm_zero, zero_mul]; 
    have := (norm_nonneg (f x.1)).trans (hM x.1)
    positivity
  by_cases h2 : R ≤ ‖x.2‖
  · rw [hRf _ h2]; simp only [norm_zero, zero_mul, mul_zero]
    have := (norm_nonneg (f x.1)).trans (hM x.1)
    positivity
  rw [not_le] at h1 h2
  have hin : x.1 - x.2 ∈ Metric.ball (0:ℂ) (2 * R) := by
    rw [mem_ball_zero_iff]
    calc ‖x.1 - x.2‖ ≤ ‖x.1‖ + ‖x.2‖ := norm_sub_le _ _
      _ < 2 * R := by linarith
  rw [hg, indicator_of_mem hin]
  have := hM x.1
  have h0 : 0 ≤ ‖f x.2‖ * ‖Real.log ‖x.1 - x.2‖‖ := by positivity
  nlinarith

lemma log_id {r : ℝ} (hr : 0 < r) : Real.log (1 / 4) - Real.log (r ^ 2 / 4) = -2 * Real.log r := by
  rw [Real.log_div (by positivity : r ^ 2 ≠ 0) (by norm_num : (4:ℝ) ≠ 0), Real.log_pow,
    Real.log_div one_ne_zero (by norm_num), Real.log_one]
  push_cast; ring

lemma Phi_int (f : ℂ → ℝ) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    Integrable (fun y : ℝ × (ℂ × ℂ) => f y.2.1 * f y.2.2 * gk (‖y.2.1 - y.2.2‖ ^ 2 / 4) (1 / 4) y.1)
      ((volume.restrict (Ioi (0:ℝ))).prod ((volume : Measure ℂ).prod (volume : Measure ℂ))) := by
  have hfm : Measurable f := hfc.measurable
  rw [integrable_prod_iff' (by unfold gk; fun_prop : Measurable _).aestronglyMeasurable]
  constructor
  · filter_upwards [diag_null] with x hx
    have ha : 0 < ‖x.1 - x.2‖ ^ 2 / 4 := by
      have := norm_pos_iff.2 (sub_ne_zero.2 hx); positivity
    exact (gk_int ha (by norm_num)).const_mul _
  · refine ((log_int f hfc hfs).norm.const_mul 2).congr ?_
    filter_upwards [diag_null] with x hx
    have hr := norm_pos_iff.2 (sub_ne_zero.2 hx)
    have ha : 0 < ‖x.1 - x.2‖ ^ 2 / 4 := by positivity
    simp only [norm_mul]
    rw [integral_const_mul, gk_integral_norm ha (by norm_num), log_id hr]
    simp only [Real.norm_eq_abs, abs_mul]
    rw [abs_of_neg (by norm_num : (-2:ℝ) < 0)]
    ring

end OMA.Aux

open OMA.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_138278.main := by
  intro f hf hfs hf0
  have hfc : Continuous f := hf.continuous
  have hfi : Integrable f := hfc.integrable_of_hasCompactSupport hfs
  have hfm : Measurable f := hfc.measurable
  set F := 𝓕 (fun z : ℂ => (f z : ℂ)) with hF
  have hFc : Continuous F := F_cont f hfi
  let h : ℂ → ℝ → ℝ := fun p t => 1 / (4 * π ^ 2) * (‖F (p / (2 * π))‖ ^ 2 * Real.exp (-(t * ‖p‖ ^ 2)))
  let Φ : ℝ → ℂ × ℂ → ℝ := fun t x => f x.1 * f x.2 * gk (‖x.1 - x.2‖ ^ 2 / 4) (1 / 4) t
  have s1 : ∫ p, ‖OMA.S_mo_138278.fourierHat f p / p‖ ^ 2 = ∫ p, ∫ t in Ioi 0, h p t := by
    apply integral_congr_ae
    have : ∀ᵐ p : ℂ, p ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [this] with p hp
    have hp2 : 0 < ‖p‖ ^ 2 := by have := norm_pos_iff.2 hp; positivity
    have he : ∫ t in Ioi 0, Real.exp (-(t * ‖p‖ ^ 2)) = 1 / ‖p‖ ^ 2 := by
      simp_rw [mul_comm _ (‖p‖ ^ 2)]; exact exp_Ioi _ hp2
    show _ = ∫ t in Ioi 0, 1 / (4 * π ^ 2) * (‖F (p / (2 * π))‖ ^ 2 * Real.exp (-(t * ‖p‖ ^ 2)))
    rw [integral_const_mul, integral_const_mul, he]
    unfold OMA.S_mo_138278.fourierHat
    rw [norm_div, norm_div]
    have hn : ‖(2 * (π : ℂ))‖ = 2 * π := by simp [abs_of_pos pi_pos]
    rw [hn, ← hF]
    have := norm_pos_iff.2 hp
    have := pi_pos
    field_simp
    ring
  have s2 : ∫ p, ∫ t in Ioi 0, h p t = ∫ t in Ioi 0, ∫ p, h p t := by
    apply swap_nonneg h
    · apply Continuous.stronglyMeasurable
      show Continuous (fun y : ℂ × ℝ => 1 / (4 * π ^ 2) *
        (‖F (y.1 / (2 * π))‖ ^ 2 * Real.exp (-(y.2 * ‖y.1‖ ^ 2))))
      fun_prop
    · intro a b; positivity
    · have : ∀ᵐ p : ℂ, p ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [this] with p hp
      have hp2 : 0 < ‖p‖ ^ 2 := by have := norm_pos_iff.2 hp; positivity
      have := ((exp_neg_integrableOn_Ioi 0 hp2).const_mul (‖F (p / (2 * π))‖ ^ 2)).const_mul
        (1 / (4 * π ^ 2))
      refine this.congr (Eventually.of_forall (fun t => ?_))
      show _ = 1 / (4 * π ^ 2) * (‖F (p / (2 * π))‖ ^ 2 * Real.exp (-(t * ‖p‖ ^ 2)))
      ring_nf
    · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_)
      have hB := F_bound f
      refine Integrable.mono' ((gauss_int t ht).const_mul
        (1 / (4 * π ^ 2) * (∫ z, ‖f z‖) ^ 2)) ?_ (Eventually.of_forall (fun p => ?_))
      · apply Continuous.aestronglyMeasurable
        show Continuous (fun p : ℂ => 1 / (4 * π ^ 2) *
          (‖F (p / (2 * π))‖ ^ 2 * Real.exp (-(t * ‖p‖ ^ 2))))
        fun_prop
      · show ‖1 / (4 * π ^ 2) * (‖F (p / (2 * π))‖ ^ 2 * Real.exp (-(t * ‖p‖ ^ 2)))‖ ≤ _
        rw [Real.norm_of_nonneg (by positivity)]
        have h1 : ‖F (p / (2 * π))‖ ^ 2 ≤ (∫ z, ‖f z‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hB _) 2
        have h2 : 0 ≤ Real.exp (-(t * ‖p‖ ^ 2)) := (Real.exp_pos _).le
        have h3 : 0 ≤ 1 / (4 * π ^ 2) := by positivity
        calc _ = 1 / (4 * π ^ 2) * (‖F (p / (2 * π))‖ ^ 2 * Real.exp (-(t * ‖p‖ ^ 2))) := rfl
          _ ≤ 1 / (4 * π ^ 2) * ((∫ z, ‖f z‖) ^ 2 * Real.exp (-(t * ‖p‖ ^ 2))) := by gcongr
          _ = _ := by ring
  have hz : ∫ x : ℂ × ℂ, f x.1 * f x.2 = 0 := by
    rw [Measure.volume_eq_prod, integral_prod_mul]; simp [hf0]
  have hff : Integrable (fun x : ℂ × ℂ => f x.1 * f x.2) := hfi.mul_prod hfi
  have s3 : ∀ t ∈ Ioi (0:ℝ), ∫ p, h p t = 1 / (4 * π) * ∫ x : ℂ × ℂ, Φ t x := by
    intro t ht
    have ht' : (0:ℝ) < t := ht
    show ∫ p, 1 / (4 * π ^ 2) * (‖F (p / (2 * π))‖ ^ 2 * Real.exp (-(t * ‖p‖ ^ 2))) = _
    rw [integral_const_mul, I_eq f hfc hfi t ht']
    have hE : Integrable (fun x : ℂ × ℂ => f x.1 * f x.2 * Real.exp (-(‖x.1 - x.2‖ ^ 2 / (4 * t)))) := by
      refine hff.norm.mono' (by fun_prop : Measurable _).aestronglyMeasurable
        (Eventually.of_forall (fun x => ?_))
      rw [norm_mul (f x.1 * f x.2), Real.norm_of_nonneg (Real.exp_pos _).le]
      apply mul_le_of_le_one_right (norm_nonneg _)
      rw [Real.exp_le_one_iff]
      have : 0 ≤ ‖x.1 - x.2‖ ^ 2 / (4 * t) := by positivity
      linarith
    have : (fun x => Φ t x) = fun x : ℂ × ℂ => t⁻¹ * (f x.1 * f x.2 *
        Real.exp (-(‖x.1 - x.2‖ ^ 2 / (4 * t)))) - (t⁻¹ * Real.exp (-(1 / 4) / t)) * (f x.1 * f x.2) := by
      funext x
      simp only [Φ, gk]
      rw [show -(‖x.1 - x.2‖ ^ 2 / 4) / t = -(‖x.1 - x.2‖ ^ 2 / (4 * t)) by ring]
      ring
    rw [this, integral_sub (hE.const_mul _) (hff.const_mul _), integral_const_mul,
      integral_const_mul, hz]
    have := pi_pos
    field_simp
    ring
  have s4 : ∀ᵐ x : ℂ × ℂ, ∫ t in Ioi 0, Φ t x = -2 * (f x.1 * f x.2 * Real.log ‖x.1 - x.2‖) := by
    have := diag_null
    rw [← Measure.volume_eq_prod] at this
    filter_upwards [this] with x hx
    have hr := norm_pos_iff.2 (sub_ne_zero.2 hx)
    have ha : 0 < ‖x.1 - x.2‖ ^ 2 / 4 := by positivity
    simp only [Φ]
    rw [integral_const_mul, gk_integral ha (by norm_num), log_id hr]
    ring
  have hΦ := Phi_int f hfc hfs
  have s5 : ∫ t in Ioi 0, ∫ x : ℂ × ℂ, Φ t x = ∫ x : ℂ × ℂ, ∫ t in Ioi 0, Φ t x :=
    integral_integral_swap (by rw [Measure.volume_eq_prod]; exact hΦ)
  have hL := log_int f hfc hfs
  have s6 : ∫ x : ℂ × ℂ, f x.1 * f x.2 * Real.log ‖x.1 - x.2‖ =
      ∫ z, ∫ w, f z * f w * Real.log ‖z - w‖ := by
    rw [Measure.volume_eq_prod]; exact integral_prod _ hL
  simp only [Real.log_inv, mul_neg, integral_neg]
  rw [← s6, s1, s2, setIntegral_congr_fun measurableSet_Ioi s3, integral_const_mul, s5,
    integral_congr_ae s4, integral_const_mul]
  have := pi_pos
  field_simp
  ring
