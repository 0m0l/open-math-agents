import OMAStatements.S_arxiv_2109_08369
/- References:
Andrea Carbonaro, Oliver Dragičević and Vjekoslav Kovač, Sharp L^p estimates of powers of the complex Riesz transform, 2023, https://arxiv.org/abs/2109.08369
Tadeusz Iwaniec and Gaven Martin, Riesz transforms and related singular integrals, 1996, https://doi.org/10.1515/crll.1995.473.25
-/

namespace RieszCounterexample

open MeasureTheory Filter Set FourierTransform
open scoped Topology

/- Use a fixed nonnegative bump of positive integral in each real coordinate. -/
noncomputable def bump : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

lemma bump_one {x : ℝ} (hx : |x| ≤ 1) : bump x = 1 :=
  bump.one_of_mem_closedBall (by simpa [bump, Real.dist_eq] using hx)

lemma bump_zero {x : ℝ} (hx : 2 ≤ |x|) : bump x = 0 := by
  apply bump.zero_of_le_dist
  simpa [bump, Real.dist_eq, abs_sub_comm] using hx

noncomputable def g : SchwartzMap ℝ ℂ :=
  (bump.hasCompactSupport.comp_left (by norm_num : ((0 : ℝ) : ℂ) = 0)
    (g := Complex.ofReal)).toSchwartzMap (Complex.ofRealCLM.contDiff.comp bump.contDiff)

lemma g_apply (x : ℝ) : g x = (bump x : ℂ) := rfl

noncomputable def pairFun (a : ℝ) (z : ℂ) : ℂ := g z.re * g (a * z.im)

lemma pairFun_support (a : ℝ) (ha : 0 < a) : HasCompactSupport (pairFun a) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (2 + 2 / a))
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
  rw [pairFun, g_apply, g_apply]
  by_cases hr : 2 ≤ |z.re|
  · simp [bump_zero hr]
  by_cases hi : 2 ≤ |a * z.im|
  · simp [bump_zero hi]
  exfalso
  have him : |z.im| ≤ 2 / a := by
    rw [le_div_iff₀ ha, mul_comm |z.im|, ← abs_of_pos ha, ← abs_mul]
    exact (lt_of_not_ge hi).le
  have hnorm : ‖z‖ ≤ |z.re| + |z.im| := by
    calc
      ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
      _ ≤ |z.re| + |z.im| := by simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
        (norm_add_le (z.re : ℂ) ((z.im : ℂ) * Complex.I))
  linarith

noncomputable def pairMap (a : ℝ) (ha : 0 < a) : SchwartzMap ℂ ℂ :=
  (pairFun_support a ha).toSchwartzMap
    ((g.smooth'.comp Complex.reCLM.contDiff).mul
      (g.smooth'.comp ((contDiff_const (c := a)).mul Complex.imCLM.contDiff)))

lemma pairMap_apply (a : ℝ) (ha : 0 < a) (z : ℂ) :
    pairMap a ha z = g z.re * g (a * z.im) := rfl


abbrev xy (x y : ℝ) : ℂ := ⟨x,y⟩

noncomputable def phase (s : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * s) * Complex.I)

lemma phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_phase (s : ℝ) : ‖phase s‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma complex_inner (z w : ℂ) : inner ℝ z w = z.re * w.re + z.im * w.im := by
  change (w * star z).re = _
  simp [Complex.mul_re]
  ring

lemma real_inner (s t : ℝ) : inner ℝ s t = s * t := by
  simp [mul_comm]

lemma integral_xy (f : ℂ → ℂ) :
    ∫ z, f z = ∫ w : ℝ × ℝ, f (xy w.1 w.2) := by
  exact (Complex.volume_preserving_equiv_real_prod.symm.integral_comp' f).symm

lemma lintegral_xy (f : ℂ → ENNReal) :
    ∫⁻ z, f z = ∫⁻ w : ℝ × ℝ, f (xy w.1 w.2) := by
  exact (Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding f).symm

noncomputable def scale (a : ℝ) (ha : 0 < a) : ℝ ≃ᵐ ℝ where
  toEquiv := {
    toFun := fun x => a * x
    invFun := fun x => a⁻¹ * x
    left_inv := fun x => by field_simp
    right_inv := fun x => by field_simp }
  measurable_toFun := by change Measurable (fun x => a * x); fun_prop
  measurable_invFun := by change Measurable (fun x => a⁻¹ * x); fun_prop

lemma scale_integral (a : ℝ) (ha : 0 < a) (f : ℝ → ℂ) :
    ∫ x, f (a * x) = (a⁻¹ : ℝ) • ∫ x, f x := by
  change (∫ x, f (scale a ha x)) = _
  rw [← (scale a ha).measurableEmbedding.integral_map]
  change (∫ x, f x ∂Measure.map (fun x => a * x) volume) = _
  rw [Real.map_volume_mul_left ha.ne', abs_of_pos (inv_pos.mpr ha),
    integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr ha.le)]

lemma scale_lintegral (a : ℝ) (ha : 0 < a) (f : ℝ → ENNReal) :
    ∫⁻ x, f (a * x) = ENNReal.ofReal a⁻¹ * ∫⁻ x, f x := by
  change (∫⁻ x, f (scale a ha x)) = _
  rw [← (scale a ha).measurableEmbedding.lintegral_map]
  change (∫⁻ x, f x ∂Measure.map (fun x => a * x) volume) = _
  rw [Real.map_volume_mul_left ha.ne', abs_of_pos (inv_pos.mpr ha), lintegral_smul_measure]
  rfl

lemma scale_integral_undo (a : ℝ) (ha : 0 < a) (f : ℝ → ℂ) :
    ∫ x, f x = a • ∫ x, f (a * x) := by
  rw [scale_integral a ha, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]

lemma scale_lintegral_undo (a : ℝ) (ha : 0 < a) (f : ℝ → ENNReal) :
    ∫⁻ x, f x = ENNReal.ofReal a * ∫⁻ x, f (a * x) := by
  rw [scale_lintegral a ha, ← mul_assoc, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne',
    ENNReal.ofReal_one, one_mul]

noncomputable def ghat : SchwartzMap ℝ ℂ := 𝓕 g

lemma ghat_eq (u : ℝ) : ghat u = ∫ x, phase (-(x * u)) * g x := by
  change ((𝓕 g : SchwartzMap ℝ ℂ) : ℝ → ℂ) u = _
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  simp [phase, smul_eq_mul, mul_comm (u : ℂ)]

lemma inverse_ghat (x : ℝ) : (∫ u, phase (u * x) * ghat u) = g x := by
  have h := congrArg (fun (f : SchwartzMap ℝ ℂ) => f x) (fourierInv_fourier_eq (F := SchwartzMap ℝ ℂ) g)
  change (𝓕⁻ ghat) x = g x at h
  change ((𝓕⁻ ghat : SchwartzMap ℝ ℂ) : ℝ → ℂ) x = g x at h
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at h
  simpa [phase, smul_eq_mul, mul_comm (x : ℂ)] using h

lemma pair_fourier (a : ℝ) (ha : 0 < a) (u v : ℝ) :
    𝓕 (pairMap a ha : ℂ → ℂ) (xy u v) = (a⁻¹ : ℝ) • (ghat u * ghat (v / a)) := by
  rw [Real.fourier_eq', integral_xy]
  simp only [Measure.volume_eq_prod ℝ ℝ]
  have hf (w : ℝ × ℝ) :
      Complex.exp (↑(-2 * Real.pi * inner ℝ (xy w.1 w.2) (xy u v)) * Complex.I) •
        pairMap a ha (xy w.1 w.2) =
          (phase (-(w.1 * u)) * g w.1) * (phase (-(w.2 * v)) * g (a * w.2)) := by
    rw [complex_inner, pairMap_apply, smul_eq_mul]
    have hphase : -2 * Real.pi * (w.1 * u + w.2 * v) = 2 * Real.pi * (-(w.1 * u + w.2 * v)) := by ring
    change Complex.exp (↑(-2 * Real.pi * (w.1 * u + w.2 * v)) * Complex.I) * (g w.1 * g (a * w.2)) = _
    rw [hphase]
    change phase (-(w.1 * u + w.2 * v)) * (g w.1 * g (a * w.2)) = _
    rw [neg_add, phase_add]
    ring
  simp_rw [hf]
  rw [integral_prod_mul (fun x => phase (-(x * u)) * g x) (fun y => phase (-(y * v)) * g (a * y)), ← ghat_eq]
  have he (y : ℝ) : phase (-(y * v)) * g (a * y) =
      phase (-((a * y) * (v / a))) * g (a * y) := by
    congr 3
    field_simp
  simp_rw [he]
  rw [scale_integral a ha (fun y => phase (-(y * (v / a))) * g y), ← ghat_eq]
  simp [Complex.real_smul, mul_left_comm]

noncomputable def symbol (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

lemma norm_symbol_le (z : ℂ) : ‖symbol z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz, symbol]
  · rw [symbol, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)]

noncomputable def signSymbol (u : ℝ) : ℂ := symbol (u : ℂ)

noncomputable def transformed1 (x : ℝ) : ℂ :=
  ∫ u, phase (u * x) * (signSymbol u * ghat u)

noncomputable def transformed2 (a : ℝ) (x y : ℝ) : ℂ :=
  ∫ w : ℝ × ℝ, phase (w.1 * x + w.2 * y) *
    (symbol (xy w.1 (a * w.2)) * (ghat w.1 * ghat w.2))


lemma measurable_symbol : Measurable symbol := by
  unfold symbol
  fun_prop

lemma continuousAt_symbol (z : ℂ) (hz : z ≠ 0) : ContinuousAt symbol z := by
  unfold symbol
  fun_prop (disch := exact_mod_cast norm_ne_zero_iff.mpr hz)

lemma abs_integrand_le (k : ℂ) (s : ℝ) (z : ℂ) :
    ‖phase s * (symbol z * k)‖ ≤ ‖k‖ := by
  rw [norm_mul, norm_phase, one_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_symbol_le _)

lemma transformed2_measurable (a : ℝ) :
    Measurable (fun w : ℝ × ℝ => transformed2 a w.1 w.2) := by
  unfold transformed2
  let f (z w : ℝ × ℝ) := phase (w.1 * z.1 + w.2 * z.2) *
    (symbol (xy w.1 (a * w.2)) * (ghat w.1 * ghat w.2))
  change Measurable (fun z => ∫ w, f z w)
  refine (StronglyMeasurable.integral_prod_right (f := f) ?_).measurable
  · apply Measurable.stronglyMeasurable
    dsimp [f, Function.uncurry]
    unfold phase
    have hc : Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) => xy z.2.1 (a * z.2.2)) := by
      change Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) => Complex.equivRealProdCLM.symm (z.2.1, a * z.2.2))
      fun_prop
    have hp : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      Complex.exp (↑(2 * Real.pi * (z.2.1 * z.1.1 + z.2.2 * z.1.2)) * Complex.I)) := by fun_prop
    exact hp.mul ((measurable_symbol.comp hc.measurable).mul
      ((ghat.continuous.measurable.comp (by fun_prop)).mul (ghat.continuous.measurable.comp (by fun_prop))))

lemma transformed2_integrable (a x y : ℝ) :
    Integrable (fun w : ℝ × ℝ => phase (w.1 * x + w.2 * y) *
      (symbol (xy w.1 (a * w.2)) * (ghat w.1 * ghat w.2))) := by
  have hb := (ghat.integrable (μ := volume)).norm.mul_prod (ghat.integrable (μ := volume)).norm
  rw [← Measure.volume_eq_prod] at hb
  refine hb.mono' ?_ (ae_of_all _ fun w => ?_)
  · have hc : Continuous (fun w : ℝ × ℝ => xy w.1 (a * w.2)) := by
      change Continuous (fun w : ℝ × ℝ => Complex.equivRealProdCLM.symm (w.1, a * w.2))
      fun_prop
    apply Measurable.aestronglyMeasurable
    unfold phase
    have hp : Measurable (fun w : ℝ × ℝ =>
      Complex.exp (↑(2 * Real.pi * (w.1*x + w.2*y)) * Complex.I)) := by fun_prop
    exact hp.mul ((measurable_symbol.comp hc.measurable).mul
      ((ghat.continuous.measurable.comp measurable_fst).mul (ghat.continuous.measurable.comp measurable_snd)))
  · simpa only [norm_mul] using abs_integrand_le (ghat w.1 * ghat w.2) (w.1 * x + w.2 * y)
      (xy w.1 (a * w.2))

/- Stretch the second spatial coordinate and undo its scaling in the Fourier integral. -/
lemma transformed2_eq_riesz (a : ℝ) (ha : 0 < a) (x y : ℝ) :
    transformed2 a x y = OMA.S_arxiv_2109_08369.rieszPow 1 (pairMap a ha) (xy x (y / a)) := by
  rw [OMA.S_arxiv_2109_08369.rieszPow, Real.fourierInv_eq', integral_xy]
  simp only [pow_one, smul_eq_mul, complex_inner]
  let F : ℂ → ℂ := fun z => phase (z.re * x + z.im * (y / a)) *
    (symbol z * 𝓕 (pairMap a ha : ℂ → ℂ) z)
  change transformed2 a x y = ∫ w : ℝ × ℝ, F (xy w.1 w.2)
  have hf : Integrable F := by
    have hg := (𝓕 (pairMap a ha) : SchwartzMap ℂ ℂ).integrable (μ := volume)
    rw [SchwartzMap.fourier_coe] at hg
    apply hg.norm.mono'
    · exact ((by unfold phase; fun_prop : Measurable (fun z : ℂ => phase (z.re * x + z.im * (y / a)))).mul
        (measurable_symbol.mul (by rw [← SchwartzMap.fourier_coe]; exact
          (𝓕 (pairMap a ha) : SchwartzMap ℂ ℂ).continuous.measurable))).aestronglyMeasurable
    · exact ae_of_all _ fun z => abs_integrand_le _ _ _
  have hprod : ∀ H : ℝ × ℝ → ℂ, Integrable H →
      (∫ w : ℝ × ℝ, H w) = ∫ u : ℝ, ∫ v : ℝ, H (u,v) := by
    intro H hH
    rw [Measure.volume_eq_prod] at hH ⊢
    exact integral_prod H hH
  change transformed2 a x y = ∫ w : ℝ × ℝ, (F ∘ Complex.measurableEquivRealProd.symm) w
  rw [hprod _ (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_of_integrable hf),
    transformed2, hprod _ (transformed2_integrable a x y)]
  congr 1
  funext u
  change (∫ v, _) = ∫ v, F (xy u v)
  rw [scale_integral_undo a ha (fun v => F (xy u v)), ← integral_smul]
  apply integral_congr_ae
  filter_upwards with v
  change phase (u*x + v*y) * (symbol (xy u (a*v)) * (ghat u * ghat v)) =
    a • (phase (u*x + a*v*(y/a)) * (symbol (xy u (a*v)) * 𝓕 (pairMap a ha : ℂ → ℂ) (xy u (a*v))))
  rw [pair_fourier a ha, show a * v / a = v by field_simp,
    show a * v * (y / a) = v * y by field_simp, Complex.real_smul, Complex.real_smul]
  push_cast
  have hn : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  field_simp

lemma transformed2_zero (x y : ℝ) : transformed2 0 x y = transformed1 x * g y := by
  unfold transformed2 transformed1
  rw [← inverse_ghat y, Measure.volume_eq_prod]
  rw [← integral_prod_mul (fun u => phase (u*x) * (signSymbol u * ghat u))
    (fun v => phase (v*y) * ghat v)]
  congr 1
  funext w
  rw [phase_add, zero_mul]
  unfold signSymbol
  change (phase (w.1*x) * phase (w.2*y)) * (symbol (w.1 : ℂ) * (ghat w.1 * ghat w.2)) = _
  ring

lemma transformed2_limit (x y : ℝ) :
    Tendsto (fun a => transformed2 a x y) (𝓝[>] (0 : ℝ)) (𝓝 (transformed1 x * g y)) := by
  rw [← transformed2_zero]
  unfold transformed2
  have hb := (ghat.integrable (μ := volume)).norm.mul_prod (ghat.integrable (μ := volume)).norm
  rw [← Measure.volume_eq_prod] at hb
  apply tendsto_integral_filter_of_dominated_convergence (fun w : ℝ × ℝ => ‖ghat w.1‖ * ‖ghat w.2‖)
  · exact Eventually.of_forall fun a => (transformed2_integrable a x y).aestronglyMeasurable
  · exact Eventually.of_forall fun a => ae_of_all _ fun w => by
      simpa only [norm_mul] using abs_integrand_le (ghat w.1 * ghat w.2) (w.1*x + w.2*y) (xy w.1 (a*w.2))
  · exact hb
  have hae : ∀ᵐ w : ℝ × ℝ, w.1 ≠ 0 := by
    rw [ae_iff, Measure.volume_eq_prod]
    change (volume.prod volume) {w : ℝ × ℝ | ¬ w.1 ≠ 0} = 0
    rw [show {w : ℝ × ℝ | ¬ w.1 ≠ 0} = ({0} : Set ℝ) ×ˢ univ by ext w; simp,
      Measure.prod_prod]
    simp
  filter_upwards [hae] with w hw
  have hmap : Continuous (fun a : ℝ => xy w.1 (a * w.2)) := by
    change Continuous (fun a : ℝ => Complex.equivRealProdCLM.symm (w.1, a * w.2))
    fun_prop
  have hz : xy w.1 (0 * w.2) ≠ 0 := fun h => hw (congrArg Complex.re h)
  exact ((continuousAt_symbol _ hz).tendsto.comp
    (hmap.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).mul_const _ |>.const_mul _

noncomputable def moment {D : Type*} [MeasureSpace D] (p : ℝ) (f : D → ℂ) : ENNReal :=
  ∫⁻ x, ‖f x‖ₑ ^ p

lemma moment_product (p : ℝ) (hp : 0 ≤ p) (f h : ℝ → ℂ) (hf : Measurable f) (hh : Measurable h) :
    moment p (fun w : ℝ × ℝ => f w.1 * h w.2) = moment p f * moment p h := by
  unfold moment
  simp only [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp, Measure.volume_eq_prod]
  exact lintegral_prod_mul (ENNReal.continuous_rpow_const.measurable.comp hf.enorm).aemeasurable
    (ENNReal.continuous_rpow_const.measurable.comp hh.enorm).aemeasurable

lemma moment_g_pos (p : ℝ) : 0 < moment p g := by
  have h : (2 : ENNReal) ≤ moment p g := by
    calc
      2 = ∫⁻ x in Icc (-1 : ℝ) 1, (1 : ENNReal) := by simp [Real.volume_Icc]; norm_num
      _ ≤ ∫⁻ x in Icc (-1 : ℝ) 1, ‖g x‖ₑ ^ p := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        simp [g_apply, bump_one (abs_le.mpr hx), ENNReal.one_rpow]
      _ ≤ moment p g := by simpa [moment] using
        (lintegral_mono_set (μ := volume) (f := fun x => ‖g x‖ₑ ^ p) (subset_univ (Icc (-1 : ℝ) 1)))
  exact lt_of_lt_of_le (by norm_num) h

lemma moment_eq_eLpNorm {D : Type*} [MeasureSpace D] {p : ℝ} (hp : 0 < p) (f : D → ℂ) :
    moment p f = eLpNorm f (ENNReal.ofReal p) volume ^ p := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp.ne',
    ENNReal.rpow_one, moment]

lemma moment_g_ne_top {p : ℝ} (hp : 0 < p) : moment p g ≠ ⊤ := by
  rw [moment_eq_eLpNorm hp]
  exact ENNReal.rpow_ne_top_of_nonneg hp.le
    (g.memLp (ENNReal.ofReal p) volume).eLpNorm_lt_top.ne

lemma moment_rescale (p a : ℝ) (ha : 0 < a) (f : ℂ → ℂ) (hf : Measurable f) :
    ENNReal.ofReal a * moment p f = moment p (fun w : ℝ × ℝ => f (xy w.1 (w.2 / a))) := by
  unfold moment
  rw [lintegral_xy, Measure.volume_eq_prod]
  have h1 : Measurable (fun w : ℝ × ℝ => xy w.1 w.2) :=
    Complex.measurableEquivRealProd.symm.measurable
  have h2 : Measurable (fun w : ℝ × ℝ => xy w.1 (w.2 / a)) := by
    change Measurable (fun w : ℝ × ℝ => Complex.measurableEquivRealProd.symm (w.1, w.2 / a))
    exact h1.comp (by fun_prop)
  rw [lintegral_prod (fun w => ‖f (xy w.1 w.2)‖ₑ ^ p)
      ((ENNReal.continuous_rpow_const.measurable.comp (hf.comp h1).enorm).aemeasurable),
    lintegral_prod (fun w => ‖f (xy w.1 (w.2 / a))‖ₑ ^ p)
      ((ENNReal.continuous_rpow_const.measurable.comp (hf.comp h2).enorm).aemeasurable),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro u
  simpa [div_eq_inv_mul, mul_comm] using
    (scale_lintegral a⁻¹ (inv_pos.mpr ha) (fun v => ‖f (xy u v)‖ₑ ^ p)).symm

lemma moment2_bound (p : ℝ) (hp : 0 < p) (G : ENNReal)
    (hG : OMA.S_arxiv_2109_08369.rieszPowNorm 1 p = G) (a : ℝ) (ha : 0 < a) :
    moment p (fun w : ℝ × ℝ => transformed2 a w.1 w.2) ≤ G ^ p * (moment p g * moment p g) := by
  let f := pairMap a ha
  let R := OMA.S_arxiv_2109_08369.rieszPow 1 (⇑f)
  have hfm : Measurable (⇑f) := f.continuous.measurable
  have hRm : Measurable R := by
    have hm := (transformed2_measurable a).comp
      (by fun_prop : Measurable (fun z : ℂ => (z.re, a * z.im)))
    convert hm using 1
    funext z
    change R z = transformed2 a z.re (a * z.im)
    rw [transformed2_eq_riesz a ha]
    have he : a * z.im / a = z.im := by field_simp
    rw [he]
  have hinput : ENNReal.ofReal a * moment p f = moment p g * moment p g := by
    rw [moment_rescale p a ha f hfm, ← moment_product p hp.le g g g.continuous.measurable g.continuous.measurable]
    congr 1
    funext w
    change g w.1 * g (a * (w.2 / a)) = _
    rw [show a * (w.2 / a) = w.2 by field_simp]
  have hdenne : eLpNorm (⇑f) (ENNReal.ofReal p) volume ≠ 0 := by
    intro h
    have hpos := moment_g_pos p
    rw [moment_eq_eLpNorm hp, h, ENNReal.zero_rpow_of_pos hp, mul_zero] at hinput
    exact (mul_ne_zero hpos.ne' hpos.ne') hinput.symm
  have hdenfin := (f.memLp (ENNReal.ofReal p) volume).eLpNorm_lt_top.ne
  have hr : eLpNorm R (ENNReal.ofReal p) volume ≤ G * eLpNorm (⇑f) (ENNReal.ofReal p) volume := by
    apply (ENNReal.div_le_iff hdenne hdenfin).mp
    rw [← hG, OMA.S_arxiv_2109_08369.rieszPowNorm]
    exact le_iSup_of_le f (le_iSup_of_le hdenne le_rfl)
  have hmom : moment p R ≤ G ^ p * moment p f := by
    simpa only [moment_eq_eLpNorm hp, ENNReal.mul_rpow_of_nonneg _ _ hp.le] using ENNReal.rpow_le_rpow hr hp.le
  calc
    _ = ENNReal.ofReal a * moment p R := by
      rw [moment_rescale p a ha R hRm]
      congr 1
      funext w
      exact transformed2_eq_riesz a ha w.1 w.2
    _ ≤ ENNReal.ofReal a * (G ^ p * moment p f) := mul_le_mul_right hmom _
    _ = _ := by rw [mul_left_comm, hinput]

lemma transformed1_measurable : Measurable transformed1 := by
  unfold transformed1
  let f (x u : ℝ) := phase (u*x) * (signSymbol u * ghat u)
  change Measurable (fun x => ∫ u, f x u)
  refine (StronglyMeasurable.integral_prod_right (f := f) ?_).measurable
  apply Measurable.stronglyMeasurable
  dsimp [f, Function.uncurry]
  have hphase : Measurable (fun w : ℝ × ℝ => phase (w.2 * w.1)) := by unfold phase; fun_prop
  have hsign : Measurable signSymbol := measurable_symbol.comp Complex.continuous_ofReal.measurable
  exact hphase.mul ((hsign.comp measurable_snd).mul (ghat.continuous.measurable.comp measurable_snd))

/- Fatou transfers the planar norm bound to the one-dimensional sign multiplier. -/
lemma moment1_bound (p : ℝ) (hp : 0 < p) (G : ENNReal)
    (hG : OMA.S_arxiv_2109_08369.rieszPowNorm 1 p = G) :
    moment p transformed1 ≤ G ^ p * moment p g := by
  have hleft := moment_product p hp.le transformed1 g transformed1_measurable g.continuous.measurable
  apply (ENNReal.mul_le_mul_iff_left (moment_g_pos p).ne' (moment_g_ne_top hp)).mp
  rw [← hleft, mul_assoc]
  let f (a : ℝ) (w : ℝ × ℝ) := ‖transformed2 a w.1 w.2‖ₑ ^ p
  have hf (a : ℝ) : Measurable (f a) :=
    (ENNReal.continuous_rpow_const.measurable.comp (transformed2_measurable a).enorm)
  have he (w : ℝ × ℝ) :
      liminf (fun a => f a w) (𝓝[>] (0 : ℝ)) = ‖transformed1 w.1 * g w.2‖ₑ ^ p :=
    (ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
      (transformed2_limit w.1 w.2).enorm).liminf_eq
  have hb : (fun a => ∫⁻ w, f a w) ≤ᶠ[𝓝[>] (0 : ℝ)] fun _ => G ^ p * (moment p g * moment p g) := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact moment2_bound p hp G hG a ha
  calc
    _ = ∫⁻ w, liminf (fun a => f a w) (𝓝[>] (0 : ℝ)) := by simp [moment, he]
    _ ≤ liminf (fun a => ∫⁻ w, f a w) (𝓝[>] (0 : ℝ)) := lintegral_liminf_le hf
    _ ≤ _ := (liminf_le_liminf hb).trans_eq (liminf_const _)

noncomputable def halfTransform (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), phase (u * x) * h u

lemma integrable_phase_mul {h : ℝ → ℂ} (hh : Integrable h) (x : ℝ) :
    Integrable (fun u => phase (u*x) * h u) :=
  hh.bdd_mul (by unfold phase; fun_prop) (ae_of_all _ fun _ => (norm_phase _).le)

lemma phase_derivative (u x : ℝ) :
    HasDerivAt (fun t => phase (t*x)) ((↑(2 * Real.pi * x) * Complex.I) * phase (u*x)) u := by
  have h : HasDerivAt (fun t : ℝ => 2 * Real.pi * (t*x)) (2 * Real.pi * x) u := by
    simpa using ((hasDerivAt_id u).mul_const x).const_mul (2 * Real.pi)
  have hc := (h.ofReal_comp).mul_const Complex.I
  have huse := (Complex.hasDerivAt_exp _).comp u hc
  change HasDerivAt (fun t => phase (t*x)) (phase (u*x) * (↑(2 * Real.pi * x) * Complex.I)) u at huse
  rwa [mul_comm] at huse

lemma halfTransform_bound (h h' : ℝ → ℂ)
    (hh : Integrable h) (hh' : Integrable h') (hcont' : Continuous h')
    (hd : ∀ u, HasDerivAt h (h' u) u) (hdec : Tendsto h atTop (𝓝 0))
    (x : ℝ) :
    (↑(2 * Real.pi * x) * Complex.I) * halfTransform h x =
      -h 0 - halfTransform h' x := by
  let c : ℂ := ↑(2 * Real.pi * x) * Complex.I
  have hlim1 := intervalIntegral_tendsto_integral_Ioi (l := atTop) (b := id) 0
    (integrable_phase_mul hh x).integrableOn tendsto_id
  have hlim2 := intervalIntegral_tendsto_integral_Ioi (l := atTop) (b := id) 0
    (integrable_phase_mul hh' x).integrableOn tendsto_id
  have hlim3 : Tendsto (fun b : ℝ => h b * phase (b*x)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_zero_iff_norm_tendsto_zero.mp hdec)
    exact Eventually.of_forall fun b => by rw [norm_mul, norm_phase, mul_one]
  have hR : Tendsto (fun b : ℝ => h b * phase (b*x) - h 0 -
      ∫ u in 0..b, phase (u*x) * h' u) atTop (𝓝 (-h 0 - halfTransform h' x)) := by
    simpa [halfTransform] using (hlim3.sub_const (h 0)).sub hlim2
  apply tendsto_nhds_unique ((hlim1.const_mul c).congr' _) hR
  exact Eventually.of_forall fun b => by
    have hcalc := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun u _ => hd u) (fun u _ => phase_derivative u x)
      (hcont'.intervalIntegrable 0 b) ((by unfold phase; fun_prop : Continuous (fun u => c * phase (u*x))).intervalIntegrable 0 b)
    have hzero : phase 0 = 1 := by simp [phase]
    convert hcalc using 1
    · dsimp only [id]
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro u _
      dsimp [c]
      ring
    · simp [hzero, mul_comm]

lemma halfTransform_zero_at_infty (h : ℝ → ℂ) :
    Tendsto (halfTransform h) (cocompact ℝ) (𝓝 0) := by
  let hg := (Ioi (0 : ℝ)).indicator h
  have hh := Real.zero_at_infty_fourier (fun t => hg (-t))
  convert hh using 1
  funext x
  rw [halfTransform, ← integral_indicator measurableSet_Ioi, Real.fourier_eq']
  have hn : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  rw [← hn.integral_comp' (fun t : ℝ =>
    Complex.exp (↑(-2 * Real.pi * inner ℝ t x) * Complex.I) • hg (-t))]
  apply integral_congr_ae
  filter_upwards with t
  change (Ioi (0 : ℝ)).indicator (fun u => phase (u*x) * h u) t =
    Complex.exp (↑(-2 * Real.pi * inner ℝ (-t) x) * Complex.I) • hg (- -t)
  rw [neg_neg, smul_eq_mul]
  have he : -2 * Real.pi * inner ℝ (-t) x = 2 * Real.pi * (t*x) := by rw [real_inner]; ring
  rw [he]
  change _ = phase (t*x) * (Ioi (0 : ℝ)).indicator h t
  by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [ht]

lemma signSymbol_pos {u : ℝ} (hu : 0 < u) : signSymbol u = 1 := by
  rw [signSymbol, symbol, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu,
    div_self (by exact_mod_cast hu.ne')]

lemma signSymbol_neg {u : ℝ} (hu : u < 0) : signSymbol u = -1 := by
  rw [signSymbol, symbol, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hu, Complex.ofReal_neg,
    div_neg, div_self (by exact_mod_cast hu.ne)]

lemma transformed1_split (x : ℝ) :
    transformed1 x = halfTransform ghat x - halfTransform (fun u => ghat (-u)) (-x) := by
  let h1 : ℝ → ℂ := fun u => phase (u*x) * ghat u
  have h1i := integrable_phase_mul (ghat.integrable (μ := volume)) x
  rw [transformed1, halfTransform, halfTransform]
  have hn : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  have hs : (MeasurableEquiv.neg ℝ) ⁻¹' Iio (0 : ℝ) = Ioi 0 := by
    ext u
    change -u < 0 ↔ 0 < u
    exact neg_neg_iff_pos
  have hneg : ∫ u in Ioi (0 : ℝ), phase (u * -x) * ghat (-u) = ∫ u in Iio (0 : ℝ), h1 u := by
    rw [← hs, ← hn.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding h1 (Iio 0)]
    simp [h1, neg_mul, mul_neg]
  rw [hneg, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iio, ← integral_sub
    (h1i.indicator measurableSet_Ioi) (h1i.indicator measurableSet_Iio)]
  apply integral_congr_ae
  filter_upwards with u
  rcases lt_trichotomy 0 u with hu | rfl | hu
  · have h1pos : u ∈ Ioi (0 : ℝ) := hu
    have h1neg : u ∉ Iio (0 : ℝ) := not_lt_of_ge hu.le
    simp [signSymbol_pos hu, h1pos, h1neg]
  · simp [signSymbol, symbol]
  · have h1pos : u ∉ Ioi (0 : ℝ) := not_lt_of_ge hu.le
    have h1neg : u ∈ Iio (0 : ℝ) := hu
    simp [signSymbol_neg hu, h1pos, h1neg]


lemma cocompact_neg : Tendsto (fun x : ℝ => -x) (cocompact ℝ) (cocompact ℝ) := by
  rw [cocompact_eq_atBot_atTop]
  exact tendsto_sup.2 ⟨tendsto_neg_atBot_atTop.mono_right le_sup_right,
    tendsto_neg_atTop_atBot.mono_right le_sup_left⟩

/- Integration by parts at frequency zero supplies the leading term at both ends of the real line. -/
lemma transformed1_tail :
    Tendsto (fun x : ℝ => (x : ℂ) * transformed1 x) (cocompact ℝ)
      (𝓝 (-ghat 0 / ((Real.pi : ℂ) * Complex.I))) := by
  let h' := SchwartzMap.derivCLM ℂ ℂ ghat
  have hd (u : ℝ) : HasDerivAt (⇑ghat) (h' u) u := by
    rw [SchwartzMap.derivCLM_apply]
    exact ghat.hasDerivAt u
  have hpos : atTop ≤ cocompact ℝ := by rw [cocompact_eq_atBot_atTop]; exact le_sup_right
  have hne : atBot ≤ cocompact ℝ := by rw [cocompact_eq_atBot_atTop]; exact le_sup_left
  have hn : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  have hposEq x := halfTransform_bound ghat h' ghat.integrable h'.integrable h'.continuous hd
    (ghat.tendsto_cocompact.mono_left hpos) x
  have hnegEq (x : ℝ) := halfTransform_bound (fun u => ghat (-u)) (fun u => -(h' (-u)))
    (hn.integrable_comp_of_integrable ghat.integrable)
    (hn.integrable_comp_of_integrable h'.integrable.neg)
    (h'.continuous.comp continuous_neg).neg
    (fun u => by
      have hu : HasDerivAt (fun t : ℝ => -t) (-1 : ℝ) u := by
        simpa only [id_eq] using (hasDerivAt_id u).fun_neg
      simpa [Function.comp_def] using (hd (-u)).scomp u hu)
    ((ghat.tendsto_cocompact.mono_left hne).comp tendsto_neg_atTop_atBot) (-x)
  simp only [neg_zero] at hnegEq
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hc : c ≠ 0 := by
    have hh : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) hh) Complex.I_ne_zero
  have he (x : ℝ) : (x : ℂ) * transformed1 x =
      ((-ghat 0 - halfTransform h' x) + (-ghat 0 - halfTransform (fun u => -(h' (-u))) (-x))) / c := by
    rw [transformed1_split, ← hposEq x, ← hnegEq x]
    push_cast
    field_simp
    ring
  have hlim1 := halfTransform_zero_at_infty (⇑h')
  have hlim2 := (halfTransform_zero_at_infty (fun u => -(h' (-u)))).comp cocompact_neg
  have h : Tendsto (fun x => ((-ghat 0 - halfTransform h' x) +
      (-ghat 0 - halfTransform (fun u => -(h' (-u))) (-x))) / c) (cocompact ℝ)
      (𝓝 ((-ghat 0 - 0 + (-ghat 0 - 0)) / c)) :=
    ((tendsto_const_nhds.sub hlim1).add (tendsto_const_nhds.sub hlim2)).div_const c
  have hlimit : (-ghat 0 - 0 + (-ghat 0 - 0)) / c = -ghat 0 / ((Real.pi : ℂ) * Complex.I) := by
    unfold c
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    ring
  rw [hlimit] at h
  exact h.congr fun x => (he x).symm

open OMA.S_arxiv_2109_08369

/- The endpoint is parametrized by t = 1 - 1/p. -/
noncomputable def exponent (t : ℝ) : ℝ := (1 - t)⁻¹

noncomputable def gammaValue (t : ℝ) : ℝ := gammaRatio 1 (exponent t / (exponent t - 1)) (exponent t)

lemma exponent_limit : Tendsto exponent (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h : ContinuousAt exponent 0 := by unfold exponent; fun_prop (disch := norm_num)
  have hl := h.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simpa [exponent] using hl

lemma exponent_gt_one {t : ℝ} (ht : 0 < t) (ht' : t < 1) : 1 < exponent t := by
  unfold exponent
  rw [one_lt_inv₀ (sub_pos.mpr ht')]
  linarith

lemma gammaValue_eq {t : ℝ} (_ht : 0 < t) (ht' : t < 1) :
    gammaValue t =
      Real.Gamma t * Real.Gamma (3 / 2 - t) /
        (Real.Gamma (1 - t) * Real.Gamma (1 / 2 + t)) := by
  have hsub : 1 - t ≠ 0 := by linarith
  have hq : 1 / (exponent t / (exponent t - 1)) = t := by
    unfold exponent
    field_simp
    ring
  rw [gammaValue, gammaRatio, hq]
  simp only [exponent, one_div, inv_inv, Nat.cast_one]
  rw [show 1 - t + 2⁻¹ = 3 / 2 - t by ring,
    show t + (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ + t by ring]

lemma gammaValue_pos {t : ℝ} (ht : 0 < t) (ht' : t < 1) : 0 < gammaValue t := by
  rw [gammaValue_eq ht ht']
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos ht) (Real.Gamma_pos_of_pos (by linarith)))
    (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))

lemma tendsto_scaled_gamma : Tendsto (fun t => t * gammaValue t) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) := by
  have hGamma (x : ℝ) (hx : 0 < x) : ContinuousAt Real.Gamma x := by
    have hg := Complex.continuousAt_Gamma (x : ℂ) (fun n hn => by
      have h := congrArg Complex.re hn
      simp at h
      linarith [Nat.cast_nonneg (α := ℝ) n])
    simpa [Function.comp_def, Complex.Gamma_ofReal] using
      Complex.continuous_re.continuousAt.comp (hg.comp Complex.continuous_ofReal.continuousAt)
  let g : ℝ → ℝ := fun t => Real.Gamma (1 + t) * Real.Gamma (3 / 2 - t) /
    (Real.Gamma (1 - t) * Real.Gamma (1 / 2 + t))
  have hg : ContinuousAt g 0 := by
    have h1 : ContinuousAt (fun t : ℝ => 1 + t) 0 := by fun_prop
    have h2 : ContinuousAt (fun t : ℝ => 3 / 2 - t) 0 := by fun_prop
    have h3 : ContinuousAt (fun t : ℝ => 1 - t) 0 := by fun_prop
    have h4 : ContinuousAt (fun t : ℝ => 1 / 2 + t) 0 := by fun_prop
    exact (((hGamma _ (by norm_num)).comp h1).mul ((hGamma _ (by norm_num)).comp h2)).div
      (((hGamma _ (by norm_num)).comp h3).mul ((hGamma _ (by norm_num)).comp h4))
      (mul_ne_zero (Real.Gamma_pos_of_pos (by norm_num)).ne' (Real.Gamma_pos_of_pos (by norm_num)).ne')
  have hEval : g 0 = 1 / 2 := by
    simp only [g, add_zero, sub_zero, Real.Gamma_one, one_mul]
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    exact mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [← hEval]
  refine (hg.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with t ht ht'
  change 0 < t at ht
  change t < 1 at ht'
  dsimp only [g]
  rw [gammaValue_eq ht ht', add_comm 1 t, Real.Gamma_add_one ht.ne']
  ring

lemma tendsto_weighted_gamma : Tendsto (fun t => t * gammaValue t ^ exponent t)
    (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) := by
  have h := Real.continuousAt_rpow (1 / 2, 1) (Or.inl (by norm_num))
  have hpow : Tendsto (fun t => (t * gammaValue t) ^ exponent t) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) := by
    simpa [Function.comp_def] using h.tendsto.comp (tendsto_scaled_gamma.prodMk_nhds exponent_limit)
  have hlog : Tendsto (fun t : ℝ => t * Real.log t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_mul_log.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hexp : Tendsto (fun t => Real.exp (-(exponent t * (t * Real.log t))))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp ((exponent_limit.mul hlog).neg)
  have hprod := hpow.mul hexp
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with t ht ht'
  change 0 < t at ht
  change t < 1 at ht'
  rw [Real.mul_rpow ht.le (gammaValue_pos ht ht').le, mul_assoc, mul_comm (gammaValue t ^ exponent t),
    ← mul_assoc, Real.rpow_def_of_pos ht, ← Real.exp_add]
  congr 1
  conv_rhs => rw [← Real.exp_log ht]
  congr 1
  have he : exponent t * (1 - t) = 1 := inv_mul_cancel₀ (by linarith)
  linear_combination he * Real.log t


noncomputable def mass : ℝ := ∫ x, bump x

lemma norm_g (x : ℝ) : ‖g x‖ = bump x := by
  simp [g_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg bump.nonneg]

lemma moment_g_one : moment 1 g = ENNReal.ofReal mass := by
  unfold moment mass
  simp_rw [ENNReal.rpow_one, ← ofReal_norm, norm_g]
  rw [ofReal_integral_eq_lintegral_ofReal
    (bump.continuous.integrable_of_hasCompactSupport bump.hasCompactSupport)
    (ae_of_all _ fun x => bump.nonneg (x := x))]

lemma mass_pos : 0 < mass := by
  have h := moment_g_pos 1
  rw [moment_g_one, ENNReal.ofReal_pos] at h
  exact h

lemma ghat_zero : ghat 0 = (mass : ℂ) := by
  rw [ghat_eq]
  simpa [phase, g_apply, mass] using
    (integral_ofReal (𝕜 := ℂ) (f := ⇑bump))

/- Any coefficient between one quarter and one over pi times the bump integral suffices. -/
lemma tail_coefficient :
    ∃ C X : ℝ, mass / 4 < C ∧ 0 < X ∧
      ∀ x : ℝ, X < |x| → C ≤ |x| * ‖transformed1 x‖ := by
  have hlt : mass / 4 < mass / Real.pi :=
    div_lt_div_of_pos_left mass_pos Real.pi_pos Real.pi_lt_four
  let C := (mass / 4 + mass / Real.pi) / 2
  have hcoef : ‖-ghat 0 / ((Real.pi : ℂ) * Complex.I)‖ = mass / Real.pi := by
    rw [ghat_zero, norm_div, norm_neg, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos mass_pos, abs_of_pos Real.pi_pos]
  have hev := transformed1_tail.norm.eventually (eventually_gt_nhds (a := ‖-ghat 0 / ((Real.pi : ℂ) * Complex.I)‖)
    (b := C) (by rw [hcoef]; dsimp [C]; linarith))
  have htop : atTop ≤ cocompact ℝ := by rw [cocompact_eq_atBot_atTop]; exact le_sup_right
  have hbot : atBot ≤ cocompact ℝ := by rw [cocompact_eq_atBot_atTop]; exact le_sup_left
  obtain ⟨A, hA⟩ := eventually_atTop.1 (hev.filter_mono htop)
  obtain ⟨B, hB⟩ := eventually_atBot.1 (hev.filter_mono hbot)
  let X := max 1 (max A (-B))
  have hX : 0 < X := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, X, by dsimp [C]; linarith, hX, fun x hx => ?_⟩
  have hA' : A ≤ X := (le_max_left _ _).trans (le_max_right _ _)
  have hB' : -B ≤ X := (le_max_right _ _).trans (le_max_right _ _)
  have hl : C < ‖(x : ℂ) * transformed1 x‖ := by
    by_cases hx0 : 0 ≤ x
    · rw [abs_of_nonneg hx0] at hx
      exact hA x (hA'.trans hx.le)
    · rw [abs_of_neg (lt_of_not_ge hx0)] at hx
      exact hB x (by linarith)
  simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs] using hl.le

lemma lintegral_tail_lower (p C X : ℝ) (hp : 1 < p) (hC : 0 < C) (hX : 0 < X)
    (f : ℝ → ℂ) (hf : ∀ x, X < x → C ≤ x * ‖f x‖) :
    ENNReal.ofReal (C ^ p * X ^ (1 - p) / (p - 1)) ≤
      ∫⁻ x in Ioi X, ‖f x‖ₑ ^ p := by
  have hc : IntegrableOn (fun x => C ^ p * x ^ (-p)) (Ioi X) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hX).const_mul _
  have he : (∫ x in Ioi X, C ^ p * x ^ (-p)) = C ^ p * X ^ (1 - p) / (p - 1) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hX, show -p + 1 = 1 - p by ring]
    have hh : 1 - p = -(p - 1) := by ring
    have hd : -X ^ (1 - p) / (1 - p) = X ^ (1 - p) / (p - 1) := calc
      _ = -X ^ (1 - p) / (-(p - 1)) := congrArg (fun b : ℝ => -X ^ (1 - p) / b) hh
      _ = _ := by rw [neg_div, div_neg, neg_neg]
    rw [hd, mul_div_assoc]
  rw [← he, ofReal_integral_eq_lintegral_ofReal hc]
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change X < x at hx
    have hx0 : 0 < x := hX.trans hx
    have hl : C / x ≤ ‖f x‖ := (div_le_iff₀ hx0).2 (by simpa [mul_comm] using hf x hx)
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, ← Real.div_rpow hC.le hx0.le]
    exact Real.rpow_le_rpow (div_nonneg hC.le hx0.le) hl (by linarith)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (Real.rpow_nonneg hC.le _) (Real.rpow_nonneg (hX.trans hx).le _)

lemma lintegral_neg_tail (X : ℝ) (f : ℝ → ENNReal) :
    (∫⁻ x in Ioi X, f (-x)) = ∫⁻ x in Iio (-X), f x := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Iio]
  have hn : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  rw [← hn.lintegral_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding ((Iio (-X)).indicator f)]
  apply lintegral_congr
  intro x
  change (Ioi X).indicator (fun z => f (-z)) x = (Iio (-X)).indicator f (-x)
  have hx : -x ∈ Iio (-X) ↔ x ∈ Ioi X := by
    change -x < -X ↔ X < x
    exact neg_lt_neg_iff
  by_cases h : x ∈ Ioi X
  · simp [h, hx.mpr h]
  · have hn : -x ∉ Iio (-X) := fun hn => h (hx.mp hn)
    simp [h, hn]

lemma moment_tail_lower (p C X : ℝ) (hp : 1 < p) (hC : 0 < C) (hX : 0 < X)
    (h : ∀ x : ℝ, X < |x| → C ≤ |x| * ‖transformed1 x‖) :
    ENNReal.ofReal (2 * (C ^ p * X ^ (1 - p) / (p - 1))) ≤ moment p transformed1 := by
  have hright := lintegral_tail_lower p C X hp hC hX transformed1 (fun x hx => by
    simpa [abs_of_pos (hX.trans hx)] using h x (by rwa [abs_of_pos (hX.trans hx)]))
  have hleft := lintegral_tail_lower p C X hp hC hX (fun x => transformed1 (-x)) (fun x hx => by
    simpa [abs_of_pos (hX.trans hx)] using h (-x) (by rwa [abs_neg, abs_of_pos (hX.trans hx)]))
  rw [lintegral_neg_tail X (fun x => ‖transformed1 x‖ₑ ^ p)] at hleft
  rw [two_mul, ENNReal.ofReal_add (by positivity) (by positivity), moment,
    ← lintegral_add_compl _ measurableSet_Ioi]
  exact add_le_add hright (hleft.trans (lintegral_mono_set (fun x hx => by
    change x < -X at hx
    change ¬ X < x
    linarith)))

lemma moment_limit :
    Tendsto (fun t => (moment (exponent t) g).toReal) (𝓝[>] (0 : ℝ)) (𝓝 mass) := by
  have hM : Tendsto (fun t => moment (exponent t) g) (𝓝[>] (0 : ℝ)) (𝓝 (moment 1 g)) := by
    unfold moment
    apply tendsto_lintegral_filter_of_dominated_convergence (fun x => ‖g x‖ₑ)
    · exact Eventually.of_forall fun t => ENNReal.continuous_rpow_const.measurable.comp g.continuous.measurable.enorm
    · filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with t ht ht'
      change 0 < t at ht
      exact ae_of_all _ fun x => by
        rw [← ofReal_norm, norm_g, ENNReal.ofReal_rpow_of_nonneg bump.nonneg (by linarith [exponent_gt_one ht ht'])]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_self_of_le_one bump.nonneg bump.le_one
          (exponent_gt_one ht ht').le)
    · simpa [moment] using moment_g_ne_top (p := 1) zero_lt_one
    · exact ae_of_all _ fun x => by
        rw [← ofReal_norm, norm_g, ENNReal.rpow_one]
        have hL : Tendsto (fun t => ENNReal.ofReal (bump x ^ exponent t)) (𝓝[>] (0 : ℝ))
            (𝓝 (ENNReal.ofReal (bump x))) := by
          simpa [Function.comp_def] using (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            ((Real.continuousAt_rpow (bump x, 1) (Or.inr zero_lt_one)).tendsto.comp
              (tendsto_const_nhds.prodMk_nhds exponent_limit)))
        refine hL.congr' ?_
        filter_upwards [self_mem_nhdsWithin,
          (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with t ht ht'
        change 0 < t at ht
        exact (ENNReal.ofReal_rpow_of_nonneg bump.nonneg (by linarith [exponent_gt_one ht ht'])).symm
  have h := (ENNReal.continuousAt_toReal (moment_g_ne_top (p := 1) zero_lt_one)).tendsto.comp hM
  simpa [moment_g_one, ENNReal.toReal_ofReal mass_pos.le, Function.comp_def] using h

end RieszCounterexample

open Filter Set
open scoped Topology

open RieszCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2109_08369.main) := by
  intro h
  obtain ⟨C, X, hC, hX, htail⟩ := tail_coefficient
  have hC0 : 0 < C := by linarith [mass_pos]
  have htEventually : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 / 2 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with t ht ht'
    exact ⟨ht, ht'⟩
  have hineq : (fun t : ℝ => 2 * (C ^ exponent t * X ^ (1 - exponent t) * (1 - t))) ≤ᶠ[𝓝[>] (0 : ℝ)]
      (fun t => (t * gammaValue t ^ exponent t) * (moment (exponent t) g).toReal) := by
    filter_upwards [htEventually] with t ⟨ht, ht'⟩
    have hp := exponent_gt_one ht (by linarith)
    have hp2 : exponent t < 2 := by
      unfold exponent
      rw [inv_eq_one_div, div_lt_iff₀ (by linarith)]
      linarith
    have hnorm := (h 1 (by norm_num)).2 _ hp hp2
    change OMA.S_arxiv_2109_08369.rieszPowNorm 1 (exponent t) = ENNReal.ofReal (gammaValue t) at hnorm
    have hlo := moment_tail_lower (exponent t) C X hp hC0 hX htail
    have hhi := moment1_bound (exponent t) (by linarith) _ hnorm
    have hγ := gammaValue_pos ht (by linarith)
    have hu := hlo.trans hhi
    rw [ENNReal.ofReal_rpow_of_nonneg hγ.le (by linarith)] at hu
    have hfin : ENNReal.ofReal (gammaValue t ^ exponent t) * moment (exponent t) g ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (moment_g_ne_top (by linarith))
    have hh := (ENNReal.ofReal_le_iff_le_toReal hfin).1 hu
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hγ.le _)] at hh
    have hsub : 1 - t ≠ 0 := by linarith
    have hexp_sub : exponent t - 1 = t / (1 - t) := by
      unfold exponent
      field_simp
      ring
    have htden : t / (exponent t - 1) = 1 - t := by
      rw [hexp_sub]
      field_simp [ht.ne', hsub]
    have hh' := mul_le_mul_of_nonneg_left hh ht.le
    have hleft : t * (2 * (C ^ exponent t * X ^ (1 - exponent t) / (exponent t - 1))) =
        2 * (C ^ exponent t * X ^ (1 - exponent t) * (1 - t)) := calc
      _ = 2 * (C ^ exponent t * X ^ (1 - exponent t) * (t / (exponent t - 1))) := by ring
      _ = _ := by rw [htden]
    rw [hleft] at hh'
    exact hh'.trans_eq (mul_assoc _ _ _).symm
  have hcT : Tendsto (fun t => C ^ exponent t) (𝓝[>] (0 : ℝ)) (𝓝 C) := by
    simpa [Function.comp_def] using (Real.continuousAt_rpow (C, 1) (Or.inl hC0.ne')).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds exponent_limit)
  have hxT : Tendsto (fun t => X ^ (1 - exponent t)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuousAt_rpow (X, 0) (Or.inl hX.ne')).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub exponent_limit))
  have htT : Tendsto (fun t : ℝ => 1 - t) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hId : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hId
  have hl : Tendsto (fun t => 2 * (C ^ exponent t * X ^ (1 - exponent t) * (1 - t)))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * C)) := by
    simpa using ((hcT.mul hxT).mul htT).const_mul 2
  have hbad := le_of_tendsto_of_tendsto hl (tendsto_weighted_gamma.mul moment_limit) hineq
  linarith
