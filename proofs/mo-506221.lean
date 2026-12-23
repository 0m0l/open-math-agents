import OMAStatements.S_mo_506221

open MeasureTheory Set Complex Metric
open scoped Real ENNReal ComplexConjugate

namespace MO506221

lemma cavg_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) (c : ℂ) (R : ℝ) :
    Real.circleAverage f c R = (2 * π)⁻¹ • ∫ θ in (-π)..π, f (circleMap c R θ) := by
  rw [Real.circleAverage_eq_integral_add (-π)]
  congr 1
  have := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * π)
    (fun θ => f (circleMap c R θ)) (-π)
  rw [this]
  congr 1 <;> ring

lemma norm_circleMap_sub_sq (ρ s t θ : ℝ) :
    ‖circleMap 0 ρ t - circleMap 0 s θ‖ ^ 2 = ρ ^ 2 + s ^ 2 - 2 * ρ * s * Real.cos (t - θ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [circleMap, zero_add, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq t, Real.sin_sq_add_cos_sq θ]

lemma norm_circleMap_sub_symm (ρ s t θ : ℝ) :
    ‖circleMap 0 ρ t - circleMap 0 s θ‖ = ‖circleMap 0 ρ θ - circleMap 0 s t‖ := by
  have h1 := norm_circleMap_sub_sq ρ s t θ
  have h2 := norm_circleMap_sub_sq ρ s θ t
  have : Real.cos (t - θ) = Real.cos (θ - t) := by
    rw [← Real.cos_neg]; ring_nf
  rw [this, ← h2] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1


lemma poisson_int {ρ s : ℝ} (hs0 : 0 ≤ s) (hsρ : s < ρ) (t : ℝ) :
    ∫ θ in (-π)..π, (1 / ‖circleMap 0 ρ t - circleMap 0 s θ‖ ^ 2 : ℝ) = 2 * π / (ρ ^ 2 - s ^ 2) := by
  have hρ : 0 < ρ := lt_of_le_of_lt hs0 hsρ
  have hw : circleMap 0 s t ∈ ball (0 : ℂ) ρ := by
    simp [abs_of_nonneg hs0, hsρ]
  have hd : DiffContOnCl ℂ (fun _ : ℂ => (1 : ℂ)) (ball 0 ρ) :=
    (differentiableOn_const (c := (1:ℂ))).diffContOnCl
  have h := hd.circleAverage_poissonKernel_smul' hw
  rw [cavg_symm] at h
  have h2 : ∀ θ : ℝ, ((‖circleMap 0 ρ θ - 0‖ ^ 2 - ‖circleMap 0 s t - 0‖ ^ 2) /
      ‖circleMap 0 ρ θ - 0 - (circleMap 0 s t - 0)‖ ^ 2) • (1:ℂ) =
      (((ρ^2 - s^2) * (1 / ‖circleMap 0 ρ t - circleMap 0 s θ‖ ^ 2) : ℝ) : ℂ) := by
    intro θ
    rw [norm_circleMap_sub_symm ρ s t θ]
    simp only [sub_zero, norm_circleMap_zero, sq_abs, Complex.real_smul, mul_one]
    congr 1
    ring
  simp_rw [h2] at h
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul] at h
  have h3 : (2 * π)⁻¹ * ((ρ^2 - s^2) *
      ∫ θ in (-π)..π, (1 / ‖circleMap 0 ρ t - circleMap 0 s θ‖ ^ 2 : ℝ)) = 1 := by
    rw [Complex.real_smul] at h
    exact_mod_cast h
  have hpos : 0 < ρ^2 - s^2 := by nlinarith
  have hpi := Real.pi_pos
  field_simp at h3 ⊢
  linarith

lemma deriv_formula (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (ball 0 1)) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) {z : ℂ} (hz : ‖z‖ < ρ) :
    deriv g z = Real.circleAverage (fun ζ => (ζ / (ζ - z) ^ 2) * (2 * ((g ζ).re : ℂ))) 0 ρ := by
  have hsph : ∀ ζ ∈ sphere (0:ℂ) ρ, ‖ζ‖ = ρ := fun ζ hζ => by simpa using hζ
  have hne : ∀ ζ ∈ sphere (0:ℂ) ρ, ζ - z ≠ 0 := by
    intro ζ hζ h0
    have : ζ = z := sub_eq_zero.mp h0
    rw [← this, hsph ζ hζ] at hz
    exact lt_irrefl _ hz
  have hgc : ContinuousOn g (sphere (0:ℂ) ρ) := by
    refine hg.continuousOn.mono ?_
    intro ζ hζ
    simp only [mem_ball, dist_zero_right, hsph ζ hζ, hρ1]
  have hkc : ContinuousOn (fun ζ : ℂ => ζ / (ζ - z) ^ 2) (sphere (0:ℂ) ρ) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro ζ hζ
    exact pow_ne_zero 2 (hne ζ hζ)
  -- step 1
  have h1 : deriv g z = Real.circleAverage (fun ζ => (ζ / (ζ - z) ^ 2) * g ζ) 0 ρ := by
    rw [Real.circleAverage_eq_circleIntegral hρ0.ne']
    rw [← Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable isOpen_ball
      (c := 0) (R := ρ) (closedBall_subset_ball hρ1) hg (by simpa using hz)]
    congr 1
    apply circleIntegral.integral_congr hρ0.le
    intro ζ hζ
    have hζ0 : ζ ≠ 0 := by
      intro h0
      have := hsph ζ hζ
      rw [h0, norm_zero] at this
      exact hρ0.ne this
    have := hne ζ hζ
    simp only [sub_zero, smul_eq_mul]
    field_simp
  -- step 2
  have h2 : Real.circleAverage (fun ζ => (ζ / (ζ - z) ^ 2) * conj (g ζ)) 0 ρ = 0 := by
    have hden : ∀ ζ ∈ closedBall (0:ℂ) ρ, (ρ:ℂ) ^ 2 - conj z * ζ ≠ 0 := by
      intro ζ hζ h0
      have hζ' : ‖ζ‖ ≤ ρ := by simpa using hζ
      have e1 : (ρ:ℂ) ^ 2 = conj z * ζ := sub_eq_zero.mp h0
      have e2 : ρ ^ 2 = ‖z‖ * ‖ζ‖ := by
        have := congrArg norm e1
        simpa [abs_of_pos hρ0] using this
      nlinarith [norm_nonneg z, norm_nonneg ζ]
    have hFd : ∀ ζ ∈ closedBall (0:ℂ) ρ, DifferentiableAt ℂ
        (fun ζ : ℂ => ((ρ:ℂ) ^ 2 * ζ / ((ρ:ℂ) ^ 2 - conj z * ζ) ^ 2) * g ζ) ζ := by
      intro ζ hζ
      have hgd : DifferentiableAt ℂ g ζ :=
        hg.differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball hρ1 hζ))
      have hd2 := pow_ne_zero 2 (hden ζ hζ)
      fun_prop (disch := assumption)
    have hF : Real.circleAverage
        (fun ζ : ℂ => ((ρ:ℂ) ^ 2 * ζ / ((ρ:ℂ) ^ 2 - conj z * ζ) ^ 2) * g ζ) 0 ρ = 0 := by
      rw [circleAverage_of_differentiable_on_off_countable countable_empty]
      · simp
      · rw [abs_of_pos hρ0]
        exact fun ζ hζ => (hFd ζ hζ).continuousAt.continuousWithinAt
      · rw [abs_of_pos hρ0]
        exact fun ζ hζ => hFd ζ (ball_subset_closedBall hζ.1)
    have hcongr : Set.EqOn (fun ζ => (ζ / (ζ - z) ^ 2) * conj (g ζ))
        (((Complex.conjCLE : ℂ →L[ℝ] ℂ) : ℂ → ℂ) ∘
          (fun ζ : ℂ => ((ρ:ℂ) ^ 2 * ζ / ((ρ:ℂ) ^ 2 - conj z * ζ) ^ 2) * g ζ))
        (sphere (0:ℂ) |ρ|) := by
      rw [abs_of_pos hρ0]
      intro ζ hζ
      have hζn := hsph ζ hζ
      have hc : ζ * conj ζ = (ρ:ℂ) ^ 2 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζn]; push_cast; ring
      have hζ0 : ζ ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hζn
        exact hρ0.ne hζn
      have hc0 : conj ζ ≠ 0 := by simpa using hζ0
      have hne' := hne ζ hζ
      simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul, map_div₀, map_pow, map_sub,
        Complex.conj_ofReal, Complex.conj_conj]
      congr 1
      rw [← hc]
      have : ζ * conj ζ - z * conj ζ = conj ζ * (ζ - z) := by ring
      rw [this]
      field_simp
    rw [Real.circleAverage_congr_sphere hcongr, ContinuousLinearMap.circleAverage_comp_comm, hF]
    · simp
    · apply ContinuousOn.circleIntegrable hρ0.le
      exact fun ζ hζ => (hFd ζ (sphere_subset_closedBall hζ)).continuousAt.continuousWithinAt
  have hi1 : CircleIntegrable (fun ζ => (ζ / (ζ - z) ^ 2) * g ζ) 0 ρ :=
    ContinuousOn.circleIntegrable hρ0.le (hkc.mul hgc)
  have hi2 : CircleIntegrable (fun ζ => (ζ / (ζ - z) ^ 2) * conj (g ζ)) 0 ρ :=
    ContinuousOn.circleIntegrable hρ0.le (hkc.mul (Complex.continuous_conj.comp_continuousOn hgc))
  have hsum : (fun ζ => (ζ / (ζ - z) ^ 2) * (2 * ((g ζ).re : ℂ))) =
      fun ζ => (ζ / (ζ - z) ^ 2) * g ζ + (ζ / (ζ - z) ^ 2) * conj (g ζ) := by
    funext ζ
    rw [← mul_add, Complex.add_conj]
    push_cast
    rfl
  rw [hsum, Real.circleAverage_fun_add hi1 hi2, ← h1, h2, add_zero]

lemma circleMap_sub_ne {ρ s : ℝ} (hs0 : 0 ≤ s) (hsρ : s < ρ) (t θ : ℝ) :
    circleMap 0 ρ t - circleMap 0 s θ ≠ 0 := by
  intro h
  have h1 : circleMap 0 ρ t = circleMap 0 s θ := sub_eq_zero.mp h
  have h2 := congrArg norm h1
  rw [norm_circleMap_zero, norm_circleMap_zero, abs_of_nonneg hs0,
    abs_of_pos (lt_of_le_of_lt hs0 hsρ)] at h2
  linarith

lemma K2 (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (ball 0 1)) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) {z : ℂ} (hz : ‖z‖ < ρ) :
    ‖deriv g z‖ₑ ≤ ENNReal.ofReal ((2 * π)⁻¹) * ∫⁻ t in Ioc (-π) π,
      ENNReal.ofReal (2 * ρ / ‖circleMap 0 ρ t - z‖ ^ 2) * ‖(g (circleMap 0 ρ t)).re‖ₑ := by
  rw [deriv_formula g hg hρ0 hρ1 hz, cavg_symm, enorm_smul]
  have h2pi : ‖(2 * π)⁻¹‖ₑ = ENNReal.ofReal ((2 * π)⁻¹) :=
    Real.enorm_eq_ofReal (by positivity)
  rw [h2pi]
  gcongr
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  apply lintegral_congr
  intro t
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [norm_mul, norm_div, norm_pow, norm_circleMap_zero, abs_of_pos hρ0, Complex.norm_real,
    Complex.norm_ofNat, Real.norm_eq_abs]
  ring

lemma K3 {ρ s : ℝ} (hs0 : 0 ≤ s) (hsρ : s < ρ) (t : ℝ) :
    ∫⁻ θ in Ioc (-π) π, ENNReal.ofReal (2 * ρ / ‖circleMap 0 ρ t - circleMap 0 s θ‖ ^ 2) =
      ENNReal.ofReal (2 * ρ * (2 * π / (ρ ^ 2 - s ^ 2))) := by
  have hρ0 : 0 < ρ := lt_of_le_of_lt hs0 hsρ
  rw [← poisson_int hs0 hsρ t, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    ofReal_integral_eq_lintegral_ofReal]
  · apply lintegral_congr
    intro θ
    congr 1
    ring
  · apply Continuous.integrableOn_Ioc
    have : ∀ θ : ℝ, ‖circleMap 0 ρ t - circleMap 0 s θ‖ ^ 2 ≠ 0 := fun θ =>
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (circleMap_sub_ne hs0 hsρ t θ))
    have hc : Continuous (fun θ : ℝ => circleMap 0 s θ) := continuous_circleMap 0 s
    fun_prop (disch := assumption)
  · exact Filter.Eventually.of_forall (fun θ => by positivity)

lemma meas_circleMap₂ : Measurable (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) :=
  Continuous.measurable (by unfold circleMap; fun_prop)

lemma M1_bound (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (ball 0 1)) (hm : Measurable g)
    {ρ s : ℝ} (hs0 : 0 ≤ s) (hsρ : s < ρ) (hρ1 : ρ < 1) :
    ∫⁻ θ in Ioc (-π) π, ‖deriv g (circleMap 0 s θ)‖ₑ ≤
      ENNReal.ofReal ((2 * π)⁻¹) * (ENNReal.ofReal (2 * ρ * (2 * π / (ρ ^ 2 - s ^ 2))) *
        ∫⁻ t in Ioc (-π) π, ‖(g (circleMap 0 ρ t)).re‖ₑ) := by
  have hρ0 : 0 < ρ := lt_of_le_of_lt hs0 hsρ
  have hmc1 : Measurable (fun p : ℝ × ℝ => circleMap 0 ρ p.2) :=
    (continuous_circleMap 0 ρ).measurable.comp measurable_snd
  have hmc2 : Measurable (fun p : ℝ × ℝ => circleMap 0 s p.1) :=
    (continuous_circleMap 0 s).measurable.comp measurable_fst
  calc ∫⁻ θ in Ioc (-π) π, ‖deriv g (circleMap 0 s θ)‖ₑ
      ≤ ∫⁻ θ in Ioc (-π) π, ENNReal.ofReal ((2 * π)⁻¹) * ∫⁻ t in Ioc (-π) π,
          ENNReal.ofReal (2 * ρ / ‖circleMap 0 ρ t - circleMap 0 s θ‖ ^ 2) *
            ‖(g (circleMap 0 ρ t)).re‖ₑ := by
        apply lintegral_mono
        intro θ
        exact K2 g hg hρ0 hρ1 (by simpa [abs_of_nonneg hs0] using hsρ)
    _ = ENNReal.ofReal ((2 * π)⁻¹) * ∫⁻ θ in Ioc (-π) π, ∫⁻ t in Ioc (-π) π,
          ENNReal.ofReal (2 * ρ / ‖circleMap 0 ρ t - circleMap 0 s θ‖ ^ 2) *
            ‖(g (circleMap 0 ρ t)).re‖ₑ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal ((2 * π)⁻¹) * ∫⁻ t in Ioc (-π) π, ∫⁻ θ in Ioc (-π) π,
          ENNReal.ofReal (2 * ρ / ‖circleMap 0 ρ t - circleMap 0 s θ‖ ^ 2) *
            ‖(g (circleMap 0 ρ t)).re‖ₑ := by
        rw [lintegral_lintegral_swap]
        apply Measurable.aemeasurable
        simp only [Function.uncurry_def]
        fun_prop
    _ = ENNReal.ofReal ((2 * π)⁻¹) * ∫⁻ t in Ioc (-π) π,
          ENNReal.ofReal (2 * ρ * (2 * π / (ρ ^ 2 - s ^ 2))) * ‖(g (circleMap 0 ρ t)).re‖ₑ := by
        congr 1
        apply lintegral_congr
        intro t
        rw [lintegral_mul_const' _ _ enorm_ne_top, K3 hs0 hsρ t]
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

lemma K1 (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (ball 0 1)) (h0 : g 0 = 0) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    ‖g (circleMap 0 r θ)‖ₑ ≤ ∫⁻ ρ in Ioc (1/2 : ℝ) ((1 + r)/2),
      2 * ‖deriv g (circleMap 0 (2 * ρ - 1) θ)‖ₑ := by
  have hle : (1/2 : ℝ) ≤ (1 + r)/2 := by linarith
  have hin : ∀ ρ ∈ uIcc (1/2 : ℝ) ((1+r)/2), circleMap 0 (2 * ρ - 1) θ ∈ ball (0:ℂ) 1 := by
    intro ρ hρ
    rw [uIcc_of_le hle] at hρ
    simp only [mem_ball, dist_zero_right, norm_circleMap_zero, abs_lt]
    constructor <;> linarith [hρ.1, hρ.2]
  have hderiv : ∀ ρ ∈ uIcc (1/2 : ℝ) ((1+r)/2),
      HasDerivAt (fun ρ : ℝ => g (circleMap 0 (2 * ρ - 1) θ))
        ((2 * exp (θ * I)) • deriv g (circleMap 0 (2 * ρ - 1) θ)) ρ := by
    intro ρ hρ
    have hgd : HasDerivAt g (deriv g (circleMap 0 (2 * ρ - 1) θ)) (circleMap 0 (2 * ρ - 1) θ) :=
      (hg.differentiableAt (isOpen_ball.mem_nhds (hin ρ hρ))).hasDerivAt
    have hφ : HasDerivAt (fun ρ : ℝ => circleMap 0 (2 * ρ - 1) θ) (2 * exp (θ * I)) ρ := by
      simp only [circleMap, zero_add]
      have h1 : HasDerivAt (fun ρ : ℝ => ((2 * ρ - 1 : ℝ) : ℂ)) 2 ρ := by
        have := (((hasDerivAt_id ρ).const_mul 2).sub_const 1).ofReal_comp
        simpa using this
      exact h1.mul_const _
    exact hgd.scomp ρ hφ
  have hcont : ContinuousOn (fun ρ : ℝ => (2 * exp (θ * I)) • deriv g (circleMap 0 (2 * ρ - 1) θ))
      (uIcc (1/2 : ℝ) ((1+r)/2)) := by
    have hc1 : ContinuousOn (fun ρ : ℝ => deriv g (circleMap 0 (2 * ρ - 1) θ))
        (uIcc (1/2 : ℝ) ((1+r)/2)) := by
      apply (hg.deriv isOpen_ball).continuousOn.comp _ hin
      apply Continuous.continuousOn
      unfold circleMap
      fun_prop
    exact hc1.const_smul (2 * exp (θ * I))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have e1 : (2 : ℝ) * ((1 + r) / 2) - 1 = r := by ring
  have e2 : (2 : ℝ) * (1 / 2) - 1 = 0 := by ring
  simp only [e1, e2, circleMap_zero_radius, Function.const_apply, h0, sub_zero] at hint
  rw [← hint, intervalIntegral.integral_of_le hle]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  apply lintegral_congr
  intro ρ
  rw [enorm_smul]
  congr 1
  rw [← ofReal_norm]
  simp

lemma ind_eq (φ : ℝ → ℝ≥0∞) {r : ℝ} (hr1 : r < 1) :
    ∫⁻ ρ in Ioc (1/2 : ℝ) ((1 + r)/2), φ ρ =
      ∫⁻ ρ in Ioo (1/2 : ℝ) 1, (if 2 * ρ - 1 ≤ r then 1 else 0) * φ ρ := by
  have h1 : ∀ ρ : ℝ, (if 2 * ρ - 1 ≤ r then (1:ℝ≥0∞) else 0) * φ ρ =
      (Iic ((1 + r)/2)).indicator φ ρ := by
    intro ρ
    by_cases h : 2 * ρ - 1 ≤ r
    · have : ρ ∈ Iic ((1+r)/2) := by simp only [mem_Iic]; linarith
      simp [h, this]
    · have : ρ ∉ Iic ((1+r)/2) := by simp only [mem_Iic]; linarith
      simp [h, this]
  simp_rw [h1]
  rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  congr 2
  ext ρ
  simp only [mem_Ioc, mem_inter_iff, mem_Iic, mem_Ioo]
  constructor
  · rintro ⟨a, b⟩
    exact ⟨b, a, by linarith⟩
  · rintro ⟨a, b, c⟩
    exact ⟨b, a⟩

lemma polar_lintegral (F : ℂ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z in ball (0:ℂ) 1, F z =
      ∫⁻ r in Ioo (0:ℝ) 1, ENNReal.ofReal r * ∫⁻ θ in Ioc (-π) π, F (circleMap 0 r θ) := by
  have hsymm : ∀ p : ℝ × ℝ, Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
    intro p
    rw [Complex.polarCoord_symm_apply]
    simp [circleMap, Complex.exp_mul_I]
  rw [← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm]
  have hG : Measurable ((ball (0:ℂ) 1).indicator F) := hF.indicator measurableSet_ball
  have htarget : polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-π) π := rfl
  rw [htarget, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
  · have hIoo : Ioo (0:ℝ) 1 = Iio 1 ∩ Ioi 0 := by
      ext x; simp only [mem_Ioo, mem_inter_iff, mem_Iio, mem_Ioi]; tauto
    rw [hIoo, ← Measure.restrict_restrict measurableSet_Iio, ← lintegral_indicator measurableSet_Iio]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hr0 : (0:ℝ) < r := hr
    simp only [hsymm, smul_eq_mul]
    by_cases hr1 : r < 1
    · have hmem : ∀ θ : ℝ, circleMap 0 r θ ∈ ball (0:ℂ) 1 := by
        intro θ
        simp only [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hr0, hr1]
      simp only [hmem, indicator_of_mem, mem_Iio, hr1]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, restrict_Ioo_eq_restrict_Ioc]
    · have hmem : ∀ θ : ℝ, circleMap 0 r θ ∉ ball (0:ℂ) 1 := by
        intro θ
        simp only [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hr0, hr1,
          not_false_eq_true]
      simp [hmem, hr1]
  · apply Measurable.aemeasurable
    simp only [hsymm]
    exact (measurable_fst.ennreal_ofReal).smul (hG.comp meas_circleMap₂)

lemma ennreal_comb (a c d : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (X : ℝ≥0∞) :
    ENNReal.ofReal a * (2 * (ENNReal.ofReal c * (ENNReal.ofReal d * X))) =
      ENNReal.ofReal (a * (2 * (c * d))) * X := by
  rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul (show (0:ℝ) ≤ 2 by norm_num),
    ENNReal.ofReal_mul hc, ENNReal.ofReal_ofNat]
  ring

lemma vol_ind {ρ : ℝ} (h1 : 1/2 < ρ) :
    ∫⁻ r in Ioo (0:ℝ) 1, (if 2 * ρ - 1 ≤ r then (1:ℝ≥0∞) else 0) = ENNReal.ofReal (2 * (1 - ρ)) := by
  have h : ∀ r : ℝ, (if 2 * ρ - 1 ≤ r then (1:ℝ≥0∞) else 0) = (Ici (2 * ρ - 1)).indicator 1 r := by
    intro r
    by_cases hr : 2 * ρ - 1 ≤ r
    · simp [hr]
    · simp [hr]
  simp_rw [h]
  rw [lintegral_indicator_one measurableSet_Ici, Measure.restrict_apply measurableSet_Ici]
  have hset : Ici (2 * ρ - 1) ∩ Ioo (0:ℝ) 1 = Ico (2 * ρ - 1) 1 := by
    ext x
    simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]
    constructor
    · rintro ⟨a, b, c⟩
      exact ⟨a, c⟩
    · rintro ⟨a, c⟩
      exact ⟨a, by linarith, c⟩
  rw [hset, Real.volume_Ico]
  congr 1
  ring

lemma P3 (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (ball 0 1)) (hm : Measurable g) (h0 : g 0 = 0) :
    ∫⁻ z in ball (0:ℂ) 1, ‖g z‖ₑ ≤ 16 * ∫⁻ z in ball (0:ℂ) 1, ‖(g z).re‖ₑ := by
  rw [polar_lintegral _ (by fun_prop), polar_lintegral _ (by fun_prop)]
  have hdm : Measurable (deriv g) := measurable_deriv g
  set U : ℝ → ℝ≥0∞ := fun ρ => ∫⁻ t in Ioc (-π) π, ‖(g (circleMap 0 ρ t)).re‖ₑ with hU
  set D1 : ℝ → ℝ≥0∞ := fun ρ => ∫⁻ θ in Ioc (-π) π, ‖deriv g (circleMap 0 (2 * ρ - 1) θ)‖ₑ
    with hD1
  have hmc : Measurable (fun p : ℝ × ℝ => circleMap 0 (2 * p.1 - 1) p.2) :=
    Continuous.measurable (by unfold circleMap; fun_prop)
  have hD1m : Measurable D1 :=
    Measurable.lintegral_prod_right'
      (f := fun p : ℝ × ℝ => ‖deriv g (circleMap 0 (2 * p.1 - 1) p.2)‖ₑ) (by fun_prop)
  have hite : Measurable (fun p : ℝ × ℝ => (if 2 * p.2 - 1 ≤ p.1 then (1:ℝ≥0∞) else 0)) :=
    Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) measurable_const measurable_const
  calc ∫⁻ r in Ioo (0:ℝ) 1, ENNReal.ofReal r * ∫⁻ θ in Ioc (-π) π, ‖g (circleMap 0 r θ)‖ₑ
      ≤ ∫⁻ r in Ioo (0:ℝ) 1, ∫⁻ ρ in Ioo (1/2 : ℝ) 1,
          (if 2 * ρ - 1 ≤ r then 1 else 0) * (2 * D1 ρ) := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro r hr
        calc ENNReal.ofReal r * ∫⁻ θ in Ioc (-π) π, ‖g (circleMap 0 r θ)‖ₑ
            ≤ 1 * ∫⁻ θ in Ioc (-π) π, ‖g (circleMap 0 r θ)‖ₑ := by
              gcongr
              exact ENNReal.ofReal_le_one.mpr hr.2.le
          _ = ∫⁻ θ in Ioc (-π) π, ‖g (circleMap 0 r θ)‖ₑ := one_mul _
          _ ≤ ∫⁻ θ in Ioc (-π) π, ∫⁻ ρ in Ioo (1/2 : ℝ) 1,
                (if 2 * ρ - 1 ≤ r then 1 else 0) *
                  (2 * ‖deriv g (circleMap 0 (2 * ρ - 1) θ)‖ₑ) := by
              apply lintegral_mono
              intro θ
              show _ ≤ ∫⁻ ρ in Ioo (1/2 : ℝ) 1, (if 2 * ρ - 1 ≤ r then 1 else 0) *
                  (2 * ‖deriv g (circleMap 0 (2 * ρ - 1) θ)‖ₑ)
              rw [← ind_eq _ hr.2]
              exact K1 g hg h0 hr.1 hr.2 θ
          _ = ∫⁻ ρ in Ioo (1/2 : ℝ) 1, ∫⁻ θ in Ioc (-π) π,
                (if 2 * ρ - 1 ≤ r then 1 else 0) *
                  (2 * ‖deriv g (circleMap 0 (2 * ρ - 1) θ)‖ₑ) := by
              rw [lintegral_lintegral_swap]
              apply Measurable.aemeasurable
              simp only [Function.uncurry_def]
              have h1 : Measurable (fun p : ℝ × ℝ => (if 2 * p.2 - 1 ≤ r then (1:ℝ≥0∞) else 0)) :=
                Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop))
                  measurable_const measurable_const
              have h3 : Measurable (fun p : ℝ × ℝ => ‖deriv g (circleMap 0 (2 * p.2 - 1) p.1)‖ₑ) :=
                (hdm.comp (hmc.comp measurable_swap)).enorm
              exact h1.mul (h3.const_mul 2)
          _ = ∫⁻ ρ in Ioo (1/2 : ℝ) 1, (if 2 * ρ - 1 ≤ r then 1 else 0) * (2 * D1 ρ) := by
              apply lintegral_congr
              intro ρ
              rw [lintegral_const_mul' _ _ (by split_ifs <;> simp),
                lintegral_const_mul' _ _ (by simp)]
    _ = ∫⁻ ρ in Ioo (1/2 : ℝ) 1, ∫⁻ r in Ioo (0:ℝ) 1,
          (if 2 * ρ - 1 ≤ r then 1 else 0) * (2 * D1 ρ) := by
        rw [lintegral_lintegral_swap]
        apply Measurable.aemeasurable
        simp only [Function.uncurry_def]
        exact hite.mul ((hD1m.comp measurable_snd).const_mul 2)
    _ = ∫⁻ ρ in Ioo (1/2 : ℝ) 1, ENNReal.ofReal (2 * (1 - ρ)) * (2 * D1 ρ) := by
        apply setLIntegral_congr_fun measurableSet_Ioo
        intro ρ hρ
        have hm1 : Measurable (fun r : ℝ => (if 2 * ρ - 1 ≤ r then (1:ℝ≥0∞) else 0)) :=
          Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop))
            measurable_const measurable_const
        simp only
        rw [lintegral_mul_const _ hm1, vol_ind hρ.1]
    _ ≤ ∫⁻ ρ in Ioo (1/2 : ℝ) 1, 16 * (ENNReal.ofReal ρ * U ρ) := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro ρ hρ
        have hρ1 : (1/2 : ℝ) < ρ := hρ.1
        have hρ2 : ρ < 1 := hρ.2
        have hM := M1_bound g hg hm (ρ := ρ) (s := 2 * ρ - 1) (by linarith) (by linarith) hρ2
        have hreal : 2 * (1 - ρ) * (2 * ((2 * π)⁻¹ * (2 * ρ * (2 * π / (ρ ^ 2 - (2 * ρ - 1) ^ 2)))))
            ≤ 16 * ρ := by
          have e : ρ ^ 2 - (2 * ρ - 1) ^ 2 = (1 - ρ) * (3 * ρ - 1) := by ring
          have hp1 : 0 < 1 - ρ := by linarith
          have hp2 : 0 < 3 * ρ - 1 := by linarith
          have hpi := Real.pi_pos
          rw [e]
          have e2 : 2 * (1 - ρ) * (2 * ((2 * π)⁻¹ * (2 * ρ * (2 * π / ((1 - ρ) * (3 * ρ - 1))))))
              = 8 * ρ / (3 * ρ - 1) := by
            field_simp
            ring
          rw [e2, div_le_iff₀ hp2]
          nlinarith
        calc ENNReal.ofReal (2 * (1 - ρ)) * (2 * D1 ρ)
            ≤ ENNReal.ofReal (2 * (1 - ρ)) * (2 * (ENNReal.ofReal ((2 * π)⁻¹) *
                (ENNReal.ofReal (2 * ρ * (2 * π / (ρ ^ 2 - (2 * ρ - 1) ^ 2))) * U ρ))) := by
              gcongr
          _ = ENNReal.ofReal (2 * (1 - ρ) * (2 * ((2 * π)⁻¹ *
                (2 * ρ * (2 * π / (ρ ^ 2 - (2 * ρ - 1) ^ 2)))))) * U ρ := by
              exact ennreal_comb _ _ _ (by linarith) (by positivity) _
          _ ≤ ENNReal.ofReal (16 * ρ) * U ρ := by
              gcongr
          _ = 16 * (ENNReal.ofReal ρ * U ρ) := by
              rw [ENNReal.ofReal_mul (by norm_num), mul_assoc]
              simp
    _ ≤ ∫⁻ ρ in Ioo (0 : ℝ) 1, 16 * (ENNReal.ofReal ρ * U ρ) :=
        lintegral_mono_set (Ioo_subset_Ioo (by norm_num) le_rfl)
    _ = 16 * ∫⁻ ρ in Ioo (0:ℝ) 1, ENNReal.ofReal ρ * U ρ :=
        lintegral_const_mul' _ _ (by simp)

lemma P1 (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (ball 0 1)) (hm : Measurable g) (h0 : g 0 = 0)
    (hint : IntegrableOn (fun z => (g z).re) (ball (0:ℂ) 1)) :
    ∫ z in ball (0:ℂ) 1, (g z).re = 0 := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint]
  rw [polar_lintegral _ (by fun_prop), polar_lintegral _ (by fun_prop)]
  have key : ∀ r ∈ Ioo (0:ℝ) 1,
      ∫⁻ θ in Ioc (-π) π, ENNReal.ofReal ((g (circleMap 0 r θ)).re) =
        ∫⁻ θ in Ioc (-π) π, ENNReal.ofReal (-(g (circleMap 0 r θ)).re) := by
    intro r hr
    have hmv : Real.circleAverage g 0 r = g 0 := by
      apply circleAverage_of_differentiable_on_off_countable countable_empty
      · rw [abs_of_pos hr.1]
        exact hg.continuousOn.mono (closedBall_subset_ball hr.2)
      · rw [abs_of_pos hr.1]
        intro z hz
        exact hg.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hr.2.le hz.1))
    rw [cavg_symm, h0] at hmv
    have hpi := Real.pi_pos
    have hI : ∫ θ in (-π)..π, g (circleMap 0 r θ) = 0 := by
      rcases smul_eq_zero.mp hmv with h | h
      · exact absurd h (by positivity)
      · exact h
    have hcont : Continuous (fun θ : ℝ => g (circleMap 0 r θ)) := by
      apply hg.continuousOn.comp_continuous (continuous_circleMap 0 r)
      intro θ
      simp only [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1, hr.2]
    have hre : ∫ θ in (-π)..π, (g (circleMap 0 r θ)).re = 0 := by
      have := Complex.reCLM.intervalIntegral_comp_comm
        (hcont.intervalIntegrable (μ := volume) (-π) π)
      simp only [Complex.reCLM_apply] at this
      rw [this, hI]
      simp
    rw [intervalIntegral.integral_of_le (by linarith)] at hre
    have hi : IntegrableOn (fun θ : ℝ => (g (circleMap 0 r θ)).re) (Ioc (-π) π) :=
      (Complex.continuous_re.comp hcont).integrableOn_Ioc (μ := volume)
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi] at hre
    have hA := hi.lintegral_lt_top
    have hB := hi.neg.lintegral_lt_top
    have := sub_eq_zero.mp hre
    exact (ENNReal.toReal_eq_toReal_iff' hA.ne hB.ne).mp this
  have : ∫⁻ r in Ioo (0:ℝ) 1, ENNReal.ofReal r *
        ∫⁻ θ in Ioc (-π) π, ENNReal.ofReal ((g (circleMap 0 r θ)).re) =
      ∫⁻ r in Ioo (0:ℝ) 1, ENNReal.ofReal r *
        ∫⁻ θ in Ioc (-π) π, ENNReal.ofReal (-(g (circleMap 0 r θ)).re) := by
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro r hr
    simp only
    rw [key r hr]
  rw [this, sub_self]

lemma pt_ineq_aux (N w m : ℝ) (hN0 : 0 ≤ N) (hw1 : w ≤ N) (hw2 : -N ≤ w)
    (hm2 : m ^ 2 = w ^ 2) :
    N * (N + w) ≤ ((1 + 1/16384) * N + w / 2 - m / 256) ^ 2 := by
  by_cases hδ : 0 ≤ N / 16384 - m / 256
  · nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * N + w) hδ, sq_nonneg (N / 16384 - m / 256),
      sq_nonneg w]
  · have hδ' := not_le.mp hδ
    nlinarith [mul_nonneg (by linarith : 0 ≤ 3 * N - (2 * N + w))
      (by linarith : 0 ≤ -(N / 16384 - m / 256)), sq_nonneg (m / 2 - 3 * N / 256), sq_nonneg N,
      sq_nonneg (N / 16384 - m / 256)]

lemma pt_ineq (a n : ℝ) (ha0 : 0 ≤ a) (han : a ≤ n) :
    Real.sqrt 2 * (n * a) ≤
      (1 + 1/16384) * n ^ 2 + (2 * a ^ 2 - n ^ 2) / 2 - |2 * a ^ 2 - n ^ 2| / 256 := by
  have hn : 0 ≤ n := le_trans ha0 han
  have hN0 : 0 ≤ n ^ 2 := sq_nonneg n
  have ha2 : a ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ ha0 han 2
  have hw1 : 2 * a ^ 2 - n ^ 2 ≤ n ^ 2 := by linarith
  have hw2 : -n ^ 2 ≤ 2 * a ^ 2 - n ^ 2 := by nlinarith [sq_nonneg a]
  have hm0 : 0 ≤ |2 * a ^ 2 - n ^ 2| := abs_nonneg _
  have hm1 : |2 * a ^ 2 - n ^ 2| ≤ n ^ 2 := abs_le.mpr ⟨hw2, hw1⟩
  have hm2 : |2 * a ^ 2 - n ^ 2| ^ 2 = (2 * a ^ 2 - n ^ 2) ^ 2 := sq_abs _
  have hQ0 : 0 ≤ (1 + 1/16384) * n ^ 2 + (2 * a ^ 2 - n ^ 2) / 2 - |2 * a ^ 2 - n ^ 2| / 256 := by
    linarith
  have hsq : (Real.sqrt 2 * (n * a)) ^ 2 ≤
      ((1 + 1/16384) * n ^ 2 + (2 * a ^ 2 - n ^ 2) / 2 - |2 * a ^ 2 - n ^ 2| / 256) ^ 2 := by
    have e : (Real.sqrt 2 * (n * a)) ^ 2 = n ^ 2 * (n ^ 2 + (2 * a ^ 2 - n ^ 2)) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    rw [e]
    exact pt_ineq_aux _ _ _ hN0 hw1 hw2 hm2
  exact (pow_le_pow_iff_left₀ (by positivity) hQ0 two_ne_zero).mp hsq

lemma ratio_le (h : ℂ → ℂ) (hd : DifferentiableOn ℂ h (ball (0:ℂ) 1)) (h0 : h 0 = 0)
    (hL : MemLp h 2 (volume.restrict (ball (0:ℂ) 1))) :
    Real.sqrt 2 * ((∫ z in ball (0:ℂ) 1, ‖h z‖ * |(h z).re|) / π) /
      ((∫ z in ball (0:ℂ) 1, ‖h z‖ ^ 2) / π) ≤ 1 - 3 / 16384 := by
  classical
  have hh'm : Measurable ((ball (0:ℂ) 1).indicator h) := by
    rw [← Set.piecewise_eq_indicator]
    exact ContinuousOn.measurable_piecewise hd.continuousOn continuousOn_const measurableSet_ball
  set g : ℂ → ℂ := fun z => ((ball (0:ℂ) 1).indicator h z) ^ 2 with hgdef
  have hgm : Measurable g := hh'm.pow_const 2
  have heq : ∀ z ∈ ball (0:ℂ) 1, g z = h z ^ 2 := fun z hz => by
    simp only [hgdef, indicator_of_mem hz]
  have hgd : DifferentiableOn ℂ g (ball 0 1) := (hd.pow 2).congr heq
  have hg0 : g 0 = 0 := by
    rw [heq 0 (mem_ball_self one_pos), h0]
    simp
  have hsq : IntegrableOn (fun z => ‖h z‖ ^ 2) (ball (0:ℂ) 1) :=
    (memLp_two_iff_integrable_sq_norm hL.1).mp hL
  have hgn : ∀ z ∈ ball (0:ℂ) 1, ‖g z‖ = ‖h z‖ ^ 2 := by
    intro z hz
    rw [heq z hz, norm_pow]
  have hgi : IntegrableOn g (ball (0:ℂ) 1) := by
    refine Integrable.mono' hsq hgm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [hgn z hz]
  have hrei : IntegrableOn (fun z => (g z).re) (ball (0:ℂ) 1) := hgi.re
  have habsi : IntegrableOn (fun z => |(g z).re|) (ball (0:ℂ) 1) := hrei.abs
  have hni : IntegrableOn (fun z => ‖g z‖) (ball (0:ℂ) 1) := hgi.norm
  have hf1i : IntegrableOn (fun z => ‖h z‖ * |(h z).re|) (ball (0:ℂ) 1) := by
    refine Integrable.mono' hsq ?_ ?_
    · exact hL.1.norm.mul (Complex.continuous_re.comp_aestronglyMeasurable hL.1).norm
    · filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_two]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (norm_nonneg _)
  have hP1 : ∫ z in ball (0:ℂ) 1, (g z).re = 0 := P1 g hgd hgm hg0 hrei
  have hP3 : ∫ z in ball (0:ℂ) 1, ‖g z‖ ≤ 16 * ∫ z in ball (0:ℂ) 1, |(g z).re| := by
    have h3 := P3 g hgd hgm hg0
    have e1 : ∫ z in ball (0:ℂ) 1, ‖g z‖ = (∫⁻ z in ball (0:ℂ) 1, ‖g z‖ₑ).toReal :=
      integral_norm_eq_lintegral_enorm hgm.aestronglyMeasurable
    have e2 : ∫ z in ball (0:ℂ) 1, |(g z).re| = (∫⁻ z in ball (0:ℂ) 1, ‖(g z).re‖ₑ).toReal :=
      integral_norm_eq_lintegral_enorm (f := fun z => (g z).re) hrei.1
    have hfin : ∫⁻ z in ball (0:ℂ) 1, ‖(g z).re‖ₑ ≠ ∞ := hrei.2.ne
    rw [e1, e2]
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hfin) h3
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at this
  have hpt : ∀ z ∈ ball (0:ℂ) 1, Real.sqrt 2 * (‖h z‖ * |(h z).re|) ≤
      (1 + 1 / 16384) * ‖g z‖ + (g z).re / 2 - |(g z).re| / 256 := by
    intro z hz
    have key := pt_ineq |(h z).re| ‖h z‖ (abs_nonneg _) (Complex.abs_re_le_norm _)
    have e1 : ‖g z‖ = ‖h z‖ ^ 2 := hgn z hz
    have e2 : (g z).re = 2 * |(h z).re| ^ 2 - ‖h z‖ ^ 2 := by
      rw [heq z hz, sq_abs, Complex.sq_norm, Complex.normSq_apply, pow_two, Complex.mul_re]
      ring
    rw [e1, e2]
    exact key
  have I1 : IntegrableOn (fun z => (1 + 1 / 16384) * ‖g z‖) (ball (0:ℂ) 1) := hni.const_mul _
  have I2 : IntegrableOn (fun z => (g z).re / 2) (ball (0:ℂ) 1) := hrei.div_const 2
  have I3 : IntegrableOn (fun z => |(g z).re| / 256) (ball (0:ℂ) 1) := habsi.div_const 256
  have I12 : IntegrableOn (fun z => (1 + 1 / 16384) * ‖g z‖ + (g z).re / 2) (ball (0:ℂ) 1) :=
    I1.add I2
  have I123 : IntegrableOn
      (fun z => (1 + 1 / 16384) * ‖g z‖ + (g z).re / 2 - |(g z).re| / 256) (ball (0:ℂ) 1) :=
    I12.sub I3
  have hmono := setIntegral_mono_on (hf1i.const_mul (Real.sqrt 2)) I123 measurableSet_ball hpt
  rw [integral_sub I12 I3, integral_add I1 I2, integral_const_mul, integral_const_mul,
    integral_div, integral_div, hP1] at hmono
  have hN : ∫ z in ball (0:ℂ) 1, ‖h z‖ ^ 2 = ∫ z in ball (0:ℂ) 1, ‖g z‖ :=
    setIntegral_congr_fun measurableSet_ball (fun z hz => (hgn z hz).symm)
  rw [← hN] at hmono hP3
  have hN0 : 0 ≤ ∫ z in ball (0:ℂ) 1, ‖h z‖ ^ 2 :=
    integral_nonneg (fun z => by positivity)
  set A := ∫ z in ball (0:ℂ) 1, ‖h z‖ * |(h z).re| with hA
  set N := ∫ z in ball (0:ℂ) 1, ‖h z‖ ^ 2 with hNdef
  have hmain : Real.sqrt 2 * A ≤ (1 - 3 / 16384) * N := by linarith
  have hpi := Real.pi_pos
  rcases hN0.eq_or_lt with hz | hpos
  · rw [← hz]
    simp
    norm_num
  · have e : Real.sqrt 2 * (A / π) / (N / π) = Real.sqrt 2 * A / N := by
      field_simp
    rw [e, div_le_iff₀ hpos]
    exact hmain

end MO506221

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506221.main) := by
  intro hmain
  have hle : sSup {r : ℝ | ∃ h : ℂ → ℂ, DifferentiableOn ℂ h OMA.S_mo_506221.disk ∧ h 0 = 0 ∧
      MemLp h 2 (volume.restrict OMA.S_mo_506221.disk) ∧
      (∃ z ∈ OMA.S_mo_506221.disk, h z ≠ 0) ∧ r = OMA.S_mo_506221.ratio h} ≤ 1 - 3 / 16384 := by
    apply Real.sSup_le
    · rintro r ⟨h, hd, h0, hL, -, rfl⟩
      exact MO506221.ratio_le h hd h0 hL
    · norm_num
  rw [hmain] at hle
  norm_num at hle
