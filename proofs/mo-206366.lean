import OMAStatements.S_mo_206366
import Mathlib

namespace OMA.W276e

open MeasureTheory Complex
open scoped FourierTransform ENNReal

noncomputable def u : ℝ → ℂ := Set.indicator (Set.Icc (0:ℝ) 1) (fun _ => (1:ℂ))

theorem u_memLp (p : ℝ≥0∞) : MemLp u p volume :=
  memLp_indicator_const p measurableSet_Icc (1:ℂ) (Or.inr (by simp))

theorem u_int : Integrable u volume := memLp_one_iff_integrable.1 (u_memLp 1)

theorem uhat_eq (ξ : ℝ) (hξ : ξ ≠ 0) :
    𝓕 u ξ = (Complex.exp ((↑(-2 * Real.pi * ξ) * I) * 1) -
      Complex.exp ((↑(-2 * Real.pi * ξ) * I) * 0)) / (↑(-2 * Real.pi * ξ) * I) := by
  rw [Real.fourier_eq']
  have : (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * inner ℝ v ξ) * I) • u v) =
      Set.indicator (Set.Icc 0 1) (fun v : ℝ => Complex.exp ((↑(-2 * Real.pi * ξ) * I) * v)) := by
    funext v
    by_cases hv : v ∈ Set.Icc (0:ℝ) 1
    · simp only [u, Set.indicator_of_mem hv, smul_eq_mul, mul_one]
      congr 1; push_cast; simp; ring
    · simp [u, hv]
  rw [this, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have := integral_exp_mul_complex (a := 0) (b := 1) (c := ↑(-2 * Real.pi * ξ) * I) (by
    apply mul_ne_zero _ I_ne_zero
    exact_mod_cast (by positivity : (-2 * Real.pi * ξ) ≠ 0))
  simpa using this

theorem uhat_le1 (ξ : ℝ) : ‖𝓕 u ξ‖ ≤ 1 := by
  refine (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans (le_of_eq ?_)
  have : (fun v => ‖u v‖) = Set.indicator (Set.Icc (0:ℝ) 1) (fun _ => (1:ℝ)) := by
    funext v; by_cases hv : v ∈ Set.Icc (0:ℝ) 1 <;> simp [u, hv]
  rw [this, integral_indicator measurableSet_Icc]
  simp

theorem uhat_le2 (ξ : ℝ) (hξ : ξ ≠ 0) : ‖𝓕 u ξ‖ ≤ 1 / (Real.pi * |ξ|) := by
  rw [uhat_eq ξ hξ, norm_div]
  have h1 : ‖Complex.exp ((↑(-2 * Real.pi * ξ) * I) * 1) -
      Complex.exp ((↑(-2 * Real.pi * ξ) * I) * 0)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [mul_one, mul_zero, Complex.norm_exp_ofReal_mul_I, Complex.exp_zero, norm_one]; norm_num
  have h2 : ‖(↑(-2 * Real.pi * ξ) * I : ℂ)‖ = 2 * Real.pi * |ξ| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
    simp [abs_of_pos Real.pi_pos]
  rw [h2, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h1 (le_of_lt (mul_pos Real.pi_pos (abs_pos.2 hξ)))]

theorem uhat_le3 (ξ : ℝ) : ‖𝓕 u ξ‖ ≤ 2 / (1 + |ξ|) := by
  have ha := abs_nonneg ξ
  rw [le_div_iff₀ (by positivity)]
  rcases le_or_gt (|ξ|) 1 with h | h
  · nlinarith [uhat_le1 ξ, norm_nonneg (𝓕 u ξ)]
  · have hξ : ξ ≠ 0 := by intro h0; rw [h0, abs_zero] at h; linarith
    have h2 := uhat_le2 ξ hξ
    rw [le_div_iff₀ (by positivity)] at h2
    have e1 := mul_le_mul_of_nonneg_left h.le (norm_nonneg (𝓕 u ξ))
    have e2 := mul_le_mul_of_nonneg_left Real.pi_gt_three.le
      (mul_nonneg (norm_nonneg (𝓕 u ξ)) ha)
    nlinarith [norm_nonneg (𝓕 u ξ)]

noncomputable def hdom (ξ : ℝ) : ℝ := 1 / ((1 + |ξ|) * Real.sqrt (1 + |ξ|))

theorem hdom_int : Integrable hdom volume := by
  have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2) (by simp; norm_num)
  refine this.congr (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [hdom, Real.norm_eq_abs]
  have hp : 0 < 1 + |ξ| := by positivity
  rw [Real.rpow_neg hp.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp,
    Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]

theorem fourier_cont : Continuous (𝓕 u) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by fun_prop) u_int

theorem uhat_memLp : MemLp (𝓕 u) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm fourier_cont.aestronglyMeasurable]
  refine Integrable.mono' (hdom_int.const_mul 4)
    (fourier_cont.norm.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
  have h3 := uhat_le3 ξ
  have hp : 0 < 1 + |ξ| := by positivity
  have hs : Real.sqrt (1 + |ξ|) ≤ 1 + |ξ| := by
    rw [Real.sqrt_le_left hp.le]; nlinarith [abs_nonneg ξ]
  have hs0 : 0 < Real.sqrt (1 + |ξ|) := Real.sqrt_pos.2 hp
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hdom]
  have : ‖𝓕 u ξ‖ ^ 2 ≤ (2 / (1 + |ξ|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  refine this.trans ?_
  rw [div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hs hp.le]

noncomputable def g0 (ξ : ℝ) : ℂ := (↑((2 * Real.pi * |ξ|) ^ (1 / 4 : ℝ)) : ℂ) * 𝓕 u ξ

theorem g0_cont : Continuous g0 := by
  unfold g0
  refine Continuous.mul ?_ fourier_cont
  exact Complex.continuous_ofReal.comp
    (Real.continuous_rpow_const (by norm_num) |>.comp (by fun_prop))

theorem g0_memLp : MemLp g0 2 volume := by
  have hm : AEStronglyMeasurable g0 volume := g0_cont.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine Integrable.mono' (hdom_int.const_mul 12)
    (hm.norm.pow 2) (Filter.Eventually.of_forall fun ξ => ?_)
  have h3 := uhat_le3 ξ
  have ha := abs_nonneg ξ
  have hp : 0 < 1 + |ξ| := by positivity
  have hs : Real.sqrt (1 + |ξ|) ≤ 1 + |ξ| := by
    rw [Real.sqrt_le_left hp.le]; nlinarith [abs_nonneg ξ]
  have hs0 : 0 < Real.sqrt (1 + |ξ|) := Real.sqrt_pos.2 hp
  have hx : 0 ≤ 2 * Real.pi * |ξ| := by positivity
  have hq : ((2 * Real.pi * |ξ|) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (2 * Real.pi * |ξ|) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, Real.sqrt_eq_rpow]; norm_num
  have hsq : Real.sqrt (2 * Real.pi * |ξ|) * Real.sqrt (1 + |ξ|) ≤ 3 * (1 + |ξ|) := by
    rw [← Real.sqrt_mul hx]
    rw [Real.sqrt_le_left (by positivity)]
    have := mul_le_mul_of_nonneg_right Real.pi_lt_four.le
      (mul_nonneg ha hp.le)
    nlinarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hdom, g0, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), hq]
  have : ‖𝓕 u ξ‖ ^ 2 ≤ (2 / (1 + |ξ|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  refine (mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)).trans ?_
  rw [div_pow, mul_one_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0:ℝ) ≤ 4 * (1 + |ξ|))]

theorem fourier_U : (𝓕 ((u_memLp 2).toLp u) : Lp ℂ 2 (volume : Measure ℝ)) =
    uhat_memLp.toLp (𝓕 u) := by
  have hinj : Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume : Measure ℝ) 2) :=
    LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot
  apply hinj
  simp only [Lp.toTemperedDistributionCLM_apply]
  rw [← Lp.fourier_toTemperedDistribution_eq]
  ext φ
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply ((u_memLp 2).toLp u),
    Lp.toTemperedDistribution_apply (uhat_memLp.toLp (𝓕 u))]
  have e1 : ∫ x, (𝓕 φ) x • ((u_memLp 2).toLp u) x = ∫ x, (𝓕 φ) x • u x := by
    apply integral_congr_ae
    filter_upwards [(u_memLp 2).coeFn_toLp] with x hx
    rw [hx]
  have e2 : ∫ x, φ x • (uhat_memLp.toLp (𝓕 u)) x = ∫ x, φ x • 𝓕 u x := by
    apply integral_congr_ae
    filter_upwards [uhat_memLp.coeFn_toLp] with x hx
    rw [hx]
  rw [e1, e2]
  have key := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.lsmul ℂ ℂ) (L := innerₗ ℝ) Real.continuous_fourierChar
    continuous_inner u_int (φ.integrable (μ := volume))
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] at key ⊢
  have hflip : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
    ext; simp
  rw [hflip] at key
  have hc : ∀ x, (𝓕 φ) x = 𝓕 (⇑φ) x := fun x => by rw [SchwartzMap.fourier_coe]
  simp_rw [hc, mul_comm _ (u _), mul_comm (φ _)]
  exact key.symm

theorem g0_half : g0 (1 / 2) ≠ 0 := by
  unfold g0
  apply mul_ne_zero
  · norm_num
    positivity
  · rw [uhat_eq _ (by norm_num)]
    have h : (↑(-2 * Real.pi * (1 / 2 : ℝ)) * I : ℂ) = -(↑Real.pi * I) := by push_cast; ring
    rw [h, mul_one, mul_zero, Complex.exp_zero, Complex.exp_neg, Complex.exp_pi_mul_I]
    apply div_ne_zero
    · norm_num
    · exact neg_ne_zero.2 (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero)

noncomputable def F (z : ℂ) : ℂ := 3 * z ^ 2 - 2 * z ^ 3

theorem F_deriv (z : ℂ) : deriv F z = 6 * z - 6 * z ^ 2 := by
  have h := ((hasDerivAt_pow 2 z).const_mul 3).sub ((hasDerivAt_pow 3 z).const_mul 2)
  have : deriv F z = 3 * (↑2 * z ^ (2 - 1)) - 2 * (↑3 * z ^ (3 - 1)) := h.deriv
  rw [this]; norm_num; ring

theorem Fu : F ∘ u = u := by
  funext x
  by_cases hx : x ∈ Set.Icc (0:ℝ) 1 <;> simp [u, hx, F]
  norm_num

theorem dFu : deriv F ∘ u = 0 := by
  funext x
  by_cases hx : x ∈ Set.Icc (0:ℝ) 1 <;> simp [u, hx, F_deriv]

theorem solution_aux : ∃ (s p q r : ℝ), 0 < s ∧ s < 1 ∧ 1 < p ∧ 1 < q ∧ 1 < r ∧
      r⁻¹ = p⁻¹ + q⁻¹ ∧
      ∃ (F : ℂ → ℂ) (u du dFu : ℝ → ℂ),
        ContDiff ℂ 1 F ∧ F 0 = 0 ∧ MemLp u ∞ volume ∧
        MemLp (deriv F ∘ u) (ENNReal.ofReal p) volume ∧
        MemLp du (ENNReal.ofReal q) volume ∧
        ChristWeinstein.HasFractionalDerivative s u du ∧
        ChristWeinstein.HasFractionalDerivative s (F ∘ u) dFu ∧
        ∀ C : ℝ≥0∞, ¬ eLpNorm dFu (ENNReal.ofReal r) volume ≤
          C * eLpNorm (deriv F ∘ u) (ENNReal.ofReal p) volume *
            eLpNorm du (ENNReal.ofReal q) volume := by
  set U : Lp ℂ 2 (volume : Measure ℝ) := (u_memLp 2).toLp u with hU
  let g1 : ℝ → ℂ := fun ξ => (↑((2 * Real.pi * |ξ|) ^ (1 / 4 : ℝ)) : ℂ) *
    (𝓕 U : Lp ℂ 2 (volume : Measure ℝ)) ξ
  have hFU : ⇑(𝓕 U : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 𝓕 u := by
    rw [hU, fourier_U]; exact uhat_memLp.coeFn_toLp
  have hg10 : g1 =ᵐ[volume] g0 := by
    filter_upwards [hFU] with ξ hξ
    simp only [g1, g0, hξ]
  have hg1 : MemLp g1 2 volume := g0_memLp.ae_eq hg10.symm
  set D : Lp ℂ 2 (volume : Measure ℝ) := 𝓕⁻ (hg1.toLp g1) with hD
  have hFD : (𝓕 D : Lp ℂ 2 (volume : Measure ℝ)) = hg1.toLp g1 := by
    rw [hD, FourierInvPair.fourier_fourierInv_eq]
  have hfrac : ChristWeinstein.HasFractionalDerivative (1 / 4) u ⇑D := by
    refine ⟨u_memLp 2, Lp.memLp D, ?_⟩
    unfold ChristWeinstein.IsFractionalDerivative
    rw [Lp.toLp_coeFn D (Lp.memLp D), hFD]
    exact hg1.coeFn_toLp
  refine ⟨1 / 4, 4, 2, 4 / 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, F, u, ⇑D, ⇑D, by unfold F; fun_prop, by simp [F], u_memLp ⊤, ?_, ?_, hfrac,
    by rw [Fu]; exact hfrac, ?_⟩
  · rw [dFu]; exact MemLp.zero
  · rw [show ENNReal.ofReal 2 = 2 by simp]; exact Lp.memLp D
  · intro C hC
    rw [dFu, eLpNorm_zero, mul_zero, zero_mul, nonpos_iff_eq_zero,
      eLpNorm_eq_zero_iff (Lp.aestronglyMeasurable D) (by norm_num)] at hC
    have hD0 : D = 0 := (Lp.eq_zero_iff_ae_eq_zero).2 hC
    rw [hD0, FourierTransform.fourier_zero] at hFD
    have hz : g1 =ᵐ[volume] 0 := by
      filter_upwards [hg1.coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ h1 h2
      rw [← h1, ← hFD, h2]
    have hz2 : g0 =ᵐ[volume] (fun _ => (0 : ℂ)) := hg10.symm.trans hz
    have := (g0_cont.ae_eq_iff_eq volume continuous_const).1 hz2
    exact g0_half (congrFun this _)

end OMA.W276e

theorem OMA.solution : type_of% @OMA.S_mo_206366.main := OMA.W276e.solution_aux
