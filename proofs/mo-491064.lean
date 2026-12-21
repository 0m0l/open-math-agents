import OMAStatements.S_mo_491064
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open MeasureTheory Filter Topology OMA.S_mo_491064

private lemma norm_exp_I_mul_real (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I θ

private lemma norm_sub_ge_of_mem_ball {z₀ w : ℂ} {δ : ℝ}
    (hδ : δ = (1 - ‖z₀‖) / 2) (hw : w ∈ Metric.ball z₀ δ) (θ : ℝ) :
    δ ≤ ‖Complex.exp (Complex.I * (θ : ℂ)) - w‖ := by
  have hdist : ‖w - z₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hw_le : ‖w‖ < 1 - δ := by
    have htri : ‖w‖ ≤ ‖z₀‖ + ‖w - z₀‖ := by
      simpa [add_comm] using norm_add_le (w - z₀) z₀
    linarith
  have hsub : ‖Complex.exp (Complex.I * (θ : ℂ))‖ - ‖w‖ ≤
      ‖Complex.exp (Complex.I * (θ : ℂ)) - w‖ := norm_sub_norm_le _ _
  rw [norm_exp_I_mul_real] at hsub
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_491064.main := by
  intro f hf z₀ hz₀
  have hz₀_lt : ‖z₀‖ < 1 := hz₀
  set δ : ℝ := (1 - ‖z₀‖) / 2
  have hδ : 0 < δ := by positivity
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  let F : ℂ → ℝ → ℂ := fun w θ =>
    f θ / (Complex.exp (Complex.I * (θ : ℂ)) - w) *
      (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))
  let F' : ℂ → ℝ → ℂ := fun w θ =>
    f θ / (Complex.exp (Complex.I * (θ : ℂ)) - w) ^ 2 *
      (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))
  have hne : ∀ w ∈ Metric.ball z₀ δ, ∀ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) - w ≠ 0 := by
    intro w hw θ heq
    have hge := norm_sub_ge_of_mem_ball rfl hw θ
    rw [heq, norm_zero] at hge
    linarith
  have hF_meas : ∀ᶠ w in 𝓝 z₀, AEStronglyMeasurable (F w) μ := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hδ) fun w hw => ?_
    have hcont : Continuous (fun θ : ℝ =>
        (Complex.exp (Complex.I * (θ : ℂ)) - w)⁻¹ *
          (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) := by
      refine Continuous.mul ?_ ?_
      · refine Continuous.inv₀ ?_ (fun θ => hne w hw θ)
        exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub
          continuous_const
      · exact continuous_const.mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have hEq : F w = fun θ => f θ * ((Complex.exp (Complex.I * (θ : ℂ)) - w)⁻¹ *
        (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) := by
      ext θ
      simp only [F, div_eq_mul_inv, mul_assoc]
    rw [hEq]
    exact hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable
  have hF_int : Integrable (F z₀) μ := by
    refine Integrable.mono' (hf.norm.div_const δ) ?_ ?_
    · exact hF_meas.self_of_nhds
    · refine Filter.Eventually.of_forall fun θ => ?_
      have hge := norm_sub_ge_of_mem_ball rfl (Metric.mem_ball_self hδ) θ
      have hnorm : ‖F z₀ θ‖ = ‖f θ‖ / ‖Complex.exp (Complex.I * (θ : ℂ)) - z₀‖ := by
        simp only [F, norm_mul, norm_div, Complex.norm_I, norm_exp_I_mul_real, one_mul, mul_one]
      rw [hnorm]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hδ hge
  have hF'_meas : AEStronglyMeasurable (F' z₀) μ := by
    have hcont : Continuous (fun θ : ℝ =>
        ((Complex.exp (Complex.I * (θ : ℂ)) - z₀) ^ 2)⁻¹ *
          (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) := by
      refine Continuous.mul ?_ ?_
      · refine Continuous.inv₀ ?_ (fun θ => pow_ne_zero 2 (hne z₀ (Metric.mem_ball_self hδ) θ))
        exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub
          continuous_const).pow 2
      · exact continuous_const.mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have hEq : F' z₀ = fun θ => f θ * (((Complex.exp (Complex.I * (θ : ℂ)) - z₀) ^ 2)⁻¹ *
        (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) := by
      ext θ
      simp only [F', div_eq_mul_inv, mul_assoc]
    rw [hEq]
    exact hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable
  have h_bound : ∀ᵐ θ ∂μ, ∀ w ∈ Metric.ball z₀ δ, ‖F' w θ‖ ≤ ‖f θ‖ / δ ^ 2 := by
    refine Filter.Eventually.of_forall fun θ w hw => ?_
    have hge := norm_sub_ge_of_mem_ball rfl hw θ
    have hnorm : ‖F' w θ‖ = ‖f θ‖ / ‖Complex.exp (Complex.I * (θ : ℂ)) - w‖ ^ 2 := by
      simp only [F', norm_mul, norm_div, norm_pow, Complex.norm_I, norm_exp_I_mul_real,
        one_mul, mul_one]
    rw [hnorm]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hδ)
      (pow_le_pow_left₀ hδ.le hge 2)
  have h_diff : ∀ᵐ θ ∂μ, ∀ w ∈ Metric.ball z₀ δ, HasDerivAt (F · θ) (F' w θ) w := by
    refine Filter.Eventually.of_forall fun θ w hw => ?_
    have h1 : HasDerivAt (fun x : ℂ => Complex.exp (Complex.I * (θ : ℂ)) - x) (-1) w :=
      (hasDerivAt_id w).const_sub (Complex.exp (Complex.I * (θ : ℂ)))
    have hinv : HasDerivAt (fun x : ℂ => (Complex.exp (Complex.I * (θ : ℂ)) - x)⁻¹)
        (1 / (Complex.exp (Complex.I * (θ : ℂ)) - w) ^ 2) w := by
      have h' := h1.inv (hne w hw θ)
      exact h'.congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℂ => f θ / (Complex.exp (Complex.I * (θ : ℂ)) - x))
        (f θ / (Complex.exp (Complex.I * (θ : ℂ)) - w) ^ 2) w := by
      have h' := hinv.const_mul (f θ)
      simpa only [div_eq_mul_inv, one_mul] using h'
    exact h2.mul_const (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))
  have hderiv_int : HasDerivAt (fun w => ∫ θ, F w θ ∂μ) (∫ θ, F' z₀ θ ∂μ) z₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hδ)
      hF_meas hF_int hF'_meas h_bound (hf.norm.div_const (δ ^ 2)) h_diff).2
  have hEqFun : cauchyTransform f = fun w => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ θ, F w θ ∂μ := by
    ext w
    simp only [cauchyTransform, F, μ]
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  rw [hEqFun]
  exact (hderiv_int.const_mul (2 * (Real.pi : ℂ) * Complex.I)⁻¹).differentiableAt.differentiableWithinAt
