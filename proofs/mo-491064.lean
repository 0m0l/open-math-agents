import OMAStatements.S_mo_491064
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Trigonometric

open OMA.S_mo_491064
open MeasureTheory Set Filter Metric
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_491064.main := by
  intro f hf z hz
  change ‖z‖ < 1 at hz
  let d : ℝ := (1 - ‖z‖) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  have hzball : z ∈ ball (0 : ℂ) (1 - d) := by
    rw [mem_ball, dist_zero_right]
    dsimp [d]
    linarith
  let w (t : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ))
  have hw (t : ℝ) : ‖w t‖ = 1 := Complex.norm_exp_I_mul_ofReal t
  have hwmeas : Measurable w := by dsimp [w]; fun_prop
  have hlower (x : ℂ) (hx : x ∈ ball (0 : ℂ) (1 - d)) (t : ℝ) :
      d ≤ ‖w t - x‖ := by
    rw [mem_ball, dist_zero_right] at hx
    have h := norm_add_le (w t - x) x
    rw [sub_add_cancel, hw] at h
    linarith
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hu : uIoc 0 (2 * Real.pi) = Ioc 0 (2 * Real.pi) := uIoc_of_le hpi
  rw [← hu] at hf
  let F (x : ℂ) (t : ℝ) := f t / (w t - x) * (Complex.I * w t)
  let G (x : ℂ) (t : ℝ) := f t / (w t - x) ^ 2 * (Complex.I * w t)
  have hm (x : ℂ) (n : ℕ) :
      AEStronglyMeasurable (fun t => f t / (w t - x) ^ n * (Complex.I * w t))
        (volume.restrict (uIoc 0 (2 * Real.pi))) := by
    have hden : Measurable (fun t => ((w t - x) ^ n)⁻¹) := by fun_prop
    have hfac : Measurable (fun t => Complex.I * w t) := by fun_prop
    rw [show (fun t => f t / (w t - x) ^ n * (Complex.I * w t)) =
      (f * (fun t => ((w t - x) ^ n)⁻¹)) * (fun t => Complex.I * w t) from by
        funext t
        simp only [Pi.mul_apply, div_eq_mul_inv]]
    exact (hf.aestronglyMeasurable.mul hden.aestronglyMeasurable).mul
      hfac.aestronglyMeasurable
  have hF (x : ℂ) :
      AEStronglyMeasurable (F x) (volume.restrict (uIoc 0 (2 * Real.pi))) := by
    simpa [F] using hm x 1
  have hnorm (x : ℂ) (t : ℝ) (n : ℕ) :
      ‖f t / (w t - x) ^ n * (Complex.I * w t)‖ = ‖f t‖ / ‖w t - x‖ ^ n := by
    simp [norm_mul, norm_div, norm_pow, Complex.norm_I, hw]
  have hFi : IntervalIntegrable (F z) volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff]
    refine (hf.norm.const_mul d⁻¹).mono' (hF z) ?_
    filter_upwards with t
    change ‖F z t‖ ≤ d⁻¹ * ‖f t‖
    have h := hnorm z t 1
    simp only [pow_one] at h
    rw [show ‖F z t‖ = ‖f t‖ / ‖w t - z‖ from h, mul_comm d⁻¹, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hd (hlower z hzball t)
  have hD :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := G) (bound := fun t => (d ^ 2)⁻¹ * ‖f t‖)
      (IsOpen.mem_nhds isOpen_ball hzball) (Eventually.of_forall hF) hFi
      (hm z 2) ?_ ?_ ?_).2
  · exact (hD.const_mul ((2 * (Real.pi : ℂ) * Complex.I)⁻¹)).differentiableAt.differentiableWithinAt
  · filter_upwards with t _ x hx
    change ‖G x t‖ ≤ (d ^ 2)⁻¹ * ‖f t‖
    rw [show ‖G x t‖ = ‖f t‖ / ‖w t - x‖ ^ 2 from hnorm x t 2,
      mul_comm (d ^ 2)⁻¹, ← div_eq_mul_inv]
    apply div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hd _)
    gcongr
    exact hlower x hx t
  · exact (intervalIntegrable_iff.2 hf).norm.const_mul _
  · filter_upwards with t _ x hx
    have hne : w t - x ≠ 0 := by
      intro h
      have hb := hlower x hx t
      rw [h, norm_zero] at hb
      exact (not_le_of_gt hd) hb
    have hder := (hasDerivAt_const x (f t)).fun_div
      ((hasDerivAt_id' x).const_sub (w t)) hne
    simpa [F, G] using hder.mul_const (Complex.I * w t)
