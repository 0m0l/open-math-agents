import OMAStatements.S_mo_287506
import Mathlib

namespace OMA.P_mo_287506

open OMA.S_mo_287506
open Filter Real FormalMultilinearSeries Set Nat
open scoped ENNReal Topology

private theorem abs_arctan_le (x : ℝ) : |arctan x| ≤ |x| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (s := univ) (f := arctan) (C := 1)
    (fun t _ => differentiableAt_arctan t)
    (fun t _ => by
      rw [Real.deriv_arctan, norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (div_le_one (by positivity)).2 (by nlinarith [sq_nonneg t]))
    (convex_univ) (mem_univ (0 : ℝ)) (mem_univ x)
  simpa [norm_eq_abs] using h

private theorem scaled_angle_bound (x : ℝ) {j n : ℕ} (hj : j ≤ n) :
    |(2 : ℝ) ^ j * arctan (x / (2 : ℝ) ^ n)| ≤ |x| := by
  calc
    _ = (2 : ℝ) ^ j * |arctan (x / (2 : ℝ) ^ n)| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ (2 : ℝ) ^ j * (|x| / (2 : ℝ) ^ n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa [abs_div, abs_of_pos (show 0 < (2 : ℝ) ^ n by positivity)]
        using abs_arctan_le (x / (2 : ℝ) ^ n)
    _ ≤ (2 : ℝ) ^ n * (|x| / (2 : ℝ) ^ n) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
    _ = |x| := by
      field_simp

private theorem iterate_doubleTangent (j : ℕ) (u : ℝ) :
    doubleTangent^[j] u = tan ((2 : ℝ) ^ j * arctan u) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, doubleTangent, ← tan_two_mul]
    congr 1
    rw [pow_succ]
    ring

private theorem step_denominator_pos (x : ℝ) (hx : |x| < Real.pi / 2)
    {n j : ℕ} (hj : j < n) :
    0 < 1 - (doubleTangent^[j] (x / (2 : ℝ) ^ n)) ^ 2 := by
  let t := (2 : ℝ) ^ j * arctan (x / (2 : ℝ) ^ n)
  have h₁ : |t| < Real.pi / 2 := (scaled_angle_bound x hj.le).trans_lt hx
  have h₂ : |2 * t| < Real.pi / 2 := by
    simpa [t, pow_succ, mul_assoc, mul_comm, mul_left_comm] using
      (scaled_angle_bound x (succ_le_of_lt hj)).trans_lt hx
  have hc := cos_pos_of_mem_Ioo (abs_lt.mp h₁)
  have hcc := cos_pos_of_mem_Ioo (abs_lt.mp h₂)
  rw [cos_two_mul'] at hcc
  rw [iterate_doubleTangent]
  change 0 < 1 - tan t ^ 2
  rw [tan_eq_sin_div_cos, div_pow, sub_pos, div_lt_one (sq_pos_of_pos hc)]
  linarith

private theorem inverse_identity (x : ℝ) (hx : |x| < Real.pi / 2) (n : ℕ) :
    (2 : ℝ) ^ n * tan (arctan (tangentApprox n x) / 2 ^ n) = x := by
  have h := abs_lt.mp ((scaled_angle_bound x (le_refl n)).trans_lt hx)
  rw [tangentApprox, iterate_doubleTangent, arctan_tan h.1 h.2]
  rw [mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ n ≠ 0),
    tan_arctan, ← mul_div_assoc, mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ n ≠ 0)]

private noncomputable def coefficient (k : ℕ) : ℝ := (-1 : ℝ) ^ k / (2 * k + 1)

private noncomputable def arctanSeries : ℝ → ℝ :=
  ofScalarsSum coefficient

private theorem arctanSeries_zero : arctanSeries 0 = 1 := by
  simp [arctanSeries, coefficient]

private theorem analytic_arctanSeries : AnalyticAt ℝ arctanSeries 0 := by
  let p := ofScalars ℝ coefficient
  have hr : (1 : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_bound (r := 1) 1
    intro k
    simp only [NNReal.coe_one, one_pow, mul_one, p, ofScalars_norm]
    rw [coefficient, norm_div, norm_pow, norm_neg, norm_one, one_pow,
      norm_of_nonneg (by positivity), div_le_one (by positivity)]
    linarith [cast_nonneg (α := ℝ) k]
  exact (p.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hr)).analyticAt

private theorem arctan_eq_series (u : ℝ) (hu : ‖u‖ < 1) :
    arctan u = u * arctanSeries (u ^ 2) := by
  rw [← (hasSum_arctan hu).tsum_eq, arctanSeries,
    ofScalars_sum_eq, ← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [smul_eq_mul, coefficient, show u ^ (2 * k + 1) = (u ^ 2) ^ k * u by
    rw [pow_succ, pow_mul]]
  push_cast
  ring

private theorem angle_has_analytic_error (x : ℝ) (hx : |x| < Real.pi / 2) :
    ∃ e : ℝ → ℝ, AnalyticAt ℝ e 0 ∧ e 0 = 0 ∧
      ∀ᶠ n : ℕ in atTop, tan x = tangentApprox n x + e ((1 / 4 : ℝ) ^ n) := by
  let angle := fun s : ℝ => x * arctanSeries (x ^ 2 * s)
  have hzero : angle 0 = x := by simp [angle, arctanSeries_zero]
  have hscale : AnalyticAt ℝ (fun s : ℝ => x ^ 2 * s) 0 := analyticAt_const.mul analyticAt_id
  have hangle : AnalyticAt ℝ angle 0 := by
    have hseries : AnalyticAt ℝ arctanSeries ((fun s : ℝ => x ^ 2 * s) 0) := by
      simpa using analytic_arctanSeries
    exact analyticAt_const.mul (hseries.comp hscale)
  have htan : AnalyticAt ℝ tan x := by
    rw [show tan = fun y => sin y / cos y from
      funext tan_eq_sin_div_cos]
    exact analyticAt_sin.div analyticAt_cos
      (cos_pos_of_mem_Ioo (abs_lt.mp hx)).ne'
  refine ⟨fun s => tan x - tan (angle s), ?_, by simp [hzero], ?_⟩
  · rw [← hzero] at htan
    exact analyticAt_const.sub (htan.comp hangle)
  have hlim : Tendsto (fun n : ℕ => x / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)).const_mul x
    simpa [div_eq_mul_inv, inv_pow] using h
  have hsmall : ∀ᶠ n : ℕ in atTop, ‖x / (2 : ℝ) ^ n‖ < 1 := by
    simpa [Real.dist_eq, norm_eq_abs] using
      (Metric.tendsto_nhds.mp hlim 1 zero_lt_one)
  filter_upwards [hsmall] with n hn
  have hpow : (x / (2 : ℝ) ^ n) ^ 2 = x ^ 2 * (1 / 4 : ℝ) ^ n := by
    rw [div_pow, ← pow_mul, mul_comm n 2, pow_mul, div_pow, one_pow]
    norm_num [div_eq_mul_inv]
  have happ : tangentApprox n x = tan (angle ((1 / 4 : ℝ) ^ n)) := by
    rw [tangentApprox, iterate_doubleTangent, arctan_eq_series _ hn, hpow, ← mul_assoc,
      ← mul_div_assoc, mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ n ≠ 0)]
  rw [happ]
  ring

end OMA.P_mo_287506

theorem OMA.solution : type_of% @OMA.S_mo_287506.main := by
  intro x hx
  exact ⟨fun _ _ hj => OMA.P_mo_287506.step_denominator_pos x hx hj,
    OMA.P_mo_287506.inverse_identity x hx, OMA.P_mo_287506.angle_has_analytic_error x hx⟩
