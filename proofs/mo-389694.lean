import OMAStatements.S_mo_389694
import Mathlib

open Filter Real Topology in
theorem OMA.solution : type_of% @OMA.S_mo_389694.main := by
  have hd : ∀ x : ℝ, 1 < x → HasDerivAt (fun x => (x * √(x ^ 2 - 1) - log (x + √(x ^ 2 - 1))) / 2) √(x ^ 2 - 1) x := by
    intro x hx
    have hq : 0 < x ^ 2 - 1 := by nlinarith
    have h0 := Real.sq_sqrt hq.le
    have h1 := Real.sqrt_pos.2 hq
    refine ((((hasDerivAt_id x).mul (((hasDerivAt_pow 2 x).sub_const 1).sqrt hq.ne')).sub (((hasDerivAt_id x).add (((hasDerivAt_pow 2 x).sub_const 1).sqrt hq.ne')).log (by nlinarith : x + √(x ^ 2 - 1) ≠ 0))).div_const 2).congr_deriv ?_
    norm_num [Pi.add_apply]
    field_simp
    linear_combination -(x + √(x ^ 2 - 1)) * h0
  have hu : Tendsto (fun R : ℝ => √(1 - (R ^ 2)⁻¹)) atTop (𝓝 1) := by
    simpa using ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)).const_sub 1).sqrt
  convert ((by fun_prop (disch := norm_num) : ContinuousAt (fun u => (-1 / (1 + u) - log (1 + u)) / 2) 1).tendsto.comp hu).congr' ?_ using 2
  · norm_num
    ring
  filter_upwards [eventually_ge_atTop 1] with R hR
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR (by fun_prop (disch := intro x hx; nlinarith [hx.1, Real.sqrt_nonneg (x ^ 2 - 1)])) (fun x hx => hd x hx.1) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have e1 : √(R ^ 2 - 1) = R * √(1 - (R ^ 2)⁻¹) := by
    rw [show R ^ 2 - 1 = R ^ 2 * (1 - (R ^ 2)⁻¹) by field_simp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  have e2 : √(1 - (R ^ 2)⁻¹) ^ 2 * R ^ 2 = R ^ 2 - 1 := by
    rw [Real.sq_sqrt (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ (by nlinarith))]
    field_simp
  have := Real.sqrt_nonneg (1 - (R ^ 2)⁻¹)
  simp only [Function.comp, e1, show R + R * √(1 - (R ^ 2)⁻¹) = R * (1 + √(1 - (R ^ 2)⁻¹)) by ring]
  rw [Real.log_mul (by positivity) (by positivity)]
  generalize √(1 - (R ^ 2)⁻¹) = u at e2 this ⊢
  norm_num
  field_simp [ne_of_gt (by linarith : 0 < 1 + u)]
  linear_combination -e2
