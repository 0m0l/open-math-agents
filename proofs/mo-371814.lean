import OMAStatements.S_mo_371814
open OMA.S_mo_371814 Real
theorem OMA.solution : type_of% @OMA.S_mo_371814.main := by
  let d (t : ℝ) := 1 / 4 + (1 - (sin t + cos t) / 2) ^ 2
  have hd : Continuous d := by fun_prop
  refine ⟨fun _ => 1 / 2, by norm_num [lengthSq, Fin.sum_univ_three], ?_, by linarith [pi_lt_d2]⟩
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by positivity : 0 ≤ π / 2) ((continuous_sqrt.comp hd).intervalIntegrable _ _) (((hd.const_mul (4 / 5)).add continuous_const).intervalIntegrable _ _) fun t _ => (show √(d t) ≤ 4 / 5 * d t + 5 / 16 by nlinarith [sq_sqrt (by positivity : 0 ≤ d t), sq_nonneg (√(d t) - 5 / 8)])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => 121 / 80 * t + 4 / 5 * cos t - 4 / 5 * sin t + 1 / 5 * sin t ^ 2) (fun t _ => ?_) (((hd.const_mul _).add continuous_const).intervalIntegrable _ _)] at hi
  · simp only [coneArea, Fin.sum_univ_three]
    have e (i : Fin 3) (t : ℝ) : lengthSq (crossProduct (arc i t - fun _ => 1 / 2) (tangent i t)) = d t := by
      fin_cases i <;> simp [lengthSq, cross_apply, arc, tangent, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail, d] <;>
        linear_combination (sin t ^ 2 + cos t ^ 2 + 5 / 4 - sin t - cos t) * sin_sq_add_cos_sq t
    simp only [e]
    norm_num at hi
    linarith
  · refine (((((hasDerivAt_id t).const_mul (121 / 80)).add ((hasDerivAt_cos t).const_mul (4 / 5))).sub ((hasDerivAt_sin t).const_mul (4 / 5))).add (((hasDerivAt_sin t).pow 2).const_mul (1 / 5))).congr_deriv ?_
    simp [d]
    linear_combination (-1 / 5) * sin_sq_add_cos_sq t
