import OMAStatements.S_mo_371814
open Real

namespace OMA.X_mo_371814

open OMA.S_mo_371814 MeasureTheory Set
open scoped BigOperators

noncomputable def apex : Vector := fun _ => 1 / 2

noncomputable def density (t : ℝ) : ℝ :=
  1 / 4 + (1 - (sin t + cos t) / 2) ^ 2

theorem density_eq (i : Fin 3) (t : ℝ) :
    lengthSq (crossProduct (arc i t - apex) (tangent i t)) = density t := by
  fin_cases i <;>
    simp [lengthSq, cross_apply, arc, tangent, Fin.sum_univ_three,
      Matrix.vecHead, Matrix.vecTail, apex, density] <;>
    linear_combination
      (sin t ^ 2 + cos t ^ 2 + 5 / 4 - sin t - cos t) *
        sin_sq_add_cos_sq t

theorem density_expanded (t : ℝ) :
    density t = (3 / 2 : ℝ) - sin t - cos t + 1 / 2 * (sin t * cos t) := by
  unfold density
  nlinarith [sin_sq_add_cos_sq t]

theorem density_integral :
    (∫ t in (0 : ℝ)..π / 2, density t) = 3 * π / 4 - 7 / 4 := by
  have hs : IntervalIntegrable sin volume 0 (π / 2) :=
    continuous_sin.intervalIntegrable _ _
  have hc : IntervalIntegrable cos volume 0 (π / 2) :=
    continuous_cos.intervalIntegrable _ _
  have hsc : IntervalIntegrable (fun t => sin t * cos t) volume 0 (π / 2) :=
    (continuous_sin.mul continuous_cos).intervalIntegrable _ _
  have hconst : IntervalIntegrable (fun _ : ℝ => (3 / 2 : ℝ)) volume 0 (π / 2) :=
    intervalIntegrable_const
  calc
    _ = ∫ t in (0 : ℝ)..π / 2,
        (3 / 2 : ℝ) - sin t - cos t + 1 / 2 * (sin t * cos t) :=
      intervalIntegral.integral_congr (fun t _ => density_expanded t)
    _ = _ := by
      rw [intervalIntegral.integral_add ((hconst.sub hs).sub hc) (hsc.const_mul _),
        intervalIntegral.integral_sub (hconst.sub hs) hc, intervalIntegral.integral_sub hconst hs,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_sin, integral_cos, integral_sin_mul_cos₁]
      simp only [sub_zero, cos_zero, cos_pi_div_two, sin_pi_div_two,
        sin_zero, smul_eq_mul]
      ring

theorem sqrt_bound (t : ℝ) : √ (density t) ≤ 4 / 5 * density t + 5 / 16 := by
  have ht : 0 ≤ density t := by unfold density; positivity
  have hs := sq_sqrt ht
  nlinarith [sq_nonneg (√ (density t) - 5 / 8)]

theorem cone_apex_bound : coneArea apex ≤ 363 * π / 320 - 21 / 10 := by
  have hd : Continuous density := by unfold density; fun_prop
  have hroot : Continuous (fun t => √ (density t)) := continuous_sqrt.comp hd
  have hupper : Continuous (fun t => 4 / 5 * density t + 5 / 16) := by fun_prop
  have hnonneg : 0 ≤ π / 2 := by positivity
  have hi := intervalIntegral.integral_mono_on (μ := volume) hnonneg (hroot.intervalIntegrable _ _)
    (hupper.intervalIntegrable _ _) (fun t _ => sqrt_bound t)
  have hresult : (∫ t in (0 : ℝ)..π / 2, 4 / 5 * density t + 5 / 16) =
      (4 / 5) * (3 * π / 4 - 7 / 4) + 5 / 16 * (π / 2) := by
    rw [intervalIntegral.integral_add ((hd.intervalIntegrable (μ := volume) _ _).const_mul _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul, density_integral,
      intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    ring
  rw [hresult] at hi
  unfold coneArea
  simp only [density_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]
  linarith

end OMA.X_mo_371814

open OMA.S_mo_371814 OMA.X_mo_371814

theorem OMA.solution : type_of% @OMA.S_mo_371814.main := by
  refine ⟨apex, ?_, cone_apex_bound, ?_⟩
  · norm_num [lengthSq, apex, Fin.sum_univ_three]
  · linarith [pi_lt_d2]
