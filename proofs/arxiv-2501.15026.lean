import OMAStatements.S_arxiv_2501_15026
import Mathlib
open MeasureTheory Metric Set in
theorem hq2aux_2501_poly (n : ℕ) (R : ℝ) (hR : 0 < R) :
    ∫ y in (0 : ℝ)..R, y ^ n * (R ^ 2 - y ^ 2) ^ 2 =
      R ^ (n + 5) * (8 / (((n : ℝ) + 1) * (n + 3) * (n + 5))) := by
  have e : ∀ y : ℝ, y ^ n * (R ^ 2 - y ^ 2) ^ 2 =
      R ^ 4 * y ^ n - 2 * R ^ 2 * y ^ (n + 2) + y ^ (n + 4) := fun y => by ring
  simp_rw [e]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  · push_cast
    field_simp
    ring
  all_goals first
    | exact (continuous_const.mul (continuous_pow _)).intervalIntegrable _ _
    | exact (continuous_pow _).intervalIntegrable _ _
    | exact ((continuous_const.mul (continuous_pow _)).sub
        (continuous_const.mul (continuous_pow _))).intervalIntegrable _ _

open MeasureTheory Metric Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_15026.main := by
  intro n R hR
  set g : ℝ → ℝ := (Iio R).indicator (fun y => OMA.S_arxiv_2501_15026.deflection (n + 1) R y)
    with hg
  have h1 : (∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
      OMA.S_arxiv_2501_15026.deflection (n + 1) R ‖x‖) =
      ∫ x : EuclideanSpace ℝ (Fin (n + 1)), g ‖x‖ := by
    rw [← integral_indicator measurableSet_ball]
    congr 1
    funext x
    simp [hg, Set.indicator, mem_ball_zero_iff]
  rw [h1, integral_fun_norm_addHaar, Measure.toSphere_real_apply_univ, finrank_euclideanSpace,
    Fintype.card_fin]
  have h2 : ∫ y in Ioi (0 : ℝ), y ^ (n + 1 - 1) • g y =
      ∫ y in (0 : ℝ)..R, y ^ n * (R ^ 2 - y ^ 2) ^ 2 / (8 * ((n : ℝ) + 1) * ((n : ℝ) + 1 + 2)) := by
    rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
    have : ∀ y, y ^ (n + 1 - 1) • g y = (Iio R).indicator
        (fun y => y ^ n * (R ^ 2 - y ^ 2) ^ 2 / (8 * ((n : ℝ) + 1) * ((n : ℝ) + 1 + 2))) y := by
      intro y
      simp only [hg, Set.indicator, smul_eq_mul, Nat.add_sub_cancel,
        OMA.S_arxiv_2501_15026.deflection]
      split_ifs <;> push_cast <;> ring
    simp_rw [this]
    rw [setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio]
  rw [h2, intervalIntegral.integral_div, hq2aux_2501_poly n R hR]
  simp only [nsmul_eq_mul, smul_eq_mul]
  field_simp
  ring
