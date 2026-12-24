import OMAStatements.S_mo_296846
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_296846.main := by
  intro g B hB hg hsupp k
  have hpt : ∀ ξ : ℝ, ‖(Complex.I * (ξ : ℂ)) ^ k * g ξ‖ ≤ B ^ k * ‖g ξ‖ := by
    intro ξ
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    by_cases h : B < |ξ|
    · rw [hsupp ξ h, norm_zero, mul_zero, mul_zero]
    · push Not at h
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h k) (norm_nonneg _)
  have hmeas : AEStronglyMeasurable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) ^ k * g ξ) volume := by
    refine AEStronglyMeasurable.mul ?_ hg.aestronglyMeasurable
    exact (Continuous.aestronglyMeasurable (by fun_prop))
  have hint : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) ^ k * g ξ) :=
    Integrable.mono' (hg.norm.const_mul (B ^ k)) hmeas (Filter.Eventually.of_forall hpt)
  refine ⟨hint, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono hint.norm (hg.norm.const_mul _) hpt
