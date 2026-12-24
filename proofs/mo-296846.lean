import OMAStatements.S_mo_296846
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Basic

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_296846.main := by
  intro g B hB hg hsupp k
  have hpt : ∀ ξ : ℝ, ‖(Complex.I * (ξ : ℂ)) ^ k * g ξ‖ ≤ B ^ k * ‖g ξ‖ := by
    intro ξ
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hξ : |ξ| ≤ B
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg ξ) hξ k) (norm_nonneg _)
    · rw [hsupp ξ (lt_of_not_ge hξ), norm_zero, mul_zero, mul_zero]
  have hmeas : AEStronglyMeasurable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) ^ k * g ξ) volume :=
    ((continuous_const.mul Complex.continuous_ofReal).pow k).aestronglyMeasurable.mul
      hg.aestronglyMeasurable
  have hint : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) ^ k * g ξ) :=
    (hg.norm.const_mul (B ^ k)).mono' hmeas (Filter.Eventually.of_forall hpt)
  refine ⟨hint, ?_⟩
  calc ∫ ξ : ℝ, ‖(Complex.I * (ξ : ℂ)) ^ k * g ξ‖
      ≤ ∫ ξ : ℝ, B ^ k * ‖g ξ‖ :=
        integral_mono hint.norm (hg.norm.const_mul (B ^ k)) hpt
    _ = B ^ k * ∫ ξ : ℝ, ‖g ξ‖ := integral_const_mul (B ^ k) (fun ξ : ℝ => ‖g ξ‖)
