import OMAStatements.S_mo_389937
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_389937.main := by
  intro H _ _ u p μ _ γ hγ hae hμ hrep t ht
  have h1 : ‖u t - p‖ ^ 2 ≤ Real.exp (-2 * t * γ) * ‖u 0 - p‖ ^ 2 := by
    rw [hrep t ht, ← hμ]
    calc ∫ x : ℝ, Real.exp (-2 * t * x) ∂μ ≤ ∫ x : ℝ, Real.exp (-2 * t * γ) ∂μ := by
          apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)
            (integrable_const _)
          filter_upwards [hae] with x hx
          apply Real.exp_le_exp.mpr
          nlinarith
      _ = Real.exp (-2 * t * γ) * μ.real Set.univ := by
          rw [integral_const, smul_eq_mul, mul_comm]
  have h2 : Real.exp (-2 * t * γ) = Real.exp (-γ * t) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [h2] at h1
  have hB : 0 ≤ Real.exp (-γ * t) * ‖u 0 - p‖ := by positivity
  by_contra hc
  push Not at hc
  nlinarith [norm_nonneg (u t - p)]
