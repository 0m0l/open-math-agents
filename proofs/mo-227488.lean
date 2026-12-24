import OMAStatements.S_mo_227488
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

open OMA.S_mo_227488

theorem OMA.solution : type_of% @OMA.S_mo_227488.main := by
  intro r hr hr1 t θ
  have hc : Continuous (fun s : ℝ => Real.sqrt (1 - r ^ 2 * Real.sin s ^ 2)) := by
    fun_prop
  have hb : HasDerivAt (bProfile r) (Real.sqrt (1 - r ^ 2 * Real.sin t ^ 2)) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have ha : HasDerivAt (aProfile r) (r * -Real.sin t) t :=
    (Real.hasDerivAt_cos t).const_mul r
  have hnonneg : 0 ≤ 1 - r ^ 2 * Real.sin t ^ 2 := by
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (Real.sin_sq_le_one t) (sq_nonneg r)]
  refine ⟨_, _, (ha.mul_const (Real.cos θ)).prodMk
    ((ha.mul_const (Real.sin θ)).prodMk hb),
    ((Real.hasDerivAt_cos θ).const_mul (aProfile r t)).prodMk
      (((Real.hasDerivAt_sin θ).const_mul (aProfile r t)).prodMk
        (hasDerivAt_const θ (bProfile r t))), ?_, ?_, ?_⟩
  · dsimp
    rw [Real.sq_sqrt hnonneg]
    linear_combination r ^ 2 * Real.sin t ^ 2 * Real.sin_sq_add_cos_sq θ
  · dsimp
    ring
  · dsimp [aProfile]
    linear_combination r ^ 2 * Real.cos t ^ 2 * Real.sin_sq_add_cos_sq θ
