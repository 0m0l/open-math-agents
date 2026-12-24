import OMAStatements.S_mo_227488
import Mathlib

-- Problem: mo-227488
-- Upstream: https://mathoverflow.net/questions/227488
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_227488.main := by
  intro r hr hr1 t θ
  have hc : Continuous (fun s : ℝ => Real.sqrt (1 - r ^ 2 * Real.sin s ^ 2)) := by
    fun_prop
  have hb : HasDerivAt (OMA.S_mo_227488.bProfile r)
      (Real.sqrt (1 - r ^ 2 * Real.sin t ^ 2)) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have ha := (Real.hasDerivAt_cos t).const_mul r
  let a := r * Real.cos t
  refine ⟨_, _, (ha.mul_const (Real.cos θ)).prodMk
    ((ha.mul_const (Real.sin θ)).prodMk hb),
    ((Real.hasDerivAt_cos θ).const_mul a).prodMk
      (((Real.hasDerivAt_sin θ).const_mul a).prodMk
        (hasDerivAt_const θ (OMA.S_mo_227488.bProfile r t))), ?_, ?_, ?_⟩
  · have hn : 0 ≤ 1 - r ^ 2 * Real.sin t ^ 2 := by
      have h := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one t) (sq_nonneg r)
      nlinarith
    dsimp
    rw [Real.sq_sqrt hn]
    linear_combination r ^ 2 * Real.sin t ^ 2 * Real.sin_sq_add_cos_sq θ
  · dsimp [a]
    ring
  · dsimp [a]
    linear_combination r ^ 2 * Real.cos t ^ 2 * Real.sin_sq_add_cos_sq θ
