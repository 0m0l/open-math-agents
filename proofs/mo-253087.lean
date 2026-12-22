import OMAStatements.S_mo_253087
import Mathlib

private lemma second (a t : ℝ) : deriv (fun u => deriv (fun s => Real.sin s * a) u) t = -(Real.sin t * a) := by
  have h (u : ℝ) : deriv (fun s => Real.sin s * a) u = Real.cos u * a := ((Real.hasDerivAt_sin u).mul_const a).deriv
  simp only [h]
  simpa only [neg_mul] using ((Real.hasDerivAt_cos t).mul_const a).deriv

theorem OMA.solution : type_of% @OMA.S_mo_253087.main := by
  intro θ t
  refine ⟨?_, by norm_num, by norm_num, second _ _, second _ _, ?_⟩
  · linear_combination Real.sin t ^ 2 * Real.sin_sq_add_cos_sq θ + Real.sin_sq_add_cos_sq t
  · simp only [Real.deriv_cos]
    exact (Real.hasDerivAt_sin t).neg.deriv
