import OMAStatements.S_mo_253087
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_253087.main := by
  intro θ t
  have h1 : deriv (fun s => Real.sin s * Real.cos θ) = fun u => Real.cos u * Real.cos θ := by
    funext u; exact ((Real.hasDerivAt_sin u).mul_const _).deriv
  have h2 : deriv (fun s => Real.sin s * Real.sin θ) = fun u => Real.cos u * Real.sin θ := by
    funext u; exact ((Real.hasDerivAt_sin u).mul_const _).deriv
  refine ⟨by linear_combination (Real.sin t)^2 * Real.sin_sq_add_cos_sq θ + Real.sin_sq_add_cos_sq t, by simp, by simp, ?_, ?_, ?_⟩
  · rw [h1]; rw [((Real.hasDerivAt_cos t).mul_const _).deriv]; ring
  · rw [h2]; rw [((Real.hasDerivAt_cos t).mul_const _).deriv]; ring
  · rw [Real.deriv_cos']; simp
