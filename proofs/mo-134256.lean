import OMAStatements.S_mo_134256
import Mathlib

/-!
Integration by parts for Schwartz functions on the real line, applied to the real-bilinear map
(z, w) ↦ star z * w. The second part is the first one with g the derivative of ψ, itself a
Schwartz function.
-/

theorem OMA.solution : type_of% @OMA.S_mo_134256.main := by
  have key : ∀ f g : SchwartzMap ℝ ℂ,
      (∫ x : ℝ, star (f x) * deriv (fun y => g y) x) =
        -(∫ x : ℝ, star (deriv (fun y => f y) x) * g x) := by
    intro f g
    exact SchwartzMap.integral_bilinear_deriv_right_eq_neg_left f g
      ((ContinuousLinearMap.mul ℝ ℂ).comp (starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap)
  refine ⟨key, fun ψ => ?_⟩
  exact key ψ (SchwartzMap.derivCLM ℝ ℂ ψ)
