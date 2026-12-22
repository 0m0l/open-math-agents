import OMAStatements.S_mo_426457
import Mathlib

private lemma harmonic426457 (x y : ℝ) : deriv (deriv (fun t : ℝ => t ^ 2 - y ^ 2)) x + deriv (deriv (fun t : ℝ => x ^ 2 - t ^ 2)) y = 0 := by
  have h₁ : deriv (fun t : ℝ => t ^ 2 - y ^ 2) = fun t => 2 * t := by
    funext t
    simpa using ((hasDerivAt_pow 2 t).sub_const (y ^ 2)).deriv
  have h₂ : deriv (fun t : ℝ => x ^ 2 - t ^ 2) = fun t => -(2 * t) := by
    funext t
    simpa using ((hasDerivAt_pow 2 t).const_sub (x ^ 2)).deriv
  rw [h₁, h₂]
  have h (t : ℝ) : HasDerivAt (fun z : ℝ => 2 * z) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul (2 : ℝ))
  refine (fun {x} ↦ EReal.coe_eq_zero.mp) ?_
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_426457.main := by
  refine ⟨fun x y => x ^ 2 - y ^ 2, by fun_prop, harmonic426457, (1 / 2, 0), (-(1 / 2), 0), ?_⟩
  norm_num
