import OMAStatements.S_mo_412635
import Mathlib

/-!
Part 1: the straight path t ↦ x + t (y - x) has derivative y - x.
Part 2: a function of s with zero derivative everywhere is constant.
-/

theorem OMA.solution : type_of% @OMA.S_mo_412635.main := by
  refine ⟨fun x y => ⟨fun t => x + t * (y - x), by ring, by ring, fun t => ?_⟩, ?_⟩
  · exact (((hasDerivAt_id' t).mul_const (y - x)).const_add x).congr_deriv (one_mul _)
  · intro ρ h x
    exact is_const_of_deriv_eq_zero (fun t => (h x t).differentiableAt)
      (fun t => (h x t).deriv) 1 0
