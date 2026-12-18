import OMAStatements.S_mo_180380
import Mathlib

/-!
The exponent `a s + ε (T s^2/2 - s^3/3)` has derivative `a + ε s (T - s)`, so the first part is the
chain rule for `exp`. The second and third parts are direct computations, and the last one is the
derivative of `ε ↦ o exp(a T + ε c)` at `0`, with `c = T^3/6`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_180380.main := by
  intro a T o
  refine ⟨fun ε t => ?_, fun ε => by simp, by simp, ?_⟩
  · have h := ((hasDerivAt_id' t).const_mul a).add
      (((((hasDerivAt_pow 2 t).const_mul T).div_const 2).sub
        ((hasDerivAt_pow 3 t).div_const 3)).const_mul ε)
    refine h.exp.congr_deriv ?_
    norm_num
    ring
  · have h := (((hasDerivAt_id' (0:ℝ)).mul_const (T*T^2/2 - T^3/3)).const_add (a*T)).exp.const_mul o
    refine h.congr_deriv ?_
    rw [zero_mul, add_zero]
    ring
