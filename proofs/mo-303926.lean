import OMAStatements.S_mo_303926
import Mathlib

open OMA.S_mo_303926

theorem OMA.solution : type_of% @OMA.S_mo_303926.main := by
  intro a b t
  unfold f fp
  constructor
  · convert (Real.hasDerivAt_cos t).const_mul a |>.add ((Real.hasDerivAt_sin t).const_mul b) using 1 <;> first | rfl | ring
  constructor
  · convert (Real.hasDerivAt_sin t).const_mul (-a) |>.add ((Real.hasDerivAt_cos t).const_mul b) using 1 <;> first | rfl | ring
  · linear_combination -(a^2+b^2) * Real.sin_sq_add_cos_sq t
