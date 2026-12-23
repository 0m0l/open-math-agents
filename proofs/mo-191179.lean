import OMAStatements.S_mo_191179
import Mathlib

open OMA.S_mo_191179

theorem OMA.solution : type_of% @OMA.S_mo_191179.main := by
  intro A B C hA
  unfold u
  refine ⟨by fun_prop, ?_, ?_, by ring, ?_⟩
  · intro x y
    constructor
    · simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using (((hasDerivAt_id x).pow 2).const_mul C).sub_const (A*y^2)
    · have h := (((hasDerivAt_id y).pow 2).const_mul A).const_sub (C*(x*x))
      simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using h
  · intro x y
    refine ⟨?_, hasDerivAt_const y _, ?_⟩
    · simpa using (hasDerivAt_id x).const_mul (2*C)
    · simpa using (hasDerivAt_id y).const_mul (-2*A)
  · intro h
    apply hA
    linarith
