import OMAStatements.S_mo_383157
import Mathlib

open OMA.S_mo_383157

theorem OMA.solution : type_of% @OMA.S_mo_383157.main := by
  constructor
  · intro n m
    unfold virasoroCocycle
    rw [add_comm m n]
    split
    · rw [show m = -n by omega]
      push_cast
      ring
    · exact neg_zero.symm
  · intro n m k
    unfold virasoroCocycle
    rw [show m + k + n = n + m + k by omega,
        show k + n + m = n + m + k by omega]
    split
    · rw [show k = -(n + m) by omega]
      push_cast
      ring
    · simp
