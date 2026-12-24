import OMAStatements.S_mo_215586
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_215586.main := by
  intro n A B hA
  rw [Matrix.det_mul, Matrix.det_nonsing_inv, mul_comm, ← mul_assoc, Ring.mul_inverse_cancel _ hA, one_mul]
