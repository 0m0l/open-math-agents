import OMAStatements.S_mo_54295
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_54295.main := by
  intro n X Y
  rw [Matrix.add_mulVec, Matrix.kronecker_mulVec_vec, Matrix.kronecker_mulVec_vec,
    Matrix.transpose_transpose, Matrix.vec_add]
