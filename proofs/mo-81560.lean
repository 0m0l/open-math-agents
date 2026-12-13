import OMAStatements.S_mo_81560

open OMA.S_mo_81560
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_81560.main := by
  intro ι _ _ K hK
  unfold packed weights
  rw [← Matrix.fromBlocks_diagonal, Matrix.fromCols_mul_fromBlocks,
    Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
  rw [← Matrix.smul_one_eq_diagonal, ← Matrix.smul_one_eq_diagonal]
  simp [hK, add_mul, sub_mul, mul_add, mul_sub]
  ext i j
  simp
  ring
