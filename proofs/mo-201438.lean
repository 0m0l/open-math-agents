import OMAStatements.S_mo_201438
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_201438.main := by
  intro n P t h
  simp [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, h, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  <;> ring
