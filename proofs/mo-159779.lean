import OMAStatements.S_mo_159779
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_159779.main := by
  intro n A B
  let I : Matrix (Fin n) (Fin n) ℂ := 1
  let P := fromBlocks I 0 I I
  let Q := fromBlocks I 0 (-I) I
  have h : Q * fromBlocks A B B A * P = fromBlocks (A+B) B 0 (A-B) := by
    simp [Q, P, I, fromBlocks_multiply, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
  have hp : P * Q = 1 := by
    simp [P,Q,I,fromBlocks_multiply, fromBlocks_one]
  have e := congrArg Matrix.charpoly h
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hp, one_mul, Matrix.charpoly_fromBlocks_zero₂₁] at e
  simp_all
