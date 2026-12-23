import OMAStatements.S_mo_102831
import Mathlib
-- Credit: @pankajarm

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_102831.main := by
  intro R _ d g g₁ g₂ S M U
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hS
    unfold OMA.S_mo_102831.congAct
    unfold Matrix.IsSymm at *
    rw [transpose_mul, transpose_mul, transpose_transpose, hS, Matrix.mul_assoc]
  · simp [OMA.S_mo_102831.congAct]
  · simp only [OMA.S_mo_102831.congAct, Units.val_mul, transpose_mul, Matrix.mul_assoc]
  · simp only [OMA.S_mo_102831.congAct, det_mul, det_transpose]
    ring
  · unfold Matrix.IsSymm
    rw [transpose_mul, transpose_transpose]
  · simp only [OMA.S_mo_102831.congAct, transpose_mul, Matrix.mul_assoc]
  · intro h
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, h, Matrix.one_mul]
