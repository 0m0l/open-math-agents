import OMAStatements.S_mo_272185
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_272185.main := by
  intro n U Y h
  have key : (Uᴴ * Y * U)ᴴ * (Uᴴ * Y * U) = Uᴴ * (Yᴴ * Y) * U := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc U Uᴴ, h, Matrix.one_mul, Matrix.mul_assoc]
  rw [key, trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]
