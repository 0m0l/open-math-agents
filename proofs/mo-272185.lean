import OMAStatements.S_mo_272185
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_272185.main := by
  intro n U Y h
  simp only [conjTranspose_mul, conjTranspose_conjTranspose]
  calc
    _ = trace ((Uᴴ * (Yᴴ * (U * Uᴴ)) * Y) * U) := by simp only [mul_assoc]
    _ = trace (U * (Uᴴ * (Yᴴ * (U * Uᴴ)) * Y)) := trace_mul_comm _ _
    _ = trace (Yᴴ * Y) := by rw [h, mul_one, ← mul_assoc, ← mul_assoc, h, one_mul]
