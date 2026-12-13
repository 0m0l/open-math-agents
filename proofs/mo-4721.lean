import OMAStatements.S_mo_4721
import Mathlib

open Matrix in
open scoped MatrixOrder ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_4721.main := by
  classical
  intro n H hH
  constructor
  · rintro ⟨B, hB, hBt⟩
    obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.posSemidef.nonneg
    rw [Matrix.star_eq_conjTranspose] at hC
    have hu : IsUnit (Cᴴ * C) := by rw [← hC]; exact hB.isUnit
    refine ⟨Cᴴ, ?_, fun A hA => ?_⟩
    · rw [Matrix.isUnit_iff_isUnit_det] at hu ⊢
      rw [Matrix.det_mul] at hu
      exact isUnit_of_mul_isUnit_left hu
    · have := hBt A hA
      rw [hC] at this
      rw [Matrix.conjTranspose_conjTranspose]
      calc (C * A * Cᴴ).trace = (Cᴴ * (C * A)).trace := Matrix.trace_mul_comm _ _
        _ = (A * (Cᴴ * C)).trace := by rw [← mul_assoc, Matrix.trace_mul_comm]
        _ = 0 := this
  · rintro ⟨S, hS, hSt⟩
    refine ⟨S * Sᴴ, Matrix.PosDef.mul_conjTranspose_self S
      (Matrix.vecMul_injective_iff_isUnit.mpr hS), fun A hA => ?_⟩
    calc (A * (S * Sᴴ)).trace = (Sᴴ * (A * S)).trace := by
          rw [← mul_assoc, Matrix.trace_mul_comm]
      _ = 0 := by rw [← mul_assoc]; exact hSt A hA
