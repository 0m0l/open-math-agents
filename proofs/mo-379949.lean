import OMAStatements.S_mo_379949
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_379949.main := by
  intro m n r _ _ _ _ _ _ B C hB hC
  let Bp : Matrix r m ℂ :=
    (Matrix.conjTranspose B * B)⁻¹ * Matrix.conjTranspose B
  let Cp : Matrix n r ℂ :=
    Matrix.conjTranspose C * (C * Matrix.conjTranspose C)⁻¹
  have hBp : Bp * B = 1 := by
    dsimp [Bp]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hB]
  have hCp : C * Cp = 1 := by
    dsimp [Cp]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hC]
  have hMinvH : Matrix.conjTranspose ((Matrix.conjTranspose B * B)⁻¹) =
      (Matrix.conjTranspose B * B)⁻¹ := by
    have h := Matrix.conjTranspose_nonsing_inv (Matrix.conjTranspose B * B)
    first
      | simpa [Matrix.conjTranspose_mul] using h
      | simpa [Matrix.conjTranspose_mul] using h.symm
  have hNinvH : Matrix.conjTranspose ((C * Matrix.conjTranspose C)⁻¹) =
      (C * Matrix.conjTranspose C)⁻¹ := by
    have h := Matrix.conjTranspose_nonsing_inv (C * Matrix.conjTranspose C)
    first
      | simpa [Matrix.conjTranspose_mul] using h
      | simpa [Matrix.conjTranspose_mul] using h.symm
  have hAX : (B * C) * (Cp * Bp) = B * Bp := by
    calc
      (B * C) * (Cp * Bp) = B * (C * Cp) * Bp := by
        simp only [Matrix.mul_assoc]
      _ = B * Bp := by
        rw [hCp]
        simp
  have hXA : (Cp * Bp) * (B * C) = Cp * C := by
    calc
      (Cp * Bp) * (B * C) = Cp * (Bp * B) * C := by
        simp only [Matrix.mul_assoc]
      _ = Cp * C := by
        rw [hBp]
        simp
  have hBpH : Matrix.conjTranspose (B * Bp) = B * Bp := by
    dsimp [Bp]
    rw [Matrix.conjTranspose_mul]
    simp [Matrix.conjTranspose_mul, hMinvH, Matrix.mul_assoc]
  have hCpH : Matrix.conjTranspose (Cp * C) = Cp * C := by
    dsimp [Cp]
    rw [Matrix.conjTranspose_mul]
    simp [Matrix.conjTranspose_mul, hNinvH, Matrix.mul_assoc]
  have hdecomp :
      Matrix.conjTranspose C * (C * Matrix.conjTranspose C)⁻¹ *
        (Matrix.conjTranspose B * B)⁻¹ * Matrix.conjTranspose B = Cp * Bp := by
    simp only [Cp, Bp, Matrix.mul_assoc]
  unfold OMA.S_mo_379949.IsMoorePenrose
  rw [hdecomp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      (B * C) * (Cp * Bp) * (B * C) =
          B * (C * Cp) * (Bp * B) * C := by
        simp only [Matrix.mul_assoc]
      _ = B * C := by
        rw [hCp, hBp]
        simp
  · calc
      (Cp * Bp) * (B * C) * (Cp * Bp) =
          Cp * (Bp * B) * (C * Cp) * Bp := by
        simp only [Matrix.mul_assoc]
      _ = Cp * Bp := by
        rw [hBp, hCp]
        simp
  · rw [hAX]
    exact hBpH
  · rw [hXA]
    exact hCpH
