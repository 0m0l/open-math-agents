import OMAStatements.S_arxiv_1902_01766
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_1902_01766.main := by
  intro n k s A B Q U₁ U₂ W H hQ hW hnest hArnoldi hH i j hij
  set V := fromRows (Q * U₁) (Q * U₂) with hVdef
  have hT : U₁ᴴ * Qᴴ * (A * (Q * U₁) + B * (Q * U₂)) + U₂ᴴ * U₁ =
      Vᴴ * (fromBlocks A B 1 0 * V) := by
    rw [hVdef, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromBlocks_mul_fromRows]
    erw [fromCols_mul_fromRows]
    rw [conjTranspose_mul, conjTranspose_mul]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero]
    rw [show U₂ᴴ * Qᴴ * (Q * U₁) = U₂ᴴ * (Qᴴ * Q) * U₁ by simp only [Matrix.mul_assoc],
      hQ, Matrix.mul_one, Matrix.mul_assoc]
  have hVW : Vᴴ * W = (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ).submatrix Fin.castSucc id := by
    rw [← hW, hnest]
    ext a b
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hT, hArnoldi]
  erw [← Matrix.mul_assoc]
  rw [hVW]
  have hcast : j.val + 1 < (Fin.castSucc i).val := by simpa using hij
  have := hH (Fin.castSucc i) j hcast
  simp [Matrix.mul_apply, Matrix.one_apply, this]
