import OMAStatements.S_arxiv_1902_01766

open OMA.S_arxiv_1902_01766
open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_01766.main := by
  intro n k s A B Q U₁ U₂ W H hQ hW hnest hArnoldi hH i j hij
  have hblock :
      fromBlocks A B (1 : Matrix (Fin n) (Fin n) ℂ) (0 : Matrix (Fin n) (Fin n) ℂ) *
          fromRows (Q * U₁) (Q * U₂) =
        fromRows (A * (Q * U₁) + B * (Q * U₂)) (Q * U₁) := by
    simp only [Matrix.fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero]
  have hproject :
      (fromRows (Q * U₁) (Q * U₂))ᴴ * (W * H) =
        U₁ᴴ * Qᴴ * (A * (Q * U₁) + B * (Q * U₂)) + U₂ᴴ * U₁ := by
    rw [← hArnoldi, hblock]
    simp only [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromCols_mul_fromRows, Matrix.conjTranspose_mul]
    rw [Matrix.mul_assoc U₂ᴴ Qᴴ (Q * U₁), ← Matrix.mul_assoc Qᴴ Q U₁,
      hQ, Matrix.one_mul]
  have hentry :
      ((fromRows (Q * U₁) (Q * U₂))ᴴ * (W * H)) i j = H (Fin.castSucc i) j := by
    rw [hnest, Matrix.conjTranspose_submatrix]
    change (Wᴴ * (W * H)) (Fin.castSucc i) j = H (Fin.castSucc i) j
    rw [← Matrix.mul_assoc Wᴴ W H, hW, Matrix.one_mul]
  rw [← hproject, hentry]
  exact hH (Fin.castSucc i) j hij
