import OMAStatements.S_arxiv_2512_00819

/-!
# Integer powers of the diagonal spin matrix
Credit: @Oceanswave

The diagonal-matrix homomorphism carries integer powers of units to
integer powers. Each coordinate of the resulting diagonal has exponent
equal to the product of the two weights.
-/
open OMA.S_arxiv_2512_00819

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_00819.main := by
  intro F _ _ _ q qHalf _ _ m n _ _
  have block (k : ℤ) :
      (↑(omega qHalf n ^ k) : Matrix (Fin (n+1)) (Fin (n+1)) F) =
        Matrix.diagonal (fun i => (↑(qHalf ^ (k * twiceWeight n i)) : F)) := by
    unfold omega
    rw [← map_zpow,Units.coe_map]
    change Matrix.diagonal ((diagonalWeights qHalf n ^ k).val : Fin (n+1) → F) = _
    congr 1
    funext i
    simp [diagonalWeights, ← zpow_mul, mul_comm]
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases hij : i=j
  · subst j
    rw [Matrix.blockDiagonal_apply_eq,block]
    by_cases hab : a=b
    · subst b
      simp [rHat]
    · simp [rHat,hab]
  · rw [Matrix.blockDiagonal_apply_ne _ _ _ hij]
    simp [rHat,hij]
