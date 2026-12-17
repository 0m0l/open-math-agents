import OMAStatements.S_mo_164163
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_164163.main := by
  intro n k m Q B hQ hinj A D S
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  have hAD : A * D = 1 := by
    simp only [A, D]
    rw [← blockDiagonal_mul]
    simp only [Matrix.mul_nonsing_inv Q hdet]
    exact blockDiagonal_one
  have hDA : D * A = 1 := by
    simp only [A, D]
    rw [← blockDiagonal_mul]
    simp only [Matrix.nonsing_inv_mul Q hdet]
    exact blockDiagonal_one
  have hDk : D = Matrix.kronecker Q⁻¹ (1 : Matrix (Fin k) (Fin k) ℝ) := by
    ext ⟨i, l⟩ ⟨j, l'⟩
    simp only [D, blockDiagonal_apply, kronecker, kroneckerMap_apply, one_apply]
    split_ifs <;> simp_all
  have hDpos : D.PosDef := by
    rw [hDk]; exact hQ.inv.kronecker Matrix.PosDef.one
  refine ⟨?_, ?_, ?_⟩
  · have := hDpos.conjTranspose_mul_mul_same (B := Bᵀ) hinj
    simpa [conjTranspose_eq_transpose_of_trivial] using this
  · intro v
    have hsolve : ∀ w : Fin n × Fin k → ℝ, D *ᵥ w = OMA.S_mo_164163.solveBlock Q w := by
      intro w
      funext ⟨i, l⟩
      simp only [D, mulVec, dotProduct, blockDiagonal_apply, OMA.S_mo_164163.solveBlock,
        Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      simp [ite_mul, Finset.sum_ite_eq']
    simp only [S]
    rw [← mulVec_mulVec, ← mulVec_mulVec, hsolve]
  · rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    have h1 : B * D * A = B := by rw [Matrix.mul_assoc, hDA, Matrix.mul_one]
    have h2 : A * (D * Bᵀ) = Bᵀ := by rw [← Matrix.mul_assoc, hAD, Matrix.one_mul]
    rw [h1, h2]
    simp [S, Matrix.mul_assoc]
