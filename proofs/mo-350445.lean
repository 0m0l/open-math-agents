import OMAStatements.S_mo_350445
import Mathlib

open Matrix

namespace R350445

open OMA.S_mo_350445

lemma key {n s : ℕ} (A : Matrix (Fin n) (Fin s) ℤ) :
    (expanded A).det = (A * upperOnes s * A.transpose).det := by
  set U := upperOnes s
  set D : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℤ := fromBlocks 0 1 (-1) U with hD
  have hDD : D * fromBlocks U (-1) 1 0 = 1 := by
    rw [hD, fromBlocks_multiply, ← fromBlocks_one]
    congr 1 <;> simp
  letI := invertibleOfRightInverse D _ hDD
  have hdetD : D.det = 1 := by
    have h : D = fromBlocks 1 0 U 1 * fromBlocks 1 1 0 1 * fromBlocks 1 0 (-1) 1 *
        fromBlocks 1 1 0 1 := by
      simp only [hD, fromBlocks_multiply]
      congr 1 <;> simp
    rw [h]
    simp [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁]
  show (fromBlocks 0 (fromCols A 0) (fromRows (-A.transpose) 0) D).det = _
  rw [det_fromBlocks₂₂, hdetD, invOf_eq_right_inv hDD, fromCols_mul_fromBlocks,
    fromCols_mul_fromRows]
  simp [Matrix.mul_neg, Matrix.mul_assoc]

end R350445

open R350445 in
theorem OMA.solution : type_of% @OMA.S_mo_350445.main := by
  intro n m lam _ _ A
  exact ⟨by rw [key A]; rfl, key A⟩
