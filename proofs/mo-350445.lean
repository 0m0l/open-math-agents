import OMAStatements.S_mo_350445

open Matrix OMA.S_mo_350445

namespace ShiftedPlanePartitionProof

private theorem corner_det {s : ℕ} (J : Matrix (Fin s) (Fin s) ℤ) :
    (fromBlocks (0 : Matrix (Fin s) (Fin s) ℤ) 1 (-1) J).det = 1 := by
  let I : Matrix (Fin s) (Fin s) ℤ := 1
  let U := fromBlocks I I 0 I
  let L := fromBlocks I 0 (-I) I
  let V := fromBlocks I (-J) 0 I
  have eqn : fromBlocks 0 1 (-1) J = U * L * U * V := by
    simp [U, L, V, I, fromBlocks_multiply]
  rw [eqn]
  simp [U, L, V, I, det_mul]

theorem expand_det {n s : ℕ} (A : Matrix (Fin n) (Fin s) ℤ) :
    (expanded A).det = (A * upperOnes s * A.transpose).det := by
  let J := upperOnes s
  let D := fromBlocks (0 : Matrix (Fin s) (Fin s) ℤ) 1 (-1) J
  let E := fromBlocks J (-1) 1 (0 : Matrix (Fin s) (Fin s) ℤ)
  let inst : Invertible D :=
    { invOf := E
      invOf_mul_self := by simp [E, D, fromBlocks_multiply, fromBlocks_one]
      mul_invOf_self := by simp [E, D, fromBlocks_multiply, fromBlocks_one] }
  change (fromBlocks 0 (fromCols A 0) (fromRows (-A.transpose) 0) D).det = _
  rw [det_fromBlocks₂₂, show (⅟ D) = E from rfl, show D.det = 1 from corner_det J]
  simp [E, J, fromCols_mul_fromBlocks, fromCols_mul_fromRows]

end ShiftedPlanePartitionProof

theorem OMA.solution : type_of% @OMA.S_mo_350445.main := by
  intro n m lam _ _
  have h := ShiftedPlanePartitionProof.expand_det (singleBinomial lam m)
  exact ⟨by simp only [sppViaStembridge, h], h⟩
