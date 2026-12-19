import OMAStatements.S_mo_250310
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_250310.main := by
  intro n r hrn H α W
  have hW : W = H * Matrix.diagonal α * H.conjTranspose := by
    ext j k
    simp only [W, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hle : Fintype.card (Fin r) ≤ Fintype.card (Fin n) := by simpa using hrn
  refine ⟨hW, ?_, ?_⟩
  · rw [hW, Matrix.mul_assoc, Matrix.charpoly_mul_comm_of_le H _ hle, Matrix.mul_assoc]
    simp
  · rw [Matrix.charpoly_mul_comm_of_le H _ hle]
    simp
