import OMAStatements.S_mo_472989
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_472989.main := by
  intro n a c B hB A
  refine ⟨hB.eigenvalues, fun i => Sum.elim 0 (hB.eigenvectorBasis i), fun i => ?_, fun i j => ?_⟩
  · have h := hB.mulVec_eigenvectorBasis i
    ext k
    rcases k with k | k
    · simp [A, Matrix.mulVec, dotProduct, Matrix.fromBlocks, Fintype.sum_sum_type]
    · have := congrFun h k
      simp [A, Matrix.mulVec, dotProduct, Matrix.fromBlocks, Fintype.sum_sum_type] at this ⊢
      rw [← this]
  · have := (hB.eigenvectorBasis).orthonormal
    rw [orthonormal_iff_ite] at this
    have h2 := this i j
    simp [dotProduct, Fintype.sum_sum_type]
    rw [← h2]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
