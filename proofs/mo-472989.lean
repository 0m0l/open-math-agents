import OMAStatements.S_mo_472989
import Mathlib
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_472989.main := by
  intro n a c B hB A
  let u : Fin n → (Fin n → ℝ) := fun i => ⇑(hB.eigenvectorBasis i)
  refine ⟨hB.eigenvalues, fun i => Sum.elim 0 (u i), fun i => ?_, fun i j => ?_⟩
  · have hu := hB.mulVec_eigenvectorBasis i
    simp only [A, fromBlocks_mulVec]
    funext k
    rcases k with k | k
    · simp
    · simp only [Sum.elim_inr, Pi.smul_apply, Pi.add_apply]
      have := congrFun hu k
      simp only [Pi.smul_apply] at this
      simp [Sum.elim_comp_inl, Sum.elim_comp_inr, u, this]
  · rw [sumElim_dotProduct_sumElim, zero_dotProduct, zero_add]
    have h := orthonormal_iff_ite.mp (hB.eigenvectorBasis.orthonormal) i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simp only [star_trivial] at h
    rw [dotProduct_comm] at h
    exact h
