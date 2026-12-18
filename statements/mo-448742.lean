import Mathlib
/-! # Questions related to a paper of Cowling--Haagerup and uniform lattices of Sp(1,n)
https://mathoverflow.net/questions/448742

Abstract form of Question 1. The test functions form a subspace D of the
ambient normed space. Their values on U are encoded by the linear restriction
map r (with I indexing U). The cutoff constant is the infimum of the norms of
test functions restricting to one.
-/
namespace OMA.S_mo_448742

def cutoffNorm {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Submodule ℂ E} (r : D →ₗ[ℂ] (I → ℂ)) : Set ℝ :=
  {t | ∃ u : D, (∀ i, r u i = 1) ∧ ‖u‖ = t}

theorem main : ∀ (E I : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Nonempty I] (D : Submodule ℂ E) (r : D →ₗ[ℂ] (I → ℂ)),
    (∃ u : D, ∀ i, r u i = 1) →
    ∃ L : E →L[ℂ] ℂ, ‖L‖ ≤ 1 ∧ ∀ u : D, (∀ i, r u i = 1) →
      L u = (sInf (cutoffNorm r) : ℝ) := by sorry

end OMA.S_mo_448742
