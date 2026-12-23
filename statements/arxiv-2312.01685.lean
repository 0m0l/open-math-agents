import Mathlib

/-!
# Spectral projection identity for the linearized operator

Goro Akagi and Yasunori Maekawa, *Optimal rate of convergence to nondegenerate
asymptotic profiles for fast diffusion in domains*, equation (5.4).
https://arxiv.org/abs/2312.01685

The paper takes P₂ to be the spectral projection for the eigenvalue 1/μ₂ of the
symmetric operator A on the real Hilbert space H₀¹. The identity
P₂ = μ₂ P₂ ∘ A follows from this spectral characterization.
-/

namespace OMA.S_arxiv_2312_01685

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

noncomputable def eigenspaceProjection (A : H →L[ℝ] H) (eigenvalue : ℝ) : H →L[ℝ] H :=
  let B := A - eigenvalue • ContinuousLinearMap.id ℝ H
  letI : CompleteSpace B.ker := B.isComplete_ker.completeSpace_coe
  B.ker.starProjection

theorem main : ∀ (A : H →L[ℝ] H) (μ : ℝ),
    (A : H →ₗ[ℝ] H).IsSymmetric → 0 < μ →
    eigenspaceProjection A μ⁻¹ =
      μ • (eigenspaceProjection A μ⁻¹).comp A := by
  sorry

end OMA.S_arxiv_2312_01685
