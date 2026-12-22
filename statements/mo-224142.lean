import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
An infinitesimal answer to the general torus moment-fiber question.
We work in an arbitrary smooth chart at x. The Hamiltonian condition
for the component μ ξ identifies its derivative with contraction of
the symplectic form B at x by the fundamental vector A ξ.
The torus acts trivially on the dual Lie algebra. Hence equivariance
means that the moment components are constant on the orbit curves.
We use only those germs of the action. The infinitesimal stabilizer
is ker A. No regular-value assumption is made. In particular the
linearized fiber need not coincide with a manifold tangent space at
a critical point. This does not classify singular MV cycles.
-/

namespace OMA.S_mo_224142
open Filter Topology Module

def linearFiber {E L : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : L → E →L[ℝ] ℝ) : Submodule ℝ E :=
  ⨅ ξ, LinearMap.ker (D ξ).toLinearMap

theorem main :
    ∀ (E L : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [AddCommGroup L] [Module ℝ L] [FiniteDimensional ℝ L]
      (B : LinearMap.BilinForm ℝ E) (A : L →ₗ[ℝ] E)
      (μ : L → E → ℝ) (D : L → E →L[ℝ] ℝ) (x : E),
    B.Nondegenerate → B.IsRefl →
    (∀ ξ, HasFDerivAt (μ ξ) (D ξ) x) →
    (∀ ξ v, D ξ v = B (A ξ) v) →
    (∀ ξ, ∃ γ : ℝ → E, γ 0 = x ∧ HasDerivAt γ (A ξ) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ∀ η, μ η (γ t) = μ η x) →
    (∀ (γ : ℝ → E) (v : E), γ 0 = x → HasDerivAt γ v 0 →
      (∀ᶠ t in 𝓝 (0 : ℝ), ∀ η, μ η (γ t) = μ η x) → v ∈ linearFiber D) ∧
    linearFiber D = B.orthogonal A.range ∧
    B.orthogonal (linearFiber D) = A.range ∧
    A.range ≤ linearFiber D ∧
    finrank ℝ (linearFiber D) + finrank ℝ L = finrank ℝ E + finrank ℝ A.ker := by
  sorry

end OMA.S_mo_224142
