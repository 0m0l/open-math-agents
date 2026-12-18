import Mathlib

/-!
# Energy quantization for harmonic maps from ℝ² to S²

Source: https://mathoverflow.net/questions/464506

Assume that $U : \mathbb{R}^2 \to S^2 = \{y \in \mathbb{R}^3 : |y| = 1\}$ is a smooth solution of
the harmonic map equation $\Delta U + |\nabla U|^2 U = 0$ in $\mathbb{R}^2$ with finite Dirichlet
energy $\int_{\mathbb{R}^2} |\nabla U|^2 \, dx < +\infty$. Then
$$\frac{1}{4\pi} \int_{\mathbb{R}^2} |\nabla U|^2 \, dx \in \mathbb{N}_{\ge 0}.$$
-/

namespace OMA.S_mo_464506

open MeasureTheory

/-- Two-dimensional Euclidean space `ℝ²`. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- The `i`-th partial derivative `∂_i U(x)` of a map `U : ℝ² → ℝ³`. -/
noncomputable def partialDeriv (U : R2 → R3) (i : Fin 2) (x : R2) : R3 :=
  fderiv ℝ U x (EuclideanSpace.single i 1)

/-- The squared Frobenius norm `|∇U(x)|² = |∂₀ U(x)|² + |∂₁ U(x)|²`. -/
noncomputable def gradNormSq (U : R2 → R3) (x : R2) : ℝ :=
  ∑ i : Fin 2, ‖partialDeriv U i x‖ ^ 2

/-- The Laplacian `ΔU(x) = ∂₀² U(x) + ∂₁² U(x)`. -/
noncomputable def laplacian (U : R2 → R3) (x : R2) : R3 :=
  ∑ i : Fin 2, fderiv ℝ (partialDeriv U i) x (EuclideanSpace.single i 1)

theorem main :
    ∀ U : R2 → R3,
      ContDiff ℝ (⊤ : ℕ∞) U →
      (∀ x, ‖U x‖ = 1) →
      (∀ x, laplacian U x + gradNormSq U x • U x = 0) →
      Integrable (fun x => gradNormSq U x) volume →
      ∃ n : ℕ, (1 / (4 * Real.pi)) * ∫ x, gradNormSq U x = (n : ℝ) := by
  sorry

end OMA.S_mo_464506
