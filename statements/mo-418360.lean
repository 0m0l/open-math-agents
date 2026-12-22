import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The curvature product in the radial Laplacian

Source: https://mathoverflow.net/questions/418360 (Eduardo Longa)
Credit: @samuelkahessay

Use an orthonormal parallel frame along the ray with initial velocity x.
Write J for the Jacobi operator R(·,x,·,x), D for its second covariant
derivative along the ray, and B for the shape operator multiplied by r.
The Riccati equation r B' = B - B² - r² J(r), with B(0) = I, gives
3 B₂ = -J and 5 B₄ = -B₂² - D/2. The radial direction contributes zero
to these higher coefficients. Thus tr B₄ multiplies F'(r)/r at order
four, and tr D is the second directional derivative of Ricci on (x,x).

The displayed identity of Karp and Pinsky determines R#R uniquely.
We identify it pointwise as the contraction tr(J²), equivalently the
squared Hilbert-Schmidt norm since the Jacobi operator is symmetric.
-/

namespace OMA.S_mo_418360

abbrev Tensor (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

noncomputable def jacobi {n : ℕ} (R : Tensor n) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∑ a, ∑ b, R i a j b * x a * x b

noncomputable def sharp {n : ℕ} (R S : Tensor n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, jacobi R x i j * jacobi S x j i

theorem main :
    ∀ (n : ℕ) (R : Tensor n) (x : Fin n → ℝ)
      (D B₂ B₄ : Matrix (Fin n) (Fin n) ℝ),
      (∀ i j, 3 * B₂ i j = -jacobi R x i j) →
      (∀ i j, 5 * B₄ i j = -(B₂ * B₂) i j - D i j / 2) →
      ∀ q : ℝ, (B₄.trace = -(9 * D.trace + 2 * q) / 90 ↔ q = sharp R R x) := by
  sorry

end OMA.S_mo_418360
