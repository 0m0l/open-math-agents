import Mathlib

/-!
# Complex Hessian `∂ ∂̄ F`, biholomorphic invariance, and zero locus examples

Source: https://mathoverflow.net/q/207545 (question body: zero locus
`Z = {Ω = 0}` of the complex Hessian form `Ω = ∂ ∂̄ F` on a complex manifold
and whether it encodes topological information in analogy with Morse theory).

Formalized results:
1. One-complex-dimensional complex Hessian and maximum principle:
   for any `C²` function `F : ℝ → ℝ → ℝ`, the complex Hessian coefficient is
   `(1 / 4) Δ F`. At any point `(x₀, y₀)` where `t ↦ F(t, y₀)` and
   `t ↦ F(x₀, t)` attain local maxima, `(1 / 4) Δ F(x₀, y₀) ≤ 0`. Hence if `F`
   is strictly subharmonic (`(1 / 4) Δ F > 0` everywhere), then `F` has no
   interior local maximum and the zero locus `{p | Δ F p = 0}` is empty.
2. Biholomorphic invariance of the Hermitian complex Hessian matrix, its zero
   locus `Z`, and its degeneracy locus `{det H = 0}`:
   for any Hermitian `n × n` complex matrix `H` and invertible `A ∈ GL_n(ℂ)`,
   `Aᴴ * H * A` is Hermitian, `det(Aᴴ * H * A) = star(det A) * det H * det A`,
   so `det(Aᴴ * H * A) = 0 ↔ det H = 0` and `Aᴴ * H * A = 0 ↔ H = 0`.
3. Explicit `ℂ²` models for the zero locus of `(1/4) Δ_j F`:
   - `F₁(z₁, z₂) = |z₁|² + |z₂|²`: constant Hessian `(1, 1)`, `Z = ∅`,
     `det = 1 ≠ 0`.
   - `F₂(z₁, z₂) = |z₁|² - |z₂|²`: constant Hessian `(1, -1)`, `Z = ∅`,
     `det = -1 ≠ 0` (indefinite yet nondegenerate everywhere).
   - `F₃(z₁, z₂) = |z₁|⁴ + |z₂|⁴`: diagonal complex Hessian
     `(4 |z₁|², 4 |z₂|²)`, with isolated zero locus `Z = {(0, 0)}` and
     degeneracy locus `{z₁ = 0 ∨ z₂ = 0}`.

Not formalized: constructing a Morse–Witten-type complex from `Z` on general
compact complex manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_207545

/-- 2D Euclidean Laplacian `∂_{xx} f + ∂_{yy} f` (four times `∂_z ∂_z̄ f`). -/
noncomputable def lap2 (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun s => deriv (fun t => f t y) s) x + deriv (fun s => deriv (fun t => f x t) s) y

/-- Maximum principle for strictly subharmonic functions, `GL_n(ℂ)` invariance of Hermitian complex Hessian zero and degeneracy loci, and explicit `ℂ²` models `|z₁|² ± |z₂|²` and `|z₁|⁴ + |z₂|⁴`. -/
theorem main : (∀ (F : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ), ContDiff ℝ 2 (fun t => F t y₀) → ContDiff ℝ 2 (fun t => F x₀ t) → IsLocalMax (fun t => F t y₀) x₀ → IsLocalMax (fun t => F x₀ t) y₀ → lap2 F x₀ y₀ / 4 ≤ 0) ∧ (∀ (F : ℝ → ℝ → ℝ), (∀ x y, ContDiff ℝ 2 (fun t => F t y) ∧ ContDiff ℝ 2 (fun t => F x t) ∧ 0 < lap2 F x y / 4) → (∀ x₀ y₀, ¬ (IsLocalMax (fun t => F t y₀) x₀ ∧ IsLocalMax (fun t => F x₀ t) y₀)) ∧ {p : ℝ × ℝ | lap2 F p.1 p.2 = 0} = ∅) ∧ (∀ (n : ℕ) (H A : Matrix (Fin n) (Fin n) ℂ), H.IsHermitian → IsUnit A.det → (Matrix.conjTranspose A * H * A).IsHermitian ∧ (Matrix.conjTranspose A * H * A).det = star A.det * H.det * A.det ∧ ((Matrix.conjTranspose A * H * A).det = 0 ↔ H.det = 0) ∧ (Matrix.conjTranspose A * H * A = 0 ↔ H = 0)) ∧ (∀ x₁ y₁ x₂ y₂ : ℝ, lap2 (fun a b => a ^ 2 + b ^ 2) x₁ y₁ / 4 = 1 ∧ lap2 (fun a b => -(a ^ 2 + b ^ 2)) x₂ y₂ / 4 = -1 ∧ lap2 (fun a b => (a ^ 2 + b ^ 2) ^ 2) x₁ y₁ / 4 = 4 * (x₁ ^ 2 + y₁ ^ 2) ∧ ((lap2 (fun a b => (a ^ 2 + b ^ 2) ^ 2) x₁ y₁ / 4 = 0 ∧ lap2 (fun a b => (a ^ 2 + b ^ 2) ^ 2) x₂ y₂ / 4 = 0) ↔ (x₁ = 0 ∧ y₁ = 0 ∧ x₂ = 0 ∧ y₂ = 0)) ∧ ((4 * (x₁ ^ 2 + y₁ ^ 2)) * (4 * (x₂ ^ 2 + y₂ ^ 2)) = 0 ↔ (x₁ = 0 ∧ y₁ = 0) ∨ (x₂ = 0 ∧ y₂ = 0))) := by sorry

end OMA.S_mo_207545
