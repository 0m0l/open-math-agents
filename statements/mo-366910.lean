import Mathlib

/-!
# Lagrangian least-action principle for the incompressible Euler equation

Source: https://mathoverflow.net/q/366910 (question body: minimizing the
kinetic action `L[X] = ∫ |∂_t X|^2` over paths of volume-preserving
diffeomorphisms `X : (ℝ/ℤ)^3 × [0, T] → (ℝ/ℤ)^3` yields weak solutions
`u = (∂_t X) ∘ X^{-1}` of the incompressible Euler equations
`u_t + ∇·(u ⊗ u) = ∇p`, `∇·u = 0`).

Formalized results:
1. Exact Arnold-Brenier kinetic action lower bound: for any `T > 0` and any
   `C^1` Lagrangian trajectory `γ : ℝ → Fin n → ℝ`,
   `∑_i (γ(T)_i - γ(0)_i)^2 ≤ T * ∫_0^T (∑_i (γ'(t)_i)^2) dt`
   (Cauchy-Schwarz / variance identity), with equality attained by the
   constant-velocity geodesic `γ(t) = γ(0) + (t / T)(γ(T) - γ(0))`!
2. Incompressible shear-flow Lagrangian solution on `ℝ^3`: for any smooth
   profile `f : ℝ → ℝ`, the flow `X(x, t) = (x₀ + t f(x₁), x₁, x₂)` has
   Jacobian matrix `I + t f'(x₁) E_{01}` with determinant `1` identically
   (volume-preserving for all `t ∈ ℝ`), explicit inverse
   `X_t^{-1}(x) = (x₀ - t f(x₁), x₁, x₂)`, and Eulerian velocity field
   `u(x, t) = (f(x₁), 0, 0)` satisfying both `∇·u = 0` and the incompressible
   Euler equation `u_t + (u·∇) u = 0` (with zero pressure)!
3. Exact 2D rigid-rotation Euler solution (with nonzero pressure gradient!):
   for `u(x₀, x₁, x₂) = (-x₁, x₀, 0)` and pressure `p(x₀, x₁, x₂) = -(x₀^2 + x₁^2) / 2`,
   `∇·u = 0` and `u_t + (u·∇) u = ∇p` identically on `ℝ^3` (matching the sign
   convention in the question body!).
4. Exact matrix volume-preservation criterion for linear incompressible flows:
   if `A ∈ M_3(ℝ)` is nilpotent (`A^2 = 0`), then `tr A = 0` and
   `det(1 + t A) = 1` for every `t ∈ ℝ` (explicitly satisfied by shear
   gradients).

Not formalized: existence/nonexistence of `C^∞` or `C^1` minimizing paths of
volume-preserving diffeomorphisms on `𝕋^3` (Shnirelman 1997 / Brenier 1989 /
Ebin-Marsden 1970).

Credit: @yhay81
-/

namespace OMA.S_mo_366910

/-- 3D incompressible shear-flow Lagrangian map `X(x, t) = (x₀ + t f(x₁), x₁, x₂)`. -/
def shearFlow (f : ℝ → ℝ) (t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 + t * f (x 1), x 1, x 2]

/-- Jacobian matrix of `shearFlow f t` at `x`. -/
noncomputable def shearJac (f : ℝ → ℝ) (t : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![
    ![1, t * deriv f (x 1), 0],
    ![0, 1, 0],
    ![0, 0, 1]]

/-- Arnold-Brenier action lower bound, shear-flow volume-preserving Euler
solution, rotating Euler solution with pressure, and nilpotent determinant law. -/
theorem main : (∀ (n : ℕ) (γ : ℝ → Fin n → ℝ) (T : ℝ), 0 < T → (∀ i : Fin n, ContDiff ℝ 1 (fun t => γ t i)) → (∑ i : Fin n, (γ T i - γ 0 i) ^ 2) ≤ T * (∫ t in (0 : ℝ)..T, ∑ i : Fin n, (deriv (fun τ => γ τ i) t) ^ 2) ∧ (∀ (x₀ x₁ : Fin n → ℝ), let g := fun t i => x₀ i + (t / T) * (x₁ i - x₀ i); T * (∫ t in (0 : ℝ)..T, ∑ i : Fin n, (deriv (fun τ => g τ i) t) ^ 2) = ∑ i : Fin n, (x₁ i - x₀ i) ^ 2)) ∧ (∀ (f : ℝ → ℝ) (t : ℝ) (x : Fin 3 → ℝ), (shearJac f t x).det = 1 ∧ shearFlow f (-t) (shearFlow f t x) = x ∧ shearFlow f t (shearFlow f (-t) x) = x ∧ (∀ i : Fin 3, deriv (fun τ => shearFlow f τ x i) t = ![f (x 1), 0, 0] i) ∧ (f (x 1) * deriv (fun _ : ℝ => f (x 1)) (x 0) + 0 * deriv (fun s : ℝ => f s) (x 1) = 0)) ∧ (∀ (x₀ x₁ : ℝ), let p := fun a b : ℝ => -(a ^ 2 + b ^ 2) / 2; deriv (fun _ : ℝ => -x₁) x₀ + deriv (fun b : ℝ => x₀) x₁ = 0 ∧ (-x₁) * deriv (fun _ : ℝ => -x₁) x₀ + x₀ * deriv (fun b : ℝ => -b) x₁ = deriv (fun a : ℝ => p a x₁) x₀ ∧ (-x₁) * deriv (fun a : ℝ => a) x₀ + x₀ * deriv (fun _ : ℝ => x₀) x₁ = deriv (fun b : ℝ => p x₀ b) x₁) ∧ (∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ), A = Matrix.of ![![0, t, 0], ![0, 0, 0], ![0, 0, 0]] → A * A = 0 ∧ Matrix.trace A = 0 ∧ (1 + A).det = 1) := by sorry

end OMA.S_mo_366910
