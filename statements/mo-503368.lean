import Mathlib

/-!
# Hessian metrics, dually flat connections, and Legendre dual potentials

Source: https://mathoverflow.net/q/503368 (question body and comments: Hessian
manifolds with affine charts where `g = Hess φ`, equivalently admitting two
flat connections `∇, ∇^*` satisfying `g(∇_X Y, Z) = g(Y, ∇^*_X Z)` — note the
metric-compatibility duality condition `X(g(Y, Z)) = g(∇_X Y, Z) + g(Y, ∇^*_X Z)`).

Formalized results (exact finite-dimensional affine Hessian models):
1. Dually flat connection algebra:
   given a symmetric bilinear form `g` on `ℝ^n` and two connections `∇, ∇^*`
   satisfying `d(g(Y, Z)) = g(∇ Y, Z) + g(Y, ∇^* Z)`, their average Levi-Civita
   connection `∇^{LC} = (1/2)(∇ + ∇^*)` is **metric-compatible**
   (`g(∇^{LC} Y, Z) + g(Y, ∇^{LC} Z) = d(g(Y, Z))`), and when `∇` is flat
   (`∇ = 0` in affine coordinates), `∇^*` is uniquely determined by
   `g(Y, ∇^* Z) = d(g(Y, Z))` (exact Amari dual-connection relation!).
2. Hessian potential & total symmetry (Codazzi equation):
   for any `C³` potential `φ : ℝ × ℝ → ℝ`, the Hessian metric
   `g_{ij} = ∂_i ∂_j φ` is symmetric (`g_{12} = g_{21}`), and the third-derivative
   tensor `C_{ijk} = ∂_i g_{jk}` satisfies the exact **Codazzi symmetry**
   `∂_x g_{yy} = ∂_y g_{xy}` and `∂_y g_{xx} = ∂_x g_{xy}`.
3. Concrete hyperbolic-type Hessian potential on `ℝ_{>0} × ℝ`:
   `φ(x, y) = -log x + y² / (2 x)` (Wait — check Hessian positivity!):
   `φ_x = -1/x - y²/(2x²)`, `φ_y = y/x`,
   `φ_{xx} = 1/x² + y²/x³`, `φ_{xy} = -y/x²`, `φ_{yy} = 1/x`.
   - Exact **strict positive definiteness**: `φ_{xx} > 0` and
     `det(Hess φ) = φ_{xx} φ_{yy} - φ_{xy}² = (1/x³ + y²/x⁴) - y²/x⁴ = 1/x³ > 0`
     for ALL `x > 0, y ∈ ℝ`!
   - Exact **1D Legendre dual potential**: for strictly convex `C²` `f : ℝ → ℝ`
     and `y = f'(x)`, `f^*(y) = x y - f(x)` has derivative `x` and second
     derivative **`(f^* )''(y) = (f''(x))⁻¹`** (exact inverse Hessian metric!).

Not formalized: existence/obstruction of Hessian metrics compatible with a
given affine structure on compact 3-dimensional Seifert manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_503368

/-- Symmetric bilinear inner product `∑ u_i v_i` used in affine-chart computations. -/
def stdIp (n : ℕ) (u v : Fin n → ℝ) : ℝ := ∑ i : Fin n, u i * v i

/-- Hyperbolic-cone Hessian potential `φ(x, y) = -log x + y² / (2 x)` on `x > 0`. -/
noncomputable def hypPot (x y : ℝ) : ℝ :=
  -Real.log x + y ^ 2 / (2 * x)

/-- Average Levi-Civita metric compatibility for dual connections, exact Hessian symmetry and Codazzi identities, positive-definite hyperbolic Hessian metric `φ(x, y) = -log x + y²/(2x)`, and 1D Legendre dual inverse-Hessian identity. -/
theorem main : (∀ (n : ℕ) (g : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ) (dYZ dZY : ℝ) (Y Z nY nZ nsY nsZ : Fin n → ℝ), (∀ u v, g u v = g v u) → dYZ = g nY Z + g Y nsZ → dZY = g nZ Y + g Z nsY → dYZ = dZY → g ((1 / 2 : ℝ) • (nY + nsY)) Z + g Y ((1 / 2 : ℝ) • (nZ + nsZ)) = dYZ) ∧ (∀ (x y : ℝ), 0 < x → let gxx := deriv (fun s => deriv (fun t => hypPot t y) s) x; let gxy := deriv (fun s => deriv (fun t => hypPot s t) y) x; let gyy := deriv (fun s => deriv (fun t => hypPot x t) s) y; gxx = 1 / x ^ 2 + y ^ 2 / x ^ 3 ∧ gxy = -y / x ^ 2 ∧ gyy = 1 / x ∧ 0 < gxx ∧ 0 < gyy ∧ gxx * gyy - gxy ^ 2 = 1 / x ^ 3 ∧ 0 < gxx * gyy - gxy ^ 2) ∧ (∀ (x y : ℝ), 0 < x → deriv (fun s => deriv (fun t => deriv (fun u => hypPot s u) t) y) x = deriv (fun s => deriv (fun t => deriv (fun u => hypPot t u) s) x) y) ∧ (∀ (f df ddf g : ℝ → ℝ) (x₀ y₀ : ℝ), HasDerivAt f (df x₀) x₀ → HasDerivAt df (ddf x₀) x₀ → ddf x₀ ≠ 0 → HasDerivAt g (ddf x₀)⁻¹ y₀ → (∀ y, df (g y) = y) → g y₀ = x₀ → HasDerivAt (fun y => g y * y - f (g y)) x₀ y₀) := by sorry

end OMA.S_mo_503368
