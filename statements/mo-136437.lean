import Mathlib

/-!
# Monge-Ampere Optimal Transport Potentials, Legendre Duality, and Anisotropic Degeneration

Source: https://mathoverflow.net/questions/136437
(Question body: Caffarelli's tangential `C^{1, alpha}` boundary regularity theorem for convex
solutions of `det D^2 u = chi_Omega` when `grad u(Omega)` is bounded and convex, and whether
global Lipschitz regularity suffices without convexity of `grad u(Omega)`.)

What is formalized here (exact 2D Monge-Ampere potentials, Legendre duality, and degeneration):
1. Symmetric positive-definite `2x2` quadratic potential `quadPot a b c x = (1/2)(a x_0^2 + 2 b x_0 x_1 + c x_1^2)`
   (`a > 0`, `a * c - b^2 > 0`):
   - Exact Hessian entries equal `[[a, b], [b, c]]`, positive trace `a + c > 0`, exact
     Monge-Ampere determinant `det D^2 u = a * c - b^2 > 0`.
   - Strict convexity: `quadPot a b c ((x + y) / 2) < (quadPot a b c x + quadPot a b c y) / 2`
     for all `x != y` in `R^2`.
2. Exact Legendre transform `u*(p)` of `quadPot a b c` (`D = a * c - b^2 > 0`):
   - `quadDual a b c p = (1/(2 D)) (c p_0^2 - 2 b p_0 p_1 + a p_1^2)` satisfies the Fenchel-Young
     inequality `u(x) + u*(p) >= x_0 * p_0 + x_1 * p_1` for all `x, p in R^2`, with equality iff
     `p = grad u(x) = (a x_0 + b x_1, b x_0 + c x_1)`.
   - Exact dual Monge-Ampere equation: `det D^2 u* = (det D^2 u)^{-1} = 1 / D`.
3. One-parameter anisotropic solution family `u_eps(x, y) = (eps / 2) * x^2 + (1 / (2 * eps)) * y^2`
   (`eps > 0`):
   - Solves `det D^2 u_eps = 1` identically for every `eps > 0` (uniform right-hand side!).
   - Yet the tangential curvature `d_xx u_eps = eps -> 0+` degenerates while the normal curvature
     `d_yy u_eps = 1 / eps -> +infinity` as `eps -> 0+`, and `grad u_eps(B_1)` stretches
     unboundedly (illustrating why controlling the shape/boundedness of `grad u(Omega)` is
     essential for uniform estimates on solutions of `det D^2 u = 1`!).

What is NOT formalized:
- Whether Lipschitz regularity of `u` alone suffices in Caffarelli's tangential boundary regularity
  argument without assuming convexity of `grad u(Omega)` (the open question in the thread).

Credit: @yhay81
-/

namespace OMA.S_mo_136437

open Filter

noncomputable def quadPot (a b c : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (a * (x 0) ^ 2 + 2 * b * x 0 * x 1 + c * (x 1) ^ 2)

noncomputable def quadDual (a b c : ℝ) (p : Fin 2 → ℝ) : ℝ :=
  let D := a * c - b ^ 2
  (1 / (2 * D)) * (c * (p 0) ^ 2 - 2 * b * p 0 * p 1 + a * (p 1) ^ 2)

noncomputable def pDeriv2 (j : Fin 2) (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  deriv (fun s => f (Function.update x j s)) (x j)

theorem main : (∀ (a b c : ℝ) (x y : Fin 2 → ℝ), 0 < a → 0 < a * c - b ^ 2 → pDeriv2 0 (pDeriv2 0 (quadPot a b c)) x = a ∧ pDeriv2 0 (pDeriv2 1 (quadPot a b c)) x = b ∧ pDeriv2 1 (pDeriv2 1 (quadPot a b c)) x = c ∧ pDeriv2 0 (pDeriv2 0 (quadPot a b c)) x * pDeriv2 1 (pDeriv2 1 (quadPot a b c)) x - (pDeriv2 0 (pDeriv2 1 (quadPot a b c)) x) ^ 2 = a * c - b ^ 2 ∧ 0 < a + c ∧ (x ≠ y → quadPot a b c ((1 / 2 : ℝ) • (x + y)) < (quadPot a b c x + quadPot a b c y) / 2)) ∧ (∀ (a b c : ℝ) (x p : Fin 2 → ℝ), 0 < a → 0 < a * c - b ^ 2 → x 0 * p 0 + x 1 * p 1 ≤ quadPot a b c x + quadDual a b c p ∧ (quadPot a b c x + quadDual a b c p = x 0 * p 0 + x 1 * p 1 ↔ p 0 = a * x 0 + b * x 1 ∧ p 1 = b * x 0 + c * x 1) ∧ pDeriv2 0 (pDeriv2 0 (quadDual a b c)) p * pDeriv2 1 (pDeriv2 1 (quadDual a b c)) p - (pDeriv2 0 (pDeriv2 1 (quadDual a b c)) p) ^ 2 = (a * c - b ^ 2)⁻¹) ∧ (∀ (ε : ℝ) (x : Fin 2 → ℝ), 0 < ε → pDeriv2 0 (pDeriv2 0 (quadPot ε 0 ε⁻¹)) x * pDeriv2 1 (pDeriv2 1 (quadPot ε 0 ε⁻¹)) x - (pDeriv2 0 (pDeriv2 1 (quadPot ε 0 ε⁻¹)) x) ^ 2 = 1 ∧ Tendsto (fun δ : ℝ => pDeriv2 0 (pDeriv2 0 (quadPot δ 0 δ⁻¹)) x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧ Tendsto (fun δ : ℝ => pDeriv2 1 (pDeriv2 1 (quadPot δ 0 δ⁻¹)) x) (nhdsWithin 0 (Set.Ioi 0)) atTop) := by sorry

end OMA.S_mo_136437
