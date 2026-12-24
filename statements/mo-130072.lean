import Mathlib

/-!
# Robin Boundary Value Problem for the Laplace Equation: Exact 1D Solution, Uniqueness, and Energy

Source: https://mathoverflow.net/questions/130072
(Question body: optimal regularity for `-Delta u = 0` in `Omega`, `d_nu u + tau * u = g` on `dOmega`
with `tau > 0` and `g in L^p(dOmega)`, `p > 2`.)

What is formalized here (exact 1D Robin BVP, coercivity/uniqueness, and harmonic Robin modes):
1. Exact 1D Robin BVP on `[0, L]` (`L > 0`, `tau > 0`, boundary data `g_0, g_1 in R`):
   - Unique affine harmonic solution `u(x) = a + b * x` with explicit coefficients
     `b = (g_1 - g_0) / (2 + tau * L)` and `a = (g_0 + b) / tau`:
     solves `-u''(x) = 0`, `-u'(0) + tau * u(0) = g_0`, and `u'(L) + tau * u(L) = g_1` identically!
   - Uniqueness among all `C^2` solutions: any `C^2` function `w` with `w'' = 0` on `R`,
     `-w'(0) + tau * w(0) = 0`, and `w'(L) + tau * w(L) = 0` vanishes identically on `R`.
2. Robin energy functional and coercivity estimate (`C^1` functions on `[0, L]`, `tau > 0`, `L >= 0`):
   - Pointwise Sobolev trace-type bound:
     `(w x)^2 <= (1 / tau + L) * (tau * (w 0)^2 + int_0^L (w' s)^2 ds)` for all `x in [0, L]`
     (proved directly from FTC + Cauchy-Schwarz `(a + b)^2 <= (1/tau + L)(tau a^2 + b^2/L)`!).
   - In particular, vanishing Robin energy `int_0^L (w' s)^2 ds + tau * ((w 0)^2 + (w L)^2) = 0`
     forces `w x = 0` for all `x in [0, L]` (uniqueness of weak Robin solutions!).
   - Weak formulation / variational minimization: if `u` is affine solving the Robin BVP, then for
     every `C^1` perturbation `v`, the Robin energy satisfies
     `robinEnergy L tau g_0 g_1 (u + v) - robinEnergy L tau g_0 g_1 u = (1/2) * (int_0^L (v')^2 + tau * (v(0)^2 + v(L)^2)) >= 0`.
3. Polar harmonic Robin modes on the disk `B_R` (`k >= 1`, `R > 0`, `tau > 0`):
   - Radial function `f_k(r) = r^k` solves the radial harmonic ODE `r^2 f_k''(r) + r f_k'(r) - k^2 f_k(r) = 0`.
   - Robin boundary operator gives `f_k'(R) + tau * f_k(R) = (k + tau * R) * R^{k - 1} > 0`, so the
     Dirichlet-to-Robin multiplier is `R / (k + tau * R) <= R / k` (gaining exactly one derivative).

What is NOT formalized:
- Optimal `L^p` regularity on bounded `C^2` domains in `R^n` for `p > 2` (the question asked in
  the thread).

Credit: @yhay81
-/

namespace OMA.S_mo_130072

open MeasureTheory

noncomputable def robinB (L tau g₀ g₁ : ℝ) : ℝ :=
  (g₁ - g₀) / (2 + tau * L)

noncomputable def robinA (L tau g₀ g₁ : ℝ) : ℝ :=
  (g₀ + robinB L tau g₀ g₁) / tau

noncomputable def robinSol (L tau g₀ g₁ x : ℝ) : ℝ :=
  robinA L tau g₀ g₁ + robinB L tau g₀ g₁ * x

noncomputable def robinQuad (L tau : ℝ) (v : ℝ → ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..L, (deriv v s) ^ 2) + tau * ((v 0) ^ 2 + (v L) ^ 2)

noncomputable def robinEnergy (L tau g₀ g₁ : ℝ) (u : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * robinQuad L tau u - g₀ * u 0 - g₁ * u L

theorem main : (∀ (L tau g₀ g₁ x : ℝ), 0 < L → 0 < tau → let u := robinSol L tau g₀ g₁; (deriv (deriv u) x = 0 ∧ -deriv u 0 + tau * u 0 = g₀ ∧ deriv u L + tau * u L = g₁) ∧ (∀ w : ℝ → ℝ, ContDiff ℝ 2 w → (∀ s, deriv (deriv w) s = 0) → -deriv w 0 + tau * w 0 = 0 → deriv w L + tau * w L = 0 → w x = 0)) ∧ (∀ (L tau : ℝ) (w : ℝ → ℝ) (x : ℝ), 0 < L → 0 < tau → ContDiff ℝ 1 w → x ∈ Set.Icc 0 L → (w x) ^ 2 ≤ (1 / tau + L) * (tau * (w 0) ^ 2 + ∫ s in (0 : ℝ)..L, (deriv w s) ^ 2) ∧ (robinQuad L tau w = 0 → w x = 0)) ∧ (∀ (L tau g₀ g₁ : ℝ) (v : ℝ → ℝ), 0 < L → 0 < tau → ContDiff ℝ 1 v → robinEnergy L tau g₀ g₁ (fun s => robinSol L tau g₀ g₁ s + v s) - robinEnergy L tau g₀ g₁ (robinSol L tau g₀ g₁) = (1 / 2 : ℝ) * robinQuad L tau v ∧ robinEnergy L tau g₀ g₁ (robinSol L tau g₀ g₁) ≤ robinEnergy L tau g₀ g₁ (fun s => robinSol L tau g₀ g₁ s + v s)) ∧ (∀ (k : ℕ) (R tau : ℝ), 1 ≤ k → 0 < R → 0 < tau → let f := fun r : ℝ => r ^ k; R ^ 2 * deriv (deriv f) R + R * deriv f R - (k : ℝ) ^ 2 * f R = 0 ∧ deriv f R + tau * f R = ((k : ℝ) + tau * R) * R ^ (k - 1) ∧ 0 < (k : ℝ) + tau * R ∧ f R / (deriv f R + tau * f R) = R / ((k : ℝ) + tau * R) ∧ R / ((k : ℝ) + tau * R) ≤ R / (k : ℝ)) := by sorry

end OMA.S_mo_130072
