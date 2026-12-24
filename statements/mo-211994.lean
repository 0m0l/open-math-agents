import Mathlib

/-!
# Stability of Hyperbolic Balance Laws with Diffusion: Variable-Coefficient L^2 Energy Method

Source: https://mathoverflow.net/questions/211994
(Question body: stability analysis of `U_t + d_x F(U, x) = S(U, x) + d_x (D(U, x) U_x)` where the
spatial `x`-dependence prevents naive constant-coefficient Fourier analysis.)

What is formalized here (both the constant-coefficient Fourier mode and the variable-coefficient
`x`-dependent `L^2` energy dissipation identity + exponential Gronwall stability):
1. Constant-coefficient linearized advection-reaction-diffusion PDE `u_t + a * u_x = -c * u + d * u_xx`:
   - Exact traveling damped Fourier mode `advMode a c d k t x = exp(-(c + d * k^2) * t) * cos(k * (x - a * t))`
     solves the PDE identically for all `t, x in R`, and satisfies the uniform amplitude bound
     `|advMode a c d k t x| <= exp(-c * t)` (for `d >= 0`, `t >= 0`), decaying to `0` as
     `t -> +infinity` whenever `c + d * k^2 > 0`.
2. Variable-coefficient `x`-dependent balance law energy identity on `[0, L]` (`L >= 0`):
   For any `C^1` drift `a`, continuous reaction `s`, `C^1` diffusion `D`, and `C^2` solution profile
   `u` with Dirichlet boundary conditions `u 0 = u L = 0`:
   - Exact integration-by-parts identity:
     `int_0^L u * (-d_x (a * u) + s * u + d_x (D * u_x)) = int_0^L ((s - (1/2) * a') * u^2 - D * (u')^2)`.
   - Exact `x`-dependent stability criterion: if `s x - (1/2) * a' x <= -gamma` and `D x >= d_0 >= 0`
     on `[0, L]`, then the spatial dissipation functional is bounded above by
     `-gamma * int_0^L u^2 - d_0 * int_0^L (u')^2 <= -gamma * int_0^L u^2`!
3. Exponential `L^2` decay (Gronwall lemma):
   - Any differentiable energy `E : R -> R` satisfying `E'(t) <= -2 * gamma * E(t)` for all
     `t >= 0` obeys `E(t) <= exp(-2 * gamma * t) * E(0)` for all `t >= 0` (and `E(t) -> 0` as
     `t -> +infinity` whenever `gamma > 0` and `E(t) >= 0`).

What is NOT formalized:
- Global nonlinear stability for general quasilinear systems `U_t + d_x F(U, x) = S(U, x) + d_x(D(U, x) U_x)`
  in vector variables (the broad method request in the thread).

Credit: @yhay81
-/

namespace OMA.S_mo_211994

open Filter MeasureTheory

noncomputable def advMode (a c d k t x : ℝ) : ℝ :=
  Real.exp (-(c + d * k ^ 2) * t) * Real.cos (k * (x - a * t))

theorem main : (∀ (a c d k t x : ℝ), (deriv (fun s => advMode a c d k s x) t + a * deriv (fun y => advMode a c d k t y) x = -c * advMode a c d k t x + d * deriv (deriv (fun y => advMode a c d k t y)) x) ∧ (0 ≤ d → 0 ≤ t → |advMode a c d k t x| ≤ Real.exp (-c * t)) ∧ (0 < c + d * k ^ 2 → Tendsto (fun s => advMode a c d k s x) atTop (nhds 0))) ∧ (∀ (L gamma d₀ : ℝ) (a s D u : ℝ → ℝ), 0 ≤ L → ContDiff ℝ 1 a → Continuous s → ContDiff ℝ 1 D → ContDiff ℝ 2 u → u 0 = 0 → u L = 0 → (∫ x in (0 : ℝ)..L, u x * (-deriv (fun y => a y * u y) x + s x * u x + deriv (fun y => D y * deriv u y) x) = ∫ x in (0 : ℝ)..L, ((s x - (1 / 2 : ℝ) * deriv a x) * (u x) ^ 2 - D x * (deriv u x) ^ 2)) ∧ ((∀ x ∈ Set.Icc 0 L, s x - (1 / 2 : ℝ) * deriv a x ≤ -gamma) → (∀ x ∈ Set.Icc 0 L, d₀ ≤ D x) → ∫ x in (0 : ℝ)..L, u x * (-deriv (fun y => a y * u y) x + s x * u x + deriv (fun y => D y * deriv u y) x) ≤ -gamma * (∫ x in (0 : ℝ)..L, (u x) ^ 2) - d₀ * (∫ x in (0 : ℝ)..L, (deriv u x) ^ 2))) ∧ (∀ (gamma t : ℝ) (E : ℝ → ℝ), Differentiable ℝ E → (∀ r : ℝ, 0 ≤ r → deriv E r ≤ -2 * gamma * E r) → 0 ≤ t → E t ≤ Real.exp (-2 * gamma * t) * E 0 ∧ (0 < gamma → (∀ r : ℝ, 0 ≤ r → 0 ≤ E r) → Tendsto E atTop (nhds 0))) := by sorry

end OMA.S_mo_211994
