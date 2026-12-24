import Mathlib

/-!
# Wave Equation Solution Operator, Light-Cone Riesz Kernel, and Half-Line Reflection

Source: https://mathoverflow.net/q/214502 (question body).

The question concerns parametrices for the wave solution operator
`G_t = sin(t √Δ) / √Δ` solving `(∂_{tt} + Δ) u = 0`, `u(0) = 0`, `∂_t u(0) = f`
with Schwartz kernel approximated by distributions supported in the light cone
`{t² ≥ d(x, y)²}`, including on manifolds with smooth boundary.

This statement formalizes exact fundamental properties of the wave propagator and
its 1D whole-line and half-line-with-boundary Riesz kernels:
1. Spectral mode propagator: `g(λ, t) = sin(t √λ) / √λ` (`λ > 0`, extended by `t` at
   `λ = 0`) solves `g'' + λ g = 0`, `g(λ, 0) = 0`, `g'(λ, 0) = 1`, and satisfies
   `|g(λ, t)| ≤ |t|` uniformly for all `λ ≥ 0`.
2. Whole-line 1D Riesz/d'Alembert kernel `W(t, x, y) = (1/2) · 1_{|x - y| ≤ t}` (`t ≥ 0`):
   it is supported in the light cone `{t² ≥ (x - y)²}`, and for any `C¹` function
   `f : ℝ → ℝ`, `u(t, x) = ∫ y, W(t, x, y) f(y) dy = (1/2) ∫_{x-t}^{x+t} f(y) dy`
   is a classical `C²` solution of `u_{tt} = u_{xx}` with `u(0, x) = 0`, `u_t(0, x) = f(x)`.
3. Half-line `[0, ∞)` Dirichlet boundary reflection kernel (flat boundary parametrix)
   `W_+(t, x, y) = (1/2) (1_{|x - y| ≤ t} - 1_{x + y ≤ t})`: it vanishes at `x = 0`, is
   supported in `{t² ≥ (x - y)²}` for `x, y ≥ 0` (since `x + y ≥ |x - y|`), and for any
   `C¹` `f : ℝ → ℝ` with `f(0) = 0`, the reflected odd-extension wave solution solves
   `u_{tt} = u_{xx}` for `t > 0, x > 0`, with `u(t, 0) = 0`, `u(0, x) = 0`, `u_t(0, x) = f(x)`.
4. Finite speed of propagation (backward light-cone energy monotonicity): if `u` is `C²`
   on `ℝ × ℝ` and solves `u_{tt} = u_{xx}`, then the local energy
   `E(t) = (1/2) ∫_{x₀-(T-t)}^{x₀+(T-t)} (u_t² + u_x²) dx` satisfies `E'(t) ≤ 0` for
   `t ∈ [0, T]`, forcing `u` to vanish at `(T, x₀)` if `u(0, ·) = u_t(0, ·) = 0` on
   `[x₀ - T, x₀ + T]`.

Not formalized here: curved manifolds with smooth boundary, Taylor–Melrose
Fourier–Airy integrals, glancing/gliding rays, or Bär–Gauduchon–Pfäffle distributional
asymptotics in general dimension `n ≥ 2`.

Conventions: `deriv` denotes 1D derivatives; `Set.indicator` represents characteristic
functions; `MeasureTheory.volume` is Lebesgue measure on `ℝ`.
`Credit: @yhay81`.
-/

namespace OMA.S_mo_214502

open Real MeasureTheory

/-- Spectral propagator `sin(t √λ) / √λ`, extended by `t` at `λ = 0`. -/
noncomputable def waveMode (lam t : ℝ) : ℝ :=
  if lam = 0 then t else Real.sin (t * Real.sqrt lam) / Real.sqrt lam

/-- Whole-line 1D Riesz/d'Alembert kernel `(1/2) 1_{|x-y| ≤ t}`. -/
noncomputable def riesz1D (t x y : ℝ) : ℝ :=
  if |x - y| ≤ t then (1 / 2 : ℝ) else 0

/-- Half-line `[0, ∞)` Dirichlet wave kernel via method of images. -/
noncomputable def rieszHalf1D (t x y : ℝ) : ℝ :=
  riesz1D t x y - (if x + y ≤ t then (1 / 2 : ℝ) else 0)

/-- Whole-line 1D d'Alembert solution `(1/2) ∫_{x-t}^{x+t} f(y) dy`. -/
noncomputable def dalembert (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ y in (x - t)..(x + t), f y

/-- Local energy inside the backward light cone slice `[x₀-(T-t), x₀+(T-t)]`. -/
noncomputable def coneEnergy (u : ℝ → ℝ → ℝ) (x0 T t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ y in (x0 - (T - t))..(x0 + (T - t)),
    (deriv (fun s => u s y) t) ^ 2 + (deriv (fun z => u t z) y) ^ 2

/-- Core wave propagator, Riesz light-cone, boundary reflection, and finite-speed
propagation identities. -/
theorem main :
    -- (1) Spectral mode solves `g'' + λ g = 0`, `g(0) = 0`, `g'(0) = 1`, `|g| ≤ |t|`.
    (∀ lam : ℝ, 0 ≤ lam →
      waveMode lam 0 = 0 ∧
      deriv (waveMode lam) 0 = 1 ∧
      (∀ t : ℝ, deriv (deriv (waveMode lam)) t + lam * waveMode lam t = 0) ∧
      (∀ t : ℝ, |waveMode lam t| ≤ |t|)) ∧
    -- (2) Whole-line 1D Riesz kernel is supported in the light cone and generates the
    --     classical wave solution for every `C¹` datum `f`.
    (∀ (t x y : ℝ), 0 ≤ t → riesz1D t x y ≠ 0 → (x - y) ^ 2 ≤ t ^ 2) ∧
    (∀ (f : ℝ → ℝ), ContDiff ℝ 1 f →
      (∀ x : ℝ, dalembert f 0 x = 0) ∧
      (∀ x : ℝ, deriv (fun s => dalembert f s x) 0 = f x) ∧
      (∀ t x : ℝ,
        deriv (fun s => deriv (fun r => dalembert f r x) s) t =
        deriv (fun z => deriv (fun w => dalembert f t w) z) x)) ∧
    -- (3) Half-line Dirichlet kernel vanishes at `x = 0`, stays supported in the
    --     light cone for `x, y ≥ 0`, and generates the Dirichlet wave solution via
    --     the odd extension of any `C¹` datum `f` with `f(0) = 0`.
    (∀ (t x y : ℝ), 0 ≤ t → 0 ≤ x → 0 ≤ y →
      rieszHalf1D t 0 y = 0 ∧
      (rieszHalf1D t x y ≠ 0 → (x - y) ^ 2 ≤ t ^ 2)) ∧
    (∀ (f : ℝ → ℝ), ContDiff ℝ 1 f → f 0 = 0 → (∀ x : ℝ, f (-x) = -f x) →
      (∀ t : ℝ, dalembert f t 0 = 0) ∧
      (∀ x : ℝ, dalembert f 0 x = 0) ∧
      (∀ x : ℝ, deriv (fun s => dalembert f s x) 0 = f x) ∧
      (∀ t x : ℝ,
        dalembert f t x =
          (1 / 2 : ℝ) * (∫ y in (x - t)..(x + t), f y) ∧
        (0 ≤ t → 0 ≤ x →
          (∫ y in |x - t|..(x + t), f y) = ∫ y in (x - t)..(x + t), f y))) ∧
    -- (4) Local backward-light-cone energy monotonicity and uniqueness for 1D `C²`
    --     solutions of `u_{tt} = u_{xx}`.
    (∀ (u : ℝ → ℝ → ℝ) (x0 T : ℝ),
      0 < T →
      ContDiff ℝ 2 (Function.uncurry u) →
      (∀ t x : ℝ,
        deriv (fun s => deriv (fun r => u r x) s) t =
        deriv (fun z => deriv (fun w => u t w) z) x) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt (coneEnergy u x0 T)
        (-(1 / 2 : ℝ) *
          ((deriv (fun s => u s (x0 + (T - t))) t -
              deriv (fun z => u t z) (x0 + (T - t))) ^ 2 +
           (deriv (fun s => u s (x0 - (T - t))) t +
              deriv (fun z => u t z) (x0 - (T - t))) ^ 2)) t) ∧
      ((∀ y ∈ Set.Icc (x0 - T) (x0 + T), u 0 y = 0 ∧ deriv (fun s => u s y) 0 = 0) →
        u T x0 = 0)) := by
  sorry

end OMA.S_mo_214502
