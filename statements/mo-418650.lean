import Mathlib

/-!
# Perelman's `W`-Entropy: Gaussian Minimizer, Scaling, and Uniform Lower Bound on `(0, τ₀]`

Source: https://mathoverflow.net/q/418650 (question body and comment).

The question asks how to deduce that Perelman's entropy functional `W(g, f, τ)` has a
**uniform** lower bound for `τ ∈ (0, τ₀]` (not merely a pointwise lower bound for each
fixed `τ > 0`), referencing Topping's *Lectures on Ricci Flow*.

This statement formalizes the exact analytic identities and scaling/log-Sobolev bounds
behind the uniform lower bound on `(0, τ₀]`:
1. Exact Euclidean Gaussian normalization and zero entropy: on `ℝ^n`, the Gaussian
   potential `f_τ(x) = ‖x‖² / (4 τ)` (`τ > 0`) satisfies
   `(4πτ)^{-n/2} ∫ e^{-f_τ(x)} dx = 1` and
   `W(g_Eucl, f_τ, τ) = ∫ (τ |∇f_τ|² + f_τ - n) (4πτ)^{-n/2} e^{-f_τ} dx = 0`.
2. Exact scale invariance: for any `c > 0`, replacing `(R, |∇f|², dV, τ)` by
   `(c⁻¹ R, c⁻¹ |∇f|², c^{n/2} dV, c τ)` leaves the pointwise integrand density
   `(τ (R + |∇f|²) + f - n) (4πτ)^{-n/2} e^{-f} dV` identically unchanged.
3. Exact 1D Gaussian family minimizing `W_Eucl`: for any `a > 0`, `τ > 0`, the
   normalized Gaussian density `ρ_a(x) = √(a / π) e^{-a x²}` with
   `f_a(x) = a x² - (1/2) log(4 a τ)` satisfies `∫ ρ_a = 1`,
   `∫ (τ (f_a')² + f_a - 1) ρ_a = (1/2) (4 a τ - 1 - log(4 a τ)) ≥ 0`, with equality
   if and only if `a = 1 / (4 τ)`.
4. Uniform lower bound on `(0, τ₀]` vs divergence as `τ → ∞`: for any `R_min ∈ ℝ`,
   `C ≥ 0` (the local log-Sobolev constant), and `τ₀ > 0`, the entropy lower envelope
   `τ R_min - C τ + (1/2) (s - 1 - log s)` is uniformly bounded below by
   `τ₀ * min (R_min - C) 0` for ALL `τ ∈ (0, τ₀]` and ALL `s > 0`; by contrast, whenever
   `R_min < 0`, `τ R_min + (1/2)(1 - 1 - log 1)` is unbounded below on `(0, ∞)`.
5. Exact `u`-variable substitution identity: writing `u(x) = (4πτ)^{-1/4} e^{-f(x)/2}`
   (`f` smooth, `τ > 0`), we have `∫ u² = ∫ (4πτ)^{-1/2} e^{-f}` and the pointwise
   integrand equality
   `(τ (R + (f')²) + f - 1) (4πτ)^{-1/2} e^{-f} = τ (R u² + 4 (u')²) - u² log(u²) - (1/2) log(4πτ) u² - u²`.

Not formalized here: the general Riemannian logarithmic Sobolev inequality on a compact
manifold `(M, g)` (Chow et al. Ch. 6 / Topping Lemma 8.1.8) or Perelman's monotonicity
formula along Ricci flow.

Conventions: `MeasureTheory.volume` is Lebesgue measure on `ℝ`; `deriv` is the 1D
derivative; `∑ i : Fin n, (x i)^2` is `‖x‖²`.
`Credit: @yhay81`.
-/

namespace OMA.S_mo_418650

open Real MeasureTheory

/-- 1D Euclidean Perelman `W`-entropy integrand for scale `τ` and potential `f`. -/
noncomputable def wIntegrand1D (R τ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (τ * (R + (deriv f x) ^ 2) + f x - 1) *
    ((4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(f x)))

/-- 1D Euclidean Perelman `W`-entropy integral. -/
noncomputable def wEntropy1D (R τ : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, wIntegrand1D R τ f x

/-- Exact Gaussian normalization, zero entropy, scaling invariance, 1D Gaussian family
inequality, uniform `(0, τ₀]` lower bound, and `u`-substitution identity for
Perelman's `W`-entropy. -/
theorem main :
    -- (1) Euclidean Gaussian `f_τ(x) = x² / (4 τ)` is normalized and has `W = 0` in 1D,
    --     and its `n`-dimensional factorized expectation `∑_{i=1}^n (2 τ (x_i/(2τ))² + x_i²/(4τ) - 1)`
    --     vanishes (giving `W_Eucl(f_τ, τ) = 0` in every dimension `n`).
    (∀ (n : ℕ) (τ : ℝ), 0 < τ →
      let f1 : ℝ → ℝ := fun x => x ^ 2 / (4 * τ)
      ((4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)) * ∫ x : ℝ, Real.exp (-(f1 x)) = 1) ∧
      wEntropy1D 0 τ f1 = 0 ∧
      (∑ _i : Fin n, wEntropy1D 0 τ f1) = 0) ∧
    -- (2) Exact scaling invariance of the `W`-entropy integrand density under
    --     `(R, |∇f|², dV, τ) ↦ (c⁻¹ R, c⁻¹ |∇f|², c^{n/2} dV, c τ)` for every `c > 0`.
    (∀ (n : ℕ) (c τ R gSq f : ℝ), 0 < c → 0 < τ →
      (c * τ * (c⁻¹ * R + c⁻¹ * gSq) + f - (n : ℝ)) *
        (4 * Real.pi * (c * τ)) ^ (-((n : ℝ) / 2)) * Real.exp (-f) * c ^ ((n : ℝ) / 2) =
      (τ * (R + gSq) + f - (n : ℝ)) *
        (4 * Real.pi * τ) ^ (-((n : ℝ) / 2)) * Real.exp (-f)) ∧
    -- (3) Exact 1D Gaussian family evaluation: for `a, τ > 0`, `f_a(x) = a x² - (1/2) log(4aτ)`
    --     is normalized, satisfies `W(0, τ, f_a) = (1/2)(4aτ - 1 - log(4aτ)) ≥ 0`, and
    --     attains `0` iff `a = 1 / (4 τ)`.
    (∀ (a τ : ℝ), 0 < a → 0 < τ →
      let fa : ℝ → ℝ := fun x => a * x ^ 2 - (1 / 2 : ℝ) * Real.log (4 * a * τ)
      ((4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)) * ∫ x : ℝ, Real.exp (-(fa x)) = 1) ∧
      wEntropy1D 0 τ fa = (1 / 2 : ℝ) * (4 * a * τ - 1 - Real.log (4 * a * τ)) ∧
      0 ≤ wEntropy1D 0 τ fa ∧
      (wEntropy1D 0 τ fa = 0 ↔ a = 1 / (4 * τ))) ∧
    -- (4) Uniform lower bound on `(0, τ₀]` vs unboundedness below on `(0, ∞)` when `R_min < 0`.
    (∀ (Rmin C τ0 : ℝ), 0 ≤ C → 0 < τ0 →
      (∀ τ ∈ Set.Ioc (0 : ℝ) τ0, ∀ s : ℝ, 0 < s →
        τ0 * min (Rmin - C) 0 ≤
          τ * Rmin - C * τ + (1 / 2 : ℝ) * (s - 1 - Real.log s)) ∧
      (Rmin < 0 → ∀ B : ℝ, ∃ τ : ℝ, 0 < τ ∧
        τ * Rmin + (1 / 2 : ℝ) * (1 - 1 - Real.log 1) < B)) ∧
    -- (5) Exact `u`-variable substitution `u(x) = (4πτ)^{-1/4} e^{-f(x)/2}` identity.
    (∀ (R τ : ℝ) (f : ℝ → ℝ) (x : ℝ), 0 < τ → DifferentiableAt ℝ f x →
      let u : ℝ → ℝ := fun y => (4 * Real.pi * τ) ^ (-(1 / 4 : ℝ)) * Real.exp (-(f y / 2))
      (u x) ^ 2 = (4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(f x)) ∧
      wIntegrand1D R τ f x =
        τ * (R * (u x) ^ 2 + 4 * (deriv u x) ^ 2) -
        (u x) ^ 2 * Real.log ((u x) ^ 2) -
        (1 / 2 : ℝ) * Real.log (4 * Real.pi * τ) * (u x) ^ 2 - (u x) ^ 2) := by
  sorry

end OMA.S_mo_418650
