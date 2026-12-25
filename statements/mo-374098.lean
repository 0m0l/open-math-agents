import Mathlib

/-!
# Quadratic-at-infinity Floer continuation homotopy and weak maximum principle

Source: https://mathoverflow.net/q/374098 (question body and comment:
continuation map interpolating two quadratic-at-infinity Hamiltonians `H₁, H₂`
on a Liouville manifold by rescaling so `H₂ > H₁` near infinity, interpolating
via `H_s`, and applying a maximum principle to continuation disks `H_s ∘ u`).

Formalized results:
1. Quadratic-at-infinity rescaling:
   for any `a₁, a₂ > 0` and `b₁, b₂ ∈ ℝ`, any rescaling factor `λ > a₁ / a₂`
   yields an explicit radius `R ≥ 0` such that
   `a₁ r² + b₁ < λ (a₂ r² + b₂)` for ALL `r ≥ R`!
2. Monotone interpolation homotopy `H_s(x) = (1 - β(s)) H₁(x) + β(s) H₂(x)`:
   for any differentiable cutoff `β : ℝ → ℝ` with `β'(s) ≥ 0`,
   `∂_s H_s(x) = β'(s) * (H₂(x) - H₁(x))`, which is `≥ 0` wherever
   `H₁(x) ≤ H₂(x)` (the exact monotonicity hypothesis for continuation maps
   in wrapped Floer theory!).
3. Exact 1D Hopf/weak maximum principle for subharmonic continuation profiles:
   - For any `C²` function `f : ℝ → ℝ` on `[a, b]` (`a ≤ b`) with `f''(x) ≥ 0`
     for all `x ∈ (a, b)`, `f(x) ≤ max (f a) (f b)` for ALL `x ∈ [a, b]`!
   - Consequently, if `f(a) ≤ M` and `f(b) ≤ M`, then `f(x) ≤ M` everywhere
     on `[a, b]` (exact radial barrier confining continuation disks inside a
     compact Liouville domain!).
4. Exact 1D screening/comparison maximum principle (`f'' ≥ c (f - M)`, `c > 0`):
   if `f` is `C²` on `[a, b]`, `f''(x) ≥ c (f(x) - M)` on `(a, b)`, and
   `f(a), f(b) ≤ M`, then `f(x) ≤ M` for ALL `x ∈ [a, b]` (no `ε` perturbation
   needed — direct second-derivative test at the global maximum!).

Not formalized: global Gromov compactness and wrapped Floer homology
`CW^*(L, L; H_i, J_i)` on Liouville manifolds with distinct contact boundaries.

Credit: @yhay81
-/

namespace OMA.S_mo_374098

/-- Quadratic-at-infinity rescaling threshold, monotone continuation homotopy derivative, exact 1D weak maximum principle for `f'' ≥ 0`, and screened comparison principle for `f'' ≥ c (f - M)`. -/
theorem main : (∀ (a₁ a₂ b₁ b₂ lam : ℝ), 0 < a₁ → 0 < a₂ → a₁ / a₂ < lam → ∃ R : ℝ, 0 ≤ R ∧ ∀ r : ℝ, R ≤ r → a₁ * r ^ 2 + b₁ < lam * (a₂ * r ^ 2 + b₂)) ∧ (∀ (β : ℝ → ℝ) (dβ s H₁ H₂ : ℝ), HasDerivAt β dβ s → HasDerivAt (fun t => (1 - β t) * H₁ + β t * H₂) (dβ * (H₂ - H₁)) s ∧ (0 ≤ dβ → H₁ ≤ H₂ → 0 ≤ dβ * (H₂ - H₁))) ∧ (∀ (f : ℝ → ℝ) (a b : ℝ), a ≤ b → ContDiff ℝ 2 f → (∀ x ∈ Set.Ioo a b, 0 ≤ deriv (deriv f) x) → ∀ x ∈ Set.Icc a b, f x ≤ max (f a) (f b)) ∧ (∀ (f : ℝ → ℝ) (a b c M : ℝ), a ≤ b → 0 < c → ContDiff ℝ 2 f → f a ≤ M → f b ≤ M → (∀ x ∈ Set.Ioo a b, c * (f x - M) ≤ deriv (deriv f) x) → ∀ x ∈ Set.Icc a b, f x ≤ M) := by sorry

end OMA.S_mo_374098
