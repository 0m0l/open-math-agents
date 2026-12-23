import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The scalar fixed-point step for stationary degenerate Hamilton–Jacobi equations

Source: arXiv:1910.04486, *An application of global gradient estimates in Lorentz–Morrey
spaces: the existence of stationary solution to degenerate diffusive Hamilton–Jacobi
equations*, the second step of the proof of the main theorem. For constants `c > 0`,
`θ > 1` and `δ₀ = (1/(cθ)) ((θ - 1)/(cθ))^(θ - 1)`, and a datum size `0 < a ≤ δ₀`, the
authors study `g(y) = (cy + ca)^(θ/(θ - 1)) - y` on `[0, ∞)`: it is positive at `0`, its
critical point is `y* = θδ₀ - a > 0` with `g(y*) = a - δ₀ ≤ 0`, and `g` has exactly one zero
`y₀` in `(0, y*]`, which gives the a priori bound used in the fixed-point argument.
Credit: @yhay81

Conventions. Powers with real exponents are `Real.rpow`; all bases below are positive.

Stated here: under `0 < c`, `1 < θ`, `0 < a ≤ δ₀`: `g(0) > 0`, `y* = θδ₀ - a > 0`,
`g(y*) = a - δ₀`, `g` is strictly decreasing on `[0, y*]`, and `g` has exactly one zero in
`(0, y*]`.

Not stated: the Hamilton–Jacobi equation, renormalized solutions, the Lorentz–Morrey
estimates and the fixed-point argument itself; the paper takes `a` to be a norm of the
datum, and `a > 0` is assumed here so that `g(0) > 0`.
-/

namespace OMA.S_arxiv_1910_04486

/-- `δ₀ = (1/(cθ)) ((θ - 1)/(cθ))^(θ - 1)`. -/
noncomputable def delta0 (c θ : ℝ) : ℝ := 1 / (c * θ) * ((θ - 1) / (c * θ)) ^ (θ - 1)

/-- `g(y) = (cy + ca)^(θ/(θ - 1)) - y`. -/
noncomputable def g (c θ a y : ℝ) : ℝ := (c * y + c * a) ^ (θ / (θ - 1)) - y

/-- The properties of `g` used in the fixed-point step. -/
theorem main : ∀ c θ a : ℝ, 0 < c → 1 < θ → 0 < a → a ≤ delta0 c θ →
    0 < g c θ a 0 ∧ 0 < θ * delta0 c θ - a ∧
    g c θ a (θ * delta0 c θ - a) = a - delta0 c θ ∧
    StrictAntiOn (g c θ a) (Set.Icc 0 (θ * delta0 c θ - a)) ∧
    ∃! y₀ : ℝ, y₀ ∈ Set.Ioc 0 (θ * delta0 c θ - a) ∧ g c θ a y₀ = 0 := by
  sorry

end OMA.S_arxiv_1910_04486
