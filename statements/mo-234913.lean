import Mathlib

/-!
# Evaluating an integral of a periodic function: is it positive?

Source: https://mathoverflow.net/questions/234913
Credit: @TannerHurst

The question (MathOverflow 234913, asked in 2016) asks for a proof that the integral
`I_t(x) = ∫_{-∞}^{∞} exp(-cosh²(u) / (2x)) exp(-u² / (2t)) cos(π u / (2t)) cosh(u) du`
is positive for all `x, t > 0`. The asker gives equivalent forms of `I_t(x)` and notes that
`f(x) = e^{π²/(8t)} I_t(x) / (2π √(t x³))` integrates to `1`, so that positivity would make `f` a
probability density; those remarks are context and are not stated.

What is stated: the claim as asked, `I_t(x) > 0` for all `x > 0` and `t > 0`.

Remarks (not part of the formal statement). The integrand is continuous and decays faster than any
exponential because of the factor `exp(-cosh²(u) / (2x))`, so it is Lebesgue integrable and the
integral below is the genuine one. A numerical check with 80- to 300-digit arithmetic found
`I_t(x) > 0` at every grid point that the precision could resolve, for `x` from `0.01` to `100` and
`t` from `0.02` to `50`; for small `t` the value is extremely small (about `6 · 10⁻¹⁰⁶` at
`t = 0.02`, `x = 1`), because the cosine factor oscillates against a narrow Gaussian.

Conventions: `cosh²(u)` is `Real.cosh u ^ 2`, and the integral over the real line is the Bochner
integral `∫ u : ℝ, …` against Lebesgue measure.
-/

namespace OMA.S_mo_234913

/-- The integral `I_t(x)` of the question. -/
noncomputable def I (t x : ℝ) : ℝ :=
  ∫ u : ℝ, Real.exp (-(Real.cosh u ^ 2) / (2 * x)) * Real.exp (-(u ^ 2) / (2 * t)) *
    Real.cos (Real.pi * u / (2 * t)) * Real.cosh u

/-- `I_t(x) > 0` for all `x > 0` and `t > 0`. -/
theorem main : ∀ x t : ℝ, 0 < x → 0 < t → 0 < I t x := by
  sorry

end OMA.S_mo_234913
