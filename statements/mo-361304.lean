import Mathlib

/-!
# Stokes / integration by parts against the singular function `log |z|^2`
Source: https://mathoverflow.net/questions/361304

The asker meets `∫_{P^1} (∂_z ∂_{z̄} ω) log|z|² = ∫_{P^1} ω ∂_z ∂_{z̄} log|z|²` and asks how Stokes' theorem
can be used although `log|z|²` is singular at `0` and `∞`.  The mechanism is that `log|z|²` is locally
integrable and `∂_z ∂_{z̄} log|z|²` is not a function but the Dirac measure `π δ_0` at `0`
(Poincaré–Lelong; the point `∞` contributes the opposite delta on `P^1`).

We prove the local statement, for a test function `f` on `ℂ = ℝ × ℝ` (`z = x + i y`, smooth with compact
support, complex valued), with `∂_z ∂_{z̄} = (∂_x² + ∂_y²)/4`:
`∫_ℂ log(x²+y²) · ∂_z ∂_{z̄} f = π · f(0)`, the integral being the Lebesgue integral on `ℝ²`.
So the right hand side of the asker's identity is the delta contribution `π f(0)`, with no further boundary
term, even though the integrand on the left is singular at `0`.
-/

namespace OMA.S_mo_361304

theorem main : ∀ f : ℝ × ℝ → ℂ, (∀ k : ℕ, ContDiff ℝ k f) → HasCompactSupport f →
    ∫ p : ℝ × ℝ, (Real.log (p.1 ^ 2 + p.2 ^ 2) : ℂ) *
      ((1 / 4 : ℂ) * (fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) p (1, 0) +
        fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) p (0, 1))) = (Real.pi : ℂ) * f (0, 0) := by
  sorry

end OMA.S_mo_361304
