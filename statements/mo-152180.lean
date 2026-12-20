import Mathlib

/-!
# The Beta integral in terms of the Gamma function

Source: https://mathoverflow.net/questions/152180
Credit: @vince-gonzalez

The post asks for a closed form for a definite integral over `[0,1]` whose integrand is
`t^(-a) (1-t)^N (1-xt)^(-a)` times a Gauss hypergeometric factor, and reports that Kummer's
quadratic transformation does not apply directly.

Formalized here is the identity every reduction of such an integral passes through: for complex `s`
and `t` with positive real part, `Γ s * Γ t = Γ (s + t) * B s t`, where `B` is the Euler Beta
integral `∫₀¹ u^(s-1) (1-u)^(t-1) du`. The factors `t^(-a) (1-t)^N` in the post's integrand are a
Beta kernel, and expanding the hypergeometric factor in a series turns the integral into a sum of
Beta integrals, each evaluated by this identity.

NOT captured: the Gauss hypergeometric function `₂F₁` and its series, Kummer's quadratic
transformation, the argument `4xt(1-xt)`, the parameters `a`, `N` and `k`, and the closed form the
post is after.
-/

namespace OMA.S_mo_152180

theorem main : ∀ (s t : ℂ), 0 < s.re → 0 < t.re →
    Complex.Gamma s * Complex.Gamma t
      = Complex.Gamma (s + t) * Complex.betaIntegral s t := by
  sorry

end OMA.S_mo_152180
