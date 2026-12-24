import Mathlib

/-!
Source: https://mathoverflow.net/questions/335882
Credit: @Kay0k1

Explicit nonlinear two-chart neighborhood model for O(-1) plus O(-1): a quadratic shear in the second transition is removed by polynomial chart automorphisms fixing the zero section. Not arbitrary analytic neighborhoods.
-/

namespace OMA.S_mo_335882

theorem main :
  ∀ (a b : ℂ), ∃ F G : ℂ → ℂ → (ℂ ≃ ℂ),
    (∀ z, F z 0 0 = 0 ∧ G z 0 0 = 0) ∧
    ∀ z : ℂ, z ≠ 0 → ∀ u v : ℂ,
      G z⁻¹ (z*u) (z*v + (a*z^3+b)*u^2) = z * F z u v := by
  sorry

end OMA.S_mo_335882
