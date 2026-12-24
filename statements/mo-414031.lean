import Mathlib

/-!
Source: https://mathoverflow.net/questions/414031
Credit: @Kay0k1

Metric-free numerical calculation for projective hypersurface threefolds. Given the adjunction coefficient 5-d and the hypersurface Hilbert polynomial as a difference of ambient polynomials, vanishing of the coefficient is equivalent to oddness and determines the quintic polynomial. Adjunction and the exact sequence are inputs, not proved here.
-/

namespace OMA.S_mo_414031

theorem main :
  ∀ d : ℚ, 0 < d →
    let A := fun x : ℚ => (x+1)*(x+2)*(x+3)*(x+4)/24
    let P := fun x => A x - A (x-d)
    (5-d = 0 ↔ ∀ x, P (-x) = -P x) ∧
    (5-d = 0 → ∀ x, P x = (5*x^3+25*x)/6) := by
  sorry

end OMA.S_mo_414031
