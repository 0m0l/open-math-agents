import Mathlib

/-!
Source: https://mathoverflow.net/questions/449394
Credit: @Kay0k1

Explicit A1 surface model xy=z squared: the two standard resolution charts cover the surface. Affine chart coordinates only; no SCFT identification or catalogue.
-/

namespace OMA.S_mo_449394

theorem main :
  ∀ x y z : ℂ, x*y = z^2 →
    (∃ t : ℂ, z = x*t ∧ y = x*t^2) ∨ (∃ s : ℂ, z = y*s ∧ x = y*s^2) := by
  sorry

end OMA.S_mo_449394
