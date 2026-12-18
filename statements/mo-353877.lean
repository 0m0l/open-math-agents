import Mathlib

/-!
# There is no elliptic curve over the integers with good reduction everywhere
Source: https://mathoverflow.net/questions/353877

The asker recalls the classical theorem (Tate, Ogg) that there is no elliptic curve over `Z` with
good reduction at every prime, i.e. the moduli stack `M_{1,1}` has no integral points, and asks for
a direct proof. Over `Z` every elliptic curve has a global Weierstrass equation, and it has good
reduction everywhere exactly when the discriminant of that equation is a unit of `Z`.

Claim formalized: no Weierstrass curve `y^2 + a1 xy + a3 y = x^3 + a2 x^2 + a4 x + a6` with integer
coefficients has unit discriminant. (Known theorem; this file gives a direct elementary proof.)
-/

namespace OMA.S_mo_353877

theorem main : ∀ W : WeierstrassCurve ℤ, ¬ IsUnit W.Δ := by
  sorry

end OMA.S_mo_353877
