import Mathlib

/-!
Source: https://mathoverflow.net/questions/481181
Credit: @Kay0k1

Necessary first-order condition for a flat associative deformation of a commutative coordinate algebra: the antisymmetric first coefficient is a biderivation. Only the Leibniz identity in the second argument is stated; no Hopf reconstruction.
-/

namespace OMA.S_mo_481181

theorem main :
  ∀ (R : Type) [CommRing R] (B : R → R → R),
    (∀ x y z, B (x*y) z + B x y*z = B x (y*z) + x*B y z) →
    ∀ x y z, B x (y*z) - B (y*z) x =
      y*(B x z - B z x) + (B x y - B y x)*z := by
  sorry

end OMA.S_mo_481181
