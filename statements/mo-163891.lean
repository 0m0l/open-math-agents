import Mathlib

/-!
Source: https://mathoverflow.net/questions/163891
Credit: @Kay0k1

Finite Plucker model Gr(2,4): the Schubert condition of meeting the first coordinate plane sets p34 to zero. The resulting ideal equals the ideal of p34 and the residual two by two minor, over any commutative ring. No Kac-Moody generalization.
-/

namespace OMA.S_mo_163891

theorem main :
  ∀ (R : Type) [CommRing R] (a b c d e f : R),
    Ideal.span ({a*f - b*e + c*d, f} : Set R) = Ideal.span ({c*d - b*e, f} : Set R) := by
  sorry

end OMA.S_mo_163891
