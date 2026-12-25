import Mathlib

/-!
Source: https://mathoverflow.net/questions/334404
Credit: @Kay0k1

Genus one slope criterion: an integer intersection exponent p and longitudinal coefficient q extend to an oriented unimodular torus gluing exactly when coprime. This treats slope data, not arbitrary relator words or a prescribed manifold.
-/

namespace OMA.S_mo_334404

theorem main :
  ∀ p q : ℤ, IsCoprime p q ↔ ∃ r s : ℤ, p*s - q*r = 1 := by
  sorry

end OMA.S_mo_334404
