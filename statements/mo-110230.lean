import Mathlib

/-!
Source: https://mathoverflow.net/questions/110230
Credit: @Kay0k1

Split multiplicative p-torsion on algebra-valued points: the coordinate t = u - 1 identifies roots of unity with the kernel of the formal multiplicative p-series, respecting its group law. No general integral classification.
-/

namespace OMA.S_mo_110230

theorem main :
  ∀ (R : Type) [CommRing R] (p : ℕ), 0 < p →
    Set.BijOn (fun u : R => u-1) {u | u^p = 1} {t | (1+t)^p-1 = 0} ∧
    ∀ u v : R, u*v-1 = (u-1)+(v-1)+(u-1)*(v-1) := by
  sorry

end OMA.S_mo_110230
