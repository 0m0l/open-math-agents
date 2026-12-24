import Mathlib

/-!
Source: https://mathoverflow.net/questions/47378
Credit: @Kay0k1

Both snake identities in coordinates for finite free modules over any commutative ring (n = 1, point base). No higher categorical claim.
-/

namespace OMA.S_mo_47378

theorem main :
  ∀ (R : Type) [CommRing R] (n : ℕ) (x φ : Fin n → R),
    (∀ j, ∑ i, x i * (if i = j then (1 : R) else 0) = x j) ∧
    (∀ j, ∑ i, (if j = i then (1 : R) else 0) * φ i = φ j) := by
  sorry

end OMA.S_mo_47378
