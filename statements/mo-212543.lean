import Mathlib

/-!
Source: https://mathoverflow.net/questions/212543
Credit: @Kay0k1

Object-class recovery criterion: a tensor on enhancements descends uniquely along a surjective homotopy-class map iff indistinguishability is stable under tensoring on the right, assuming symmetry on classes. No coherence or actual stable-category descent asserted.
-/

namespace OMA.S_mo_212543

theorem main :
  ∀ (E T : Type) (h : E → T) (m : E → E → E), Function.Surjective h →
    (∀ x y, h (m x y) = h (m y x)) →
    ((∃! t : T → T → T, ∀ x y, t (h x) (h y) = h (m x y)) ↔
      ∀ x y z, h x = h y → h (m x z) = h (m y z)) := by
  sorry

end OMA.S_mo_212543
