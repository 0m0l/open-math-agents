import Mathlib

/-!
# When is there a path between two minimal prime ideals?

Source: https://mathoverflow.net/questions/369407
Credit: @marcusbuffett
-/

namespace OMA.S_mo_369407

open scoped BigOperators

open Set

/-- The closed sets record, separately for each ring element, the parameters
at which that element belongs to the prime. The conditions on these sets use
only the ring operations and membership in the two endpoint ideals. -/
theorem main :
    ∀ (R : Type) [CommRing R] (p q : PrimeSpectrum R), IsMin p → IsMin q →
      (Joined p q ↔
        ∃ Z : R → Set unitInterval,
          (∀ r, IsClosed (Z r)) ∧ Z 0 = univ ∧ Z 1 = ∅ ∧
          (∀ r s, Z (r * s) = Z r ∪ Z s) ∧
          (∀ r s, Z r ∩ Z s ⊆ Z (r + s)) ∧
          (∀ r, 0 ∈ Z r ↔ r ∈ p.asIdeal) ∧
          (∀ r, 1 ∈ Z r ↔ r ∈ q.asIdeal)) := by
  sorry

end OMA.S_mo_369407
