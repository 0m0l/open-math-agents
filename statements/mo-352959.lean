import Mathlib

/-!
Source: https://mathoverflow.net/questions/352959
Credit: @Kay0k1

Conditional braid classification: whenever the sharp Bennequin value is minus Euler characteristic of a band surface with b bands and n strands, maximality among signed b-band representatives is equivalent to all bands being positive. No transverse isotopy uniqueness asserted.
-/

namespace OMA.S_mo_352959

theorem main :
  ∀ n a b χ : ℤ, χ = n - (a+b) → 0 ≤ b →
    a-b-n ≤ -χ ∧ (a-b-n = -χ ↔ b = 0) ∧ (0 < b → a-b-n ≤ -χ-2) := by
  sorry

end OMA.S_mo_352959
