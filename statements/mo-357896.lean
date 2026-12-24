import Mathlib

/-!
Source: https://mathoverflow.net/questions/357896
Credit: @Kay0k1

Countably many disjoint sheets over a point: the rational degree-zero homology model has no finite spanning set, obstructing ordinary mixed Hodge structures. No singular homology comparison is formalized.
-/

namespace OMA.S_mo_357896

theorem main :
  ∀ s : Finset (ℕ →₀ ℚ), Submodule.span ℚ (↑s : Set (ℕ →₀ ℚ)) ≠ ⊤ := by
  sorry

end OMA.S_mo_357896
