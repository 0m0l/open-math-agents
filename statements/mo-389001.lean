import Mathlib

/-! # Compact "subsets" in the internal real numbers of a topos

Source: https://mathoverflow.net/questions/389001

Necessary instance of the proposed internal assertion in the topos of sets
(equivalently, sheaves on a point), where Dedekind reals are ordinary reals.
-/
namespace OMA.S_mo_389001

theorem main : ∀ K : Set ℝ, IsCompact K → ∃ r ∈ K, ∀ a ∈ K, r ≤ a := by sorry

end OMA.S_mo_389001
