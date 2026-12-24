import Mathlib

/-!
Source: https://mathoverflow.net/questions/499198
Credit: @Kay0k1

Numerical exclusion for split cotangent bundles with square-zero Chern roots, as on products of curves. With c1 squared equal to twice c2 and a positive top intersection, the proposed equality is impossible. No general ampleness claim.
-/

namespace OMA.S_mo_499198

theorem main :
  ∀ (n : ℕ) (c₁sq c₂ : ℚ), c₁sq = 2 * c₂ → 0 < c₁sq →
    (n : ℚ) * c₁sq < 2 * (n + 1 : ℚ) * c₂ := by
  sorry

end OMA.S_mo_499198
