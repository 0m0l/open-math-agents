import Mathlib

/-!
Source: https://mathoverflow.net/questions/69564
Credit: @Kay0k1

Relative cellular orientations of a polygon triangulated from its center. Radial boundary cancellation forces all oriented triangle coefficients equal; nonzero cycles are exactly nonzero constant weights. No sheaf comparison.
-/

namespace OMA.S_mo_69564

theorem main :
  ∀ (K : Type) [Field K] (n : ℕ) (hn : 3 ≤ n) (w : ℕ → K),
    ((∀ i < n, w i - w ((i+1) % n) = 0) ∧ (∃ i < n, w i ≠ 0)) ↔
    ∃ c : K, c ≠ 0 ∧ ∀ i < n, w i = c := by
  sorry

end OMA.S_mo_69564
