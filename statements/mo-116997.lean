import Mathlib

/-!
Source: https://mathoverflow.net/questions/116997
Credit: @Kay0k1

Conditional genus at least two curve case: given the Mumford degree formula and positive Hodge degree, all positive powers have positive degree iff the boundary degree is at most twelve times the Hodge degree. The formula and geometric hypotheses are not derived.
-/

namespace OMA.S_mo_116997

theorem main : ∀ (L D : ℝ) (hL : 0 < L) (d : ℕ → ℝ)
    (formula : ∀ n : ℕ, d (n+1) = L + (n : ℝ)*(n+1)/2*(12*L-D)),
    (∀ n : ℕ, 0 < d (n+1)) ↔ D ≤ 12*L := by
  sorry

end OMA.S_mo_116997
