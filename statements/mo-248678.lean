import Mathlib

/-!
Source: https://mathoverflow.net/questions/248678
Credit: @Kay0k1

Constant field tower numerical splitting criterion: for unbounded constant extension degrees, the gcd formula for the number of places above a degree d place rules out complete splitting at every level. Assumes the standard place count formula; no infinite inertia case.
-/

namespace OMA.S_mo_248678

theorem main :
  ∀ (m count : ℕ → ℕ) (d : ℕ), (∀ B, ∃ n, B < m n) →
    (∀ n, count n = Nat.gcd d (m n)) → 0 < d →
    ∃ n, ∀ e : ℕ, 0 < e → e ≤ d → Nat.gcd e (m n) < m n ∧ count n < m n := by
  sorry

end OMA.S_mo_248678
