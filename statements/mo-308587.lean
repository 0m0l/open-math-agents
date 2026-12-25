import Mathlib

/-!
Source: https://mathoverflow.net/questions/308587
Credit: @Kay0k1

Necessary quantitative record inequality at the first Robin failure: for each earlier eligible m, the abundancy gain exceeds the threshold times the difference of iterated logs. Uses the actual sum of divisors and an arbitrary threshold (including exp gamma). Does not relate the index to a zeta zero.
-/

namespace OMA.S_mo_308587

theorem main :
  ∀ (n : ℕ) (A : ℝ),
    let S := fun k : ℕ => (∑ d ∈ k.divisors, (d : ℝ)) / k
    let L := fun k : ℕ => Real.log (Real.log k)
    (∀ k, 5040 < k → k < n → S k < A * L k) →
    A * L n ≤ S n → ∀ m, 5040 < m → m < n →
    A * (L n - L m) < S n - S m ∧ S m < S n := by
  sorry

end OMA.S_mo_308587
