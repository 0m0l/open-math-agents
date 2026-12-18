import Mathlib

namespace OMA.S_oeis_a062647

def gap (k : ℕ) : ℕ := 81 ^ k - 80 ^ k

/-- For an exponent in A062647, any prime factor of the corresponding
difference is one more than a positive multiple of twice the exponent. -/
theorem main : ∀ k p : ℕ, (gap k).Prime → p.Prime → p ∣ gap k →
    ∃ n : ℕ, 0 < n ∧ p = 2 * n * k + 1 := by
  sorry

end OMA.S_oeis_a062647
