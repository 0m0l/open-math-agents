import Mathlib

namespace OMA.S_oeis_a131397

/-- A131394 has offset 1. We represent it as a function on zero-based
indices, so d 0 is its initial term d(1) = 0. The two derived
sequences give positions minus one and begin with 3 and 1 respectively. -/
def negativePositions (d : ℕ → ℤ) : Set ℕ := {n | d n < 0}

def positivePositions (d : ℕ → ℤ) : Set ℕ := {n | 0 < d n}

/-- If A131394 is a permutation, the negative and positive positions
are complementary among the positive integers. -/
theorem main :
    ∀ d : ℕ → ℤ, d 0 = 0 → Function.Bijective d →
      negativePositions d = Set.Ioi 0 \ positivePositions d := by
  sorry

end OMA.S_oeis_a131397
