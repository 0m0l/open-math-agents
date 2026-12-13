import OMAReductions.R_oeis_a131617_R1_H2_R2

/-!
# Size split of the first million exponents

The parent step checks the digit 5 in `3 ^ k % 10 ^ 146` for the million exponents
`10 ^ 9 < k ≤ 10 ^ 9 + 10 ^ 6`. A single kernel certificate for all of them is too slow for one
file, so the range is cut in two halves of half a million exponents.
-/

namespace OMA.R_oeis_a131617_R1_H2_R2_H1_R1

/-- The lower half of the exponents. -/
def H1 : Prop :=
  ∀ k : ℕ, 10 ^ 9 < k → k ≤ 10 ^ 9 + 500000 →
    5 ∈ Nat.digits 10 (3 ^ k % 10 ^ 146)

/-- The upper half of the exponents. -/
def H2 : Prop :=
  ∀ k : ℕ, 10 ^ 9 + 500000 < k → k ≤ 10 ^ 9 + 10 ^ 6 →
    5 ∈ Nat.digits 10 (3 ^ k % 10 ^ 146)

theorem main : H1 → H2 → OMA.R_oeis_a131617_R1_H2_R2.H1 := by
  intro h1 h2 k hk1 hk2
  by_cases h : k ≤ 10 ^ 9 + 500000
  · exact h1 k hk1 h
  · exact h2 k (by omega) hk2

end OMA.R_oeis_a131617_R1_H2_R2_H1_R1
