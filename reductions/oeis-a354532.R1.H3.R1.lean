import OMAReductions.R_oeis_a354532_R1

/-!
# Reduction oeis-a354532.R1.H3.R1: bounded odd exponents vs the tail

The parent is the A354532 conjecture for odd `k` divisible by neither 3 nor 5
(and not equal to 1): such a term is prime. That family splits into the bounded
range `k < 50` and the infinite tail `k ≥ 50`.
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a354532_R1_H3_R1

open OMA.S_oeis_a354532

/-- The conjecture for odd `k` not divisible by 3 or 5, in the range `1 < k < 50`. -/
def H1 : Prop :=
  ∀ k : ℕ, Odd k → ¬ 3 ∣ k → ¬ 5 ∣ k → k ≠ 1 → k < 50 → A354532 k → k.Prime

/-- The conjecture for odd `k` not divisible by 3 or 5, with `k ≥ 50`. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → ¬ 3 ∣ k → ¬ 5 ∣ k → k ≠ 1 → 50 ≤ k → A354532 k → k.Prime

theorem main : H1 → H2 → OMA.R_oeis_a354532_R1.H3 := by
  intro hsmall htail k hodd h3 h5 hk1 hA
  by_cases h : k < 50
  · exact hsmall k hodd h3 h5 hk1 h hA
  · exact htail k hodd h3 h5 hk1 (by omega) hA

end OMA.R_oeis_a354532_R1_H3_R1
