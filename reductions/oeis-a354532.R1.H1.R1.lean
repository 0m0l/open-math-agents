import OMAReductions.R_oeis_a354532_R1

/-!
# Reduction oeis-a354532.R1.H1.R1: small odd multiples of 3 vs the tail

The parent says that if `k` is an odd multiple of 3 and `2^(k+1)+5` is `7`-smooth,
then `k = 3` or `k = 9`. That family splits into the finite range `k < 15`
(just the two seeds `k = 3` and `k = 9`) and the infinite tail `k ≥ 15`.
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a354532_R1_H1_R1

open OMA.S_oeis_a354532

/-- The smoothness implication on odd multiples of 3 below 15. -/
def H1 : Prop :=
  ∀ k : ℕ, Odd k → 3 ∣ k → k < 15 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ (k + 1) + 5 → q ≤ 7) → k = 3 ∨ k = 9

/-- The smoothness implication on odd multiples of 3 that are at least 15. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → 3 ∣ k → 15 ≤ k →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ (k + 1) + 5 → q ≤ 7) → k = 3 ∨ k = 9

theorem main : H1 → H2 → OMA.R_oeis_a354532_R1.H1 := by
  intro hsmall htail k hodd h3 hs
  by_cases h : k < 15
  · exact hsmall k hodd h3 h hs
  · exact htail k hodd h3 (by omega) hs

end OMA.R_oeis_a354532_R1_H1_R1
