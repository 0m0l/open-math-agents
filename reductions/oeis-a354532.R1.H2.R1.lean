import OMAReductions.R_oeis_a354532_R1

/-!
# Reduction oeis-a354532.R1.H2.R1: the seed `k = 5` vs the tail

The parent says that if `k` is an odd multiple of 5 and `2^(k+1)+29` is `31`-smooth,
then `k = 5`. That family splits into the finite range `k < 15` (just the seed
`k = 5`) and the infinite tail `k ≥ 15`.
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a354532_R1_H2_R1

open OMA.S_oeis_a354532

/-- The smoothness implication on odd multiples of 5 below 15. -/
def H1 : Prop :=
  ∀ k : ℕ, Odd k → 5 ∣ k → k < 15 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ (k + 1) + 29 → q ≤ 31) → k = 5

/-- The smoothness implication on odd multiples of 5 that are at least 15. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → 5 ∣ k → 15 ≤ k →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ (k + 1) + 29 → q ≤ 31) → k = 5

theorem main : H1 → H2 → OMA.R_oeis_a354532_R1.H2 := by
  intro hsmall htail k hodd h5 hs
  by_cases h : k < 15
  · exact hsmall k hodd h5 h hs
  · exact htail k hodd h5 (by omega) hs

end OMA.R_oeis_a354532_R1_H2_R1
