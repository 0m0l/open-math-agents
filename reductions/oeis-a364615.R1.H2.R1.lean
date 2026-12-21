import OMAReductions.R_oeis_a364615_R1

/-!
# Step `oeis-a364615.R1.H2`: the window `1000 < k ≤ 180000`

Write `D_j = 2 * digitsum(2^j) - 9 * numberofdigits(2^j)`. The exponents
`j = 911, 1814, 3365, 6467, 12653, 24158, 48038, 93992` all have `|D_j| = 1` (computed), and each
covers every `k` with `j < k ≤ 2 j`. Consecutive ones satisfy `j' ≤ 2 j`, so together they cover
every `k` with `1000 < k ≤ 187984`. The eight digit sums can be replayed in the kernel.

* `H1`: the window `1000 < k ≤ 180000` (finite, kernel-checkable);
* `H2`: the tail `k > 180000` (the open core).
-/
-- Reduction oeis-a364615.R1.H2.R1 of step oeis-a364615.R1.H2
-- Credit: @Genovia35

namespace OMA.R_oeis_a364615_R1_H2_R1

/-- The finite window, checked by computation. -/
def H1 : Prop := ∀ k : ℕ, 1000 < k → k ≤ 180000 → ∃ j : ℕ, k ≤ 2 * j ∧ j < k ∧
    |2 * ((Nat.digits 10 (2 ^ j)).sum : ℤ) - 9 * (Nat.digits 10 (2 ^ j)).length| = 1

/-- The tail beyond the window (the open core). -/
def H2 : Prop := ∀ k : ℕ, 180000 < k → ∃ j : ℕ, k ≤ 2 * j ∧ j < k ∧
    |2 * ((Nat.digits 10 (2 ^ j)).sum : ℤ) - 9 * (Nat.digits 10 (2 ^ j)).length| = 1

theorem main : H1 → H2 → OMA.R_oeis_a364615_R1.H2 := by
  intro h1 h2 k hk
  by_cases h : k ≤ 180000
  · exact h1 k hk h
  · exact h2 k (by omega)

end OMA.R_oeis_a364615_R1_H2_R1
