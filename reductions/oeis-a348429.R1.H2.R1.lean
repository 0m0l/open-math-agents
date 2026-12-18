import OMAReductions.R_oeis_a348429_R1

-- Reduction oeis-a348429.R1.H2.R1 of step oeis-a348429.R1.H2
-- Credit: @josephabickel

/-!
# A finite box for Simmons's conjecture on bases not divisible by 10

The assigned step asks that `m^k` is never a base-10 palindrome when `m > 1`,
`k ≥ 5`, and `10` does not divide `m`. This reduction settles the finite box
`2 ≤ m ≤ 25`, `5 ≤ k ≤ 10` by expanding each power and comparing the reverse
of its decimal digits. The complementary region is split into large bases and
small bases with exponents above 10.
-/

namespace OMA.R_oeis_a348429_R1_H2_R1

open OMA.S_oeis_a348429

/-- No palindromic power with base larger than 25 (and not a multiple of 10). -/
def H1 : Prop :=
  ∀ m k : ℕ, 25 < m → 5 ≤ k → ¬ 10 ∣ m → ¬ IsPalindrome (m ^ k)

/-- No palindromic power with `m ≤ 25` not a multiple of 10 and exponent greater than 10. -/
def H2 : Prop :=
  ∀ m k : ℕ, 1 < m → m ≤ 25 → 10 < k → ¬ 10 ∣ m → ¬ IsPalindrome (m ^ k)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
lemma mid_box : ∀ m : ℕ, 2 ≤ m → m ≤ 25 → ∀ k : ℕ, 5 ≤ k → k ≤ 10 →
    ¬ 10 ∣ m → ¬ IsPalindrome (m ^ k) := by
  intro m hm0 hm1 k hk0 hk1 h10
  interval_cases m <;> try { exact (h10 (by decide)) } <;>
    interval_cases k <;> unfold IsPalindrome <;> decide

theorem main : H1 → H2 → OMA.R_oeis_a348429_R1.H2 := by
  intro h1 h2 m k hm hk h10
  rcases le_or_gt m 25 with hm25 | hm25
  · rcases le_or_gt k 10 with hk10 | hk10
    · exact mid_box m (by omega) hm25 k hk hk10 h10
    · exact h2 m k hm hm25 hk10 h10
  · exact h1 m k hm25 hk h10

end OMA.R_oeis_a348429_R1_H2_R1
