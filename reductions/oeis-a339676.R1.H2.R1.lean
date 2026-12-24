import OMAReductions.R_oeis_a339676_R1

-- Reduction oeis-a339676.R1.H2.R1 of step oeis-a339676.R1.H2
-- Credit: @josephabickel

/-!
# A larger finite box for Simmons's palindromic-power conjecture

The assigned step asks that `n^k` is never a base-10 palindrome when `n > 1`,
`k ≥ 5`, and either `n > 25` or `k > 10`. This reduction settles two further
finite boxes by expanding each power and comparing the reverse of its decimal
digits: `26 ≤ n ≤ 40` with `5 ≤ k ≤ 10`, and `2 ≤ n ≤ 25` with `11 ≤ k ≤ 12`.
The complementary region is split into large bases, mid-range bases with
exponents above 10, and small bases with exponents above 12.
-/

namespace OMA.R_oeis_a339676_R1_H2_R1

open OMA.S_oeis_a339676

/-- No palindromic power with base larger than 40. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 < n → 5 ≤ k → 40 < n → ¬ IsPalindrome (n ^ k)

/-- No palindromic power with `25 < n ≤ 40` and exponent greater than 10. -/
def H2 : Prop :=
  ∀ n k : ℕ, 25 < n → n ≤ 40 → 10 < k → ¬ IsPalindrome (n ^ k)

/-- No palindromic power with `n ≤ 25` and exponent greater than 12. -/
def H3 : Prop :=
  ∀ n k : ℕ, 1 < n → n ≤ 25 → 12 < k → ¬ IsPalindrome (n ^ k)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
lemma mid_bases : ∀ n : ℕ, 25 < n → n ≤ 40 → ∀ k : ℕ, 5 ≤ k → k ≤ 10 →
    ¬ IsPalindrome (n ^ k) := by
  intro n hn0 hn1 k hk0 hk1
  interval_cases n <;> interval_cases k <;> unfold IsPalindrome <;> decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
lemma mid_exponents : ∀ n : ℕ, 2 ≤ n → n ≤ 25 → ∀ k : ℕ, 11 ≤ k → k ≤ 12 →
    ¬ IsPalindrome (n ^ k) := by
  intro n hn0 hn1 k hk0 hk1
  interval_cases n <;> interval_cases k <;> unfold IsPalindrome <;> decide

theorem main : H1 → H2 → H3 → OMA.R_oeis_a339676_R1.H2 := by
  intro h1 h2 h3 n k hn hk hrest
  rcases le_or_gt n 40 with hn40 | hn40
  · rcases le_or_gt n 25 with hn25 | hn25
    · have hk10 : 10 < k := by
        rcases hrest with h | h
        · omega
        · exact h
      rcases le_or_gt k 12 with hk12 | hk12
      · exact mid_exponents n (by omega) hn25 k (by omega) hk12
      · exact h3 n k hn hn25 hk12
    · rcases le_or_gt k 10 with hk10 | hk10
      · exact mid_bases n hn25 hn40 k hk hk10
      · exact h2 n k hn25 hn40 hk10
  · exact h1 n k hn hk hn40

end OMA.R_oeis_a339676_R1_H2_R1
