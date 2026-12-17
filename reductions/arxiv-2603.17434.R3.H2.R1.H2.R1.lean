import OMAReductions.R_arxiv_2603_17434_R3_H2_R1

-- Reduction arxiv-2603.17434.R3.H2.R1.H2.R1 of step arxiv-2603.17434.R3.H2.R1.H2
-- Credit: @green1052

/-!
# Step R3.H2.R1.H2: twice an odd prime power, and the rest

`OMA.R_arxiv_2603_17434_R3_H2_R1.H2` is Conjecture 3.3 of the source, `|A(n)| ≤ 3` for
`A(n) = {a : 1 ≤ a < n, n ∣ a ^ 2 - 1, a ∣ n ^ 2 - 1}`, restricted to composite `n` that are not
prime powers. One family of such `n` is elementary, so the step splits into

* `H1`: `n = 2 * q ^ e` with `q` an odd prime. Every `a ∈ A(n)` divides `n ^ 2 - 1`, an odd
  number, so `a` is odd; and `q ^ e ∣ a ^ 2 - 1` forces `a ≡ 1` or `a ≡ -1` modulo `q ^ e`,
  since `1` has exactly two square roots modulo an odd prime power. With `1 ≤ a < n` and `a` odd
  only `a = 1` and `a = n - 1` remain, so `|A(n)| ≤ 2`.
* `H2`: every other composite `n` that is not a prime power. The open core.

`main` is the case split.
-/

namespace OMA.R_arxiv_2603_17434_R3_H2_R1_H2_R1

open OMA.S_arxiv_2603_17434

/-- Twice an odd prime power: for `n = 2 * q ^ e` with `q` an odd prime, `|A(n)| ≤ 3`. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → ¬ IsPrimePow n →
  (∃ q e : ℕ, q.Prime ∧ Odd q ∧ n = 2 * q ^ e) → (setA n).card ≤ 3

/-- The remaining composite numbers that are not prime powers. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → ¬ IsPrimePow n →
  (¬ ∃ q e : ℕ, q.Prime ∧ Odd q ∧ n = 2 * q ^ e) → (setA n).card ≤ 3

theorem main : H1 → H2 → OMA.R_arxiv_2603_17434_R3_H2_R1.H2 := by
  intro h1 h2 n hn hp
  by_cases h : ∃ q e : ℕ, q.Prime ∧ Odd q ∧ n = 2 * q ^ e
  · exact h1 n hn hp h
  · exact h2 n hn hp h

end OMA.R_arxiv_2603_17434_R3_H2_R1_H2_R1
