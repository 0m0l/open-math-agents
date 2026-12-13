import OMAStatements.S_oeis_a247893

-- Reduction oeis-a247893.R1 of oeis-a247893.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 16); H2 is the open tail n > 16.
-- Search (kit/search/b74.py, exact sieve to 3e8): witness k for every 1 ≤ n ≤ 16 (max least k 1617181); n=17 needs prime(k) > 17k, beyond the sieve
-- H1 is the finite range n ≤ 16; H2 (n > 16) is the open tail.

namespace OMA.R_oeis_a247893_R1

open OMA.S_oeis_a247893

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 16`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 16 → ∃ k m : ℕ, 1 ≤ k ∧ nthPrime k = k * n + m ^ 2

/-- Open tail: the statement for every `n > 16`. -/
def H2 : Prop := ∀ n : ℕ, 16 < n → ∃ k m : ℕ, 1 ≤ k ∧ nthPrime k = k * n + m ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a247893.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 16
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a247893_R1
