import OMAStatements.S_oeis_a257926

-- Reduction oeis-a257926.R1 of oeis-a257926.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 86); H2 is the open tail n > 86.
-- Search (kit/search/b74.py, exact sieve to 3e8): witness (k,i,j) for every 1 ≤ n ≤ 86 (max j 795); n=87 unresolved within the sieve
-- H1 is the finite range n ≤ 86; H2 (n > 86) is the open tail.

namespace OMA.R_oeis_a257926_R1

open OMA.S_oeis_a257926

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 86`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 86 → ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k * n) + 2 = prime (i * n) * prime (j * n)

/-- Open tail: the statement for every `n > 86`. -/
def H2 : Prop := ∀ n : ℕ, 86 < n → ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k * n) + 2 = prime (i * n) * prime (j * n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257926.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 86
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a257926_R1
