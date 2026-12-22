import OMAStatements.S_oeis_a248626

-- Reduction oeis-a248626.R1 of oeis-a248626.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 71); H2 is the open tail n > 71.
-- Search (kit/search/b74.py, exact sieve, pow mod): witness m for every 1 ≤ n ≤ 71 (max least m 52731); n=72 unresolved for m < 2e5
-- H1 is the finite range n ≤ 71; H2 (n > 71) is the open tail.

namespace OMA.R_oeis_a248626_R1

open OMA.S_oeis_a248626

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 71`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 71 → ∃ m : ℕ, 1 ≤ m ∧ nthPrime (m + n) ∣ (2 ^ m - 1)

/-- Open tail: the statement for every `n > 71`. -/
def H2 : Prop := ∀ n : ℕ, 71 < n → ∃ m : ℕ, 1 ≤ m ∧ nthPrime (m + n) ∣ (2 ^ m - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248626.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 71
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a248626_R1
