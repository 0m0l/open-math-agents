import OMAStatements.S_oeis_a329254

-- Reduction oeis-a329254.R1 of oeis-a329254.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (2 ≤ n, n ≤ 1000); H2 is the open tail n > 1000.
-- Search (kit/search/b29.py): holds for 2 ≤ n ≤ 3000 (exact digits).
-- H1 is the finite range n ≤ 1000; H2 (n > 1000) is the open tail.

namespace OMA.R_oeis_a329254_R1

open OMA.S_oeis_a329254

/-- Finite range: the statement for `2 ≤ n` and `n ≤ 1000`. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 1000 → ∃ k : ℕ, n ≤ k ∧ k < n ^ 3 ∧ IsPalindromeIn 10 k ∧ IsPalindromeIn n k

/-- Open tail: the statement for every `n > 1000`. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → ∃ k : ℕ, n ≤ k ∧ k < n ^ 3 ∧ IsPalindromeIn 10 k ∧ IsPalindromeIn n k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329254.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a329254_R1
