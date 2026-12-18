import OMAStatements.S_oeis_a282585

-- Reduction oeis-a282585.R1 of oeis-a282585.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (3 < n, n ≤ 2000); H2 is the open tail n > 2000.
-- Witness search (Math Forge triage, independently re-verified with kit/search/b38.py, exact integers): holds for 4 ≤ n ≤ 2000.
-- H1 is the finite range n ≤ 2000; H2 (n > 2000) is the open tail.

namespace OMA.R_oeis_a282585_R1

open OMA.S_oeis_a282585

/-- Finite range: the statement for `3 < n` and `n ≤ 2000`. -/
def H1 : Prop := ∀ n : ℕ, 3 < n → n ≤ 2000 → ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧ IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n

/-- Open tail: the statement for every `n > 2000`. -/
def H2 : Prop := ∀ n : ℕ, 2000 < n → ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧ IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282585.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 2000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a282585_R1
