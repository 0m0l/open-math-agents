import OMAStatements.S_oeis_a250201

-- Reduction oeis-a250201.R1 of oeis-a250201.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (2 ≤ n, n ≤ 100); H2 is the open tail n > 100.
-- Search (kit/search/b25.gp, PARI/GP ispseudoprime): a witness b ≤ 368 exists for 2 ≤ n ≤ 300.
-- H1 is the finite range n ≤ 100; H2 (n > 100) is the open tail.

namespace OMA.R_oeis_a250201_R1

open OMA.S_oeis_a250201

/-- Finite range: the statement for `2 ≤ n` and `n ≤ 100`. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 100 → ∃ b : ℕ, 2 ≤ b ∧ Prime (homCyclotomic n b (b - 1 : ℕ))

/-- Open tail: the statement for every `n > 100`. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → ∃ b : ℕ, 2 ≤ b ∧ Prime (homCyclotomic n b (b - 1 : ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a250201.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 100
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a250201_R1
