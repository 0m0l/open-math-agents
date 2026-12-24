import OMAStatements.S_oeis_a322072

-- Reduction oeis-a322072.R1 of oeis-a322072.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 200); H2 is the open tail n > 200.
-- Independent exact check kit/search/b41.py (Math Forge next_batch2 triage, re-verified): holds for every n ≤ 200.
-- H1 is the finite range n ≤ 200; H2 (n > 200) is the open tail.

namespace OMA.R_oeis_a322072_R1

open OMA.S_oeis_a322072

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 200`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 200 → (IsSquare (a (n + 1) - a n) ↔ n = 1 ∨ n = 5 ∨ n = 6)

/-- Open tail: the statement for every `n > 200`. -/
def H2 : Prop := ∀ n : ℕ, 200 < n → (IsSquare (a (n + 1) - a n) ↔ n = 1 ∨ n = 5 ∨ n = 6)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a322072.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 200
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a322072_R1
