import OMAStatements.S_oeis_a326042

-- Reduction oeis-a326042.R1 of oeis-a326042.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 5000); H2 is the open tail n > 5000.
-- Independent exact check kit/search/b41.py (Math Forge next_batch2 triage, re-verified): holds for every n ≤ 5000.
-- H1 is the finite range n ≤ 5000; H2 (n > 5000) is the open tail.

namespace OMA.R_oeis_a326042_R1

open OMA.S_oeis_a326042

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 5000`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 5000 → a n = n → n = 1

/-- Open tail: the statement for every `n > 5000`. -/
def H2 : Prop := ∀ n : ℕ, 5000 < n → a n = n → n = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a326042.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 5000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a326042_R1
