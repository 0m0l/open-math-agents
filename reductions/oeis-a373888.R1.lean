import OMAStatements.S_oeis_a373888

-- Reduction oeis-a373888.R1 of oeis-a373888.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (13 ≤ n, n ≤ 9592); H2 is the open tail n > 9592.
-- Independent exact check kit/search/b41.py (Math Forge next_batch2 triage, re-verified): holds for every n ≤ 9592.
-- H1 is the finite range n ≤ 9592; H2 (n > 9592) is the open tail.

namespace OMA.R_oeis_a373888_R1

open OMA.S_oeis_a373888

/-- Finite range: the statement for `13 ≤ n` and `n ≤ 9592`. -/
def H1 : Prop := ∀ n : ℕ, 13 ≤ n → n ≤ 9592 → 3 ≤ a n

/-- Open tail: the statement for every `n > 9592`. -/
def H2 : Prop := ∀ n : ℕ, 9592 < n → 3 ≤ a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373888.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 9592
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a373888_R1
