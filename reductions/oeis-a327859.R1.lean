import OMAStatements.S_oeis_a327859

-- Reduction oeis-a327859.R1 of oeis-a327859.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (0 < n, n ≤ 447); H2 is the open tail n > 447.
-- Independent exact check kit/search/b41.py (Math Forge next_batch2 triage, re-verified): holds for every n ≤ 447.
-- H1 is the finite range n ≤ 447; H2 (n > 447) is the open tail.

namespace OMA.R_oeis_a327859_R1

open OMA.S_oeis_a327859

/-- Finite range: the statement for `0 < n` and `n ≤ 447`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 447 → ¬ Squarefree n → ¬ (a n ∣ n)

/-- Open tail: the statement for every `n > 447`. -/
def H2 : Prop := ∀ n : ℕ, 447 < n → ¬ Squarefree n → ¬ (a n ∣ n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a327859.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 447
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a327859_R1
