import OMAStatements.S_oeis_a068235

-- Reduction oeis-a068235.R1 of oeis-a068235.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 5); H2 is the open tail n > 5.
-- Witness search (Math Forge triage, independently re-verified with kit/search/b39.py, sieve to 4·10^7, exact): holds for n ≤ 5.
-- H1 is the finite range n ≤ 5; H2 (n > 5) is the open tail.

namespace OMA.R_oeis_a068235_R1

open OMA.S_oeis_a068235

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 5`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 5 → ∃ i : ℕ, ∀ j : ℕ, j < n → Nat.nth Nat.Prime (i + j) % 12 = 11

/-- Open tail: the statement for every `n > 5`. -/
def H2 : Prop := ∀ n : ℕ, 5 < n → ∃ i : ℕ, ∀ j : ℕ, j < n → Nat.nth Nat.Prime (i + j) % 12 = 11

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a068235.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 5
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a068235_R1
