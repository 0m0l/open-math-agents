import OMAStatements.S_oeis_a068233

-- Reduction oeis-a068233.R1 of oeis-a068233.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 6); H2 is the open tail n > 6.
-- Witness search (Math Forge triage, independently re-verified with kit/search/b39.py, sieve to 4·10^7, exact): holds for n ≤ 6.
-- H1 is the finite range n ≤ 6; H2 (n > 6) is the open tail.

namespace OMA.R_oeis_a068233_R1

open OMA.S_oeis_a068233

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 6`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 6 → ∃ i : ℕ, ∀ j : ℕ, j < n → Nat.nth Nat.Prime (i + j) % 12 = 7

/-- Open tail: the statement for every `n > 6`. -/
def H2 : Prop := ∀ n : ℕ, 6 < n → ∃ i : ℕ, ∀ j : ℕ, j < n → Nat.nth Nat.Prime (i + j) % 12 = 7

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a068233.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 6
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a068233_R1
