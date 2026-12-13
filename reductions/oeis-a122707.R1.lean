import OMAStatements.S_oeis_a122707

-- Reduction oeis-a122707.R1 of oeis-a122707.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (2 < n, n ≤ 16); H2 is the open tail n > 16.
-- Witness search (Math Forge triage, independently re-verified with kit/search/b39.py, sieve to 4·10^7, exact): holds for n ≤ 16.
-- H1 is the finite range n ≤ 16; H2 (n > 16) is the open tail.

namespace OMA.R_oeis_a122707_R1

open OMA.S_oeis_a122707

/-- Finite range: the statement for `2 < n` and `n ≤ 16`. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → n ≤ 16 → ∃ k p : ℕ, p.Prime ∧ blockSum k = 2 ^ n * p

/-- Open tail: the statement for every `n > 16`. -/
def H2 : Prop := ∀ n : ℕ, 16 < n → ∃ k p : ℕ, p.Prime ∧ blockSum k = 2 ^ n * p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a122707.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 16
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a122707_R1
