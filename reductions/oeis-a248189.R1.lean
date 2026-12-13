import OMAStatements.S_oeis_a248189

-- Reduction oeis-a248189.R1 of oeis-a248189.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (0 < n, n ≤ 15); H2 is the open tail n > 15.
-- Search (kit/search/b74.py, sympy divisor_sigma): witness m for every 1 ≤ n ≤ 15 (max least m 868); n=16 unresolved for m < 2e4
-- H1 is the finite range n ≤ 15; H2 (n > 15) is the open tail.

namespace OMA.R_oeis_a248189_R1

open OMA.S_oeis_a248189
open ArithmeticFunction

/-- Finite range: the statement for `0 < n` and `n ≤ 15`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 15 → ∃ m : ℕ, 0 < m ∧ m * n ∣ sigma 1 (m ^ 2 + n ^ 2)

/-- Open tail: the statement for every `n > 15`. -/
def H2 : Prop := ∀ n : ℕ, 15 < n → ∃ m : ℕ, 0 < m ∧ m * n ∣ sigma 1 (m ^ 2 + n ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248189.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 15
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a248189_R1
