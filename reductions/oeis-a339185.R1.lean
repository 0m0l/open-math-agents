import OMAStatements.S_oeis_a339185

-- Reduction oeis-a339185.R1 of oeis-a339185.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (2 < n, n ≤ 14); H2 is the open tail n > 14.
-- Search (kit/search/b75.py, sympy factorint): witness i for every 3 ≤ n ≤ 14 (max least i 82072); n=15 unresolved for i ≤ 200000
-- H1 is the finite range n ≤ 14; H2 (n > 14) is the open tail.

namespace OMA.R_oeis_a339185_R1

open OMA.S_oeis_a339185

/-- Finite range: the statement for `2 < n` and `n ≤ 14`. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → n ≤ 14 → ∃ i : ℕ, (consecSum i n).primeFactorsList.length = n

/-- Open tail: the statement for every `n > 14`. -/
def H2 : Prop := ∀ n : ℕ, 14 < n → ∃ i : ℕ, (consecSum i n).primeFactorsList.length = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a339185.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 14
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a339185_R1
