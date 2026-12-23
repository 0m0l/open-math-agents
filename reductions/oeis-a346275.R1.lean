import OMAStatements.S_oeis_a346275

-- Reduction oeis-a346275.R1 of oeis-a346275.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (4 ≤ n, n ≤ 1000); H2 is the open tail n > 1000.
-- Search (kit/search/b30.py): holds for 4 ≤ n ≤ 3000 (a composite found among i ≤ 3 every time; compositeness is exact).
-- H1 is the finite range n ≤ 1000; H2 (n > 1000) is the open tail.

namespace OMA.R_oeis_a346275_R1

open OMA.S_oeis_a346275

/-- Finite range: the statement for `4 ≤ n` and `n ≤ 1000`. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → n ≤ 1000 → ∃ i : ℕ, i < n ∧ ¬ ((10 ^ n - 1) / 9 + 2 * 10 ^ i).Prime

/-- Open tail: the statement for every `n > 1000`. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → ∃ i : ℕ, i < n ∧ ¬ ((10 ^ n - 1) / 9 + 2 * 10 ^ i).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a346275.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a346275_R1
