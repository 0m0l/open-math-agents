import OMAStatements.S_oeis_a103785

-- Reduction oeis-a103785.R1 of oeis-a103785.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 20); H2 is the open tail n > 20.
-- Search (kit/search/b72.py, gmpy2 BPSW): witness k exists for every 1 ≤ n ≤ 22 (max least k 14).
-- H1 is the finite range n ≤ 20; H2 (n > 20) is the open tail.

namespace OMA.R_oeis_a103785_R1

open OMA.S_oeis_a103785

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 20`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 20 → ∃ k : ℕ, k < 2 ^ n ∧ (a019565 (2 ^ n - 1 - k) + a019565 k).Prime

/-- Open tail: the statement for every `n > 20`. -/
def H2 : Prop := ∀ n : ℕ, 20 < n → ∃ k : ℕ, k < 2 ^ n ∧ (a019565 (2 ^ n - 1 - k) + a019565 k).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a103785.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 20
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a103785_R1
