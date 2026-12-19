import OMAStatements.S_oeis_a353757

-- Reduction oeis-a353757.R1 of oeis-a353757.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (2 ≤ n, n ≤ 100000); H2 is the open tail n > 100000.
-- Numerically checked (PARI/GP, exact) for every 2 ≤ n ≤ 2·10^6: f(σ(n)) ≠ f(n), so a(n) ≠ 0.

namespace OMA.R_oeis_a353757_R1

open OMA.S_oeis_a353757

/-- Finite range: the statement for `2 ≤ n` and `n ≤ 100000`. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 100000 → a n ≠ 0

/-- Open tail: the statement for every `n > 100000`. -/
def H2 : Prop := ∀ n : ℕ, 100000 < n → a n ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a353757.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 100000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a353757_R1
