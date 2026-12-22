import OMAStatements.S_oeis_a131749

-- Reduction oeis-a131749.R1 of oeis-a131749.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 < n, n ≤ 500); H2 is the open tail n > 500.
-- Search (kit/search/b13.py, gmpy2 + numpy sieve): no counterexample for 1 < n ≤ 3000.
-- H1 is the finite range n ≤ 500; H2 (n > 500) is the open tail.

namespace OMA.R_oeis_a131749_R1

open OMA.S_oeis_a131749

/-- Finite range: the statement for `1 < n` and `n ≤ 500`. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 500 → table n 0 = 0 ∨ table n 0 = 1

/-- Open tail: the statement for every `n > 500`. -/
def H2 : Prop := ∀ n : ℕ, 500 < n → table n 0 = 0 ∨ table n 0 = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a131749.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 500
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a131749_R1
