import OMAStatements.S_oeis_a134143

-- Reduction oeis-a134143.R1 of oeis-a134143.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (3 ≤ n, n ≤ 2000); H2 is the open tail n > 2000.
-- Search (kit/search/b13.py, gmpy2 + numpy sieve): no counterexample for 3 ≤ n ≤ 20000.
-- H1 is the finite range n ≤ 2000; H2 (n > 2000) is the open tail.

namespace OMA.R_oeis_a134143_R1

open OMA.S_oeis_a134143

/-- Finite range: the statement for `3 ≤ n` and `n ≤ 2000`. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → n ≤ 2000 → 0 < countRepresentations n

/-- Open tail: the statement for every `n > 2000`. -/
def H2 : Prop := ∀ n : ℕ, 2000 < n → 0 < countRepresentations n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a134143.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 2000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a134143_R1
