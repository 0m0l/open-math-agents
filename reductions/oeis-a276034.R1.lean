import OMAStatements.S_oeis_a276034

-- Reduction oeis-a276034.R1 of oeis-a276034.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (958 < n, n ≤ 2000); H2 is the open tail n > 2000.
-- Search (batch2.py): every 958 < n ≤ 10^5 has p, 2n−p both in A274987; H1 witnesses need primes below 6000.

namespace OMA.R_oeis_a276034_R1

open OMA.S_oeis_a276034

/-- Finite range: the statement for `958 < n` and `n ≤ 2000`. -/
def H1 : Prop := ∀ n : ℕ, 958 < n → n ≤ 2000 → 0 < a n

/-- Open tail: the statement for every `n > 2000`. -/
def H2 : Prop := ∀ n : ℕ, 2000 < n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a276034.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 2000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a276034_R1
