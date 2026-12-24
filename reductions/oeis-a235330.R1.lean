import OMAStatements.S_oeis_a235330

-- Reduction oeis-a235330.R1 of oeis-a235330.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (2480 ≤ n, n ≤ 2600); H2 is the open tail n > 2600.
-- Search (batch3.py): every 2480 ≤ n ≤ 30000 has a witness pair; H1 needs prime(p) for p < 5200 (primes below about 5·10^4).

namespace OMA.R_oeis_a235330_R1

open OMA.S_oeis_a235330

/-- Finite range: the statement for `2480 ≤ n` and `n ≤ 2600`. -/
def H1 : Prop := ∀ n : ℕ, 2480 ≤ n → n ≤ 2600 → 0 < a n

/-- Open tail: the statement for every `n > 2600`. -/
def H2 : Prop := ∀ n : ℕ, 2600 < n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235330.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 2600
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a235330_R1
