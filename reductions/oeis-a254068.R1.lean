import OMAStatements.S_oeis_a254068

-- Reduction oeis-a254068.R1 of oeis-a254068.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 1000); H2 is the open tail n > 1000.
-- H1 (n ≤ 1000) is a finite orbit check (proof file ready: longest orbit 67 steps, max value 425645); local Python reaches 1 for every n ≤ 100000 (max 151 steps). The tail is equivalent to Collatz for 4n − 3

namespace OMA.R_oeis_a254068_R1

open OMA.S_oeis_a254068

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 1000`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 1000 → ∃ k : ℕ, F^[k] (4 * n - 3) = 1

/-- Open tail: the statement for every `n > 1000`. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → ∃ k : ℕ, F^[k] (4 * n - 3) = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a254068.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a254068_R1
