import OMAStatements.S_oeis_a399052

-- Reduction oeis-a399052.R1 of oeis-a399052.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 40); H2 is the open tail n > 40.
-- Numerically checked (PARI/GP, proven primality via isprime) for every 1 ≤ n ≤ 200: some even 0 < c < prime(n)^2 has prime(n)#/2 + c prime (largest least c = 6988).

namespace OMA.R_oeis_a399052_R1

open OMA.S_oeis_a399052

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 40`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 40 → ∃ c, Admissible n c ∧ c < prime n ^ 2

/-- Open tail: the statement for every `n > 40`. -/
def H2 : Prop := ∀ n : ℕ, 40 < n → ∃ c, Admissible n c ∧ c < prime n ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399052.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 40
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a399052_R1
