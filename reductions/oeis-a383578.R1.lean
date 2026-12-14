import OMAStatements.S_oeis_a383578

-- Reduction oeis-a383578.R1 of oeis-a383578.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 200); H2 is the open tail n > 200.
-- Numerically checked (PARI/GP, (p-1)! mod p^3 exactly) for every 1 ≤ n ≤ 2500 (p ≤ 22307); primes q < p cannot divide (p-1)!+1, and v_p = 2 exactly at p = 5, 13, 563.

namespace OMA.R_oeis_a383578_R1

open OMA.S_oeis_a383578

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 200`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 200 → smooth (pr n) ((pr n - 1).factorial + 1) = if n = 3 ∨ n = 6 ∨ n = 103 then pr n ^ 2 else pr n

/-- Open tail: the statement for every `n > 200`. -/
def H2 : Prop := ∀ n : ℕ, 200 < n → smooth (pr n) ((pr n - 1).factorial + 1) = if n = 3 ∨ n = 6 ∨ n = 103 then pr n ^ 2 else pr n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a383578.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 200
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a383578_R1
