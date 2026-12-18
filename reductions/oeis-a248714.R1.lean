import OMAStatements.S_oeis_a248714

-- Reduction oeis-a248714.R1 of oeis-a248714.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 50); H2 is the open tail n > 50.
-- Search (kit/search/b24.py, gmpy2 next_prime/is_prime): a(n) is prime for n ≤ 120.
-- H1 is the finite range n ≤ 50; H2 (n > 50) is the open tail.

namespace OMA.R_oeis_a248714_R1

open OMA.S_oeis_a248714

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 50`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 50 → (a n).Prime

/-- Open tail: the statement for every `n > 50`. -/
def H2 : Prop := ∀ n : ℕ, 50 < n → (a n).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248714.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 50
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a248714_R1
