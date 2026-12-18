import OMAStatements.S_oeis_a159885

-- Reduction oeis-a159885.R1 of oeis-a159885.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 1000); H2 is the open tail n > 1000.
-- H1 (n ≤ 1000) is a finite witness check; local Python finds a witness k for every n ≤ 200000 (max k = 90). The tail is equivalent to Collatz

namespace OMA.R_oeis_a159885_R1

open OMA.S_oeis_a159885

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 1000`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 1000 → ∃ k : ℕ, binWeight (f^[k] (2 * n + 1)) ≤ binWeight n

/-- Open tail: the statement for every `n > 1000`. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → ∃ k : ℕ, binWeight (f^[k] (2 * n + 1)) ≤ binWeight n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a159885.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a159885_R1
