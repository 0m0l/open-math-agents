import OMAStatements.S_oeis_a253257

-- Reduction oeis-a253257.R1 of oeis-a253257.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 85); H2 is the open tail n > 85.
-- Search (kit/search/b74.py, exact sieve to 3e8): witness k for every 1 ≤ n ≤ 85 (max least k 151922); n=86 unresolved within the sieve
-- H1 is the finite range n ≤ 85; H2 (n > 85) is the open tail.

namespace OMA.R_oeis_a253257_R1

open OMA.S_oeis_a253257

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 85`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 85 → ∃ k : ℕ, 1 ≤ k ∧ ∃ p : ℕ, p.Prime ∧ Nat.nth Nat.Prime (k * n - 1) = p ^ 2 - 2

/-- Open tail: the statement for every `n > 85`. -/
def H2 : Prop := ∀ n : ℕ, 85 < n → ∃ k : ℕ, 1 ≤ k ∧ ∃ p : ℕ, p.Prime ∧ Nat.nth Nat.Prime (k * n - 1) = p ^ 2 - 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a253257.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 85
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a253257_R1
