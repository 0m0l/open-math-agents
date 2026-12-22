import OMAStatements.S_oeis_a236541

-- Reduction oeis-a236541.R1 of oeis-a236541.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (31 < n, n ≤ 3000); H2 is the open tail n > 3000.
-- Search (kit/search/b8.py, exact sieve + gmpy2): no counterexample for 31 < n ≤ 2·10^5.
-- H1 is the finite range n ≤ 3000; H2 (n > 3000) is the open tail.

namespace OMA.R_oeis_a236541_R1

open OMA.S_oeis_a236541

/-- Finite range: the statement for `31 < n` and `n ≤ 3000`. -/
def H1 : Prop := ∀ n : ℕ, 31 < n → n ≤ 3000 → ∃ k m : ℕ, 0 < k ∧ k ≤ m ∧ k + m = 2 * n ∧ (prime k + m).Prime ∧ (k + prime m).Prime

/-- Open tail: the statement for every `n > 3000`. -/
def H2 : Prop := ∀ n : ℕ, 3000 < n → ∃ k m : ℕ, 0 < k ∧ k ≤ m ∧ k + m = 2 * n ∧ (prime k + m).Prime ∧ (k + prime m).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236541.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 3000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a236541_R1
