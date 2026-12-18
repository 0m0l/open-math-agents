import OMAStatements.S_oeis_a236419

-- Reduction oeis-a236419.R1 of oeis-a236419.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (127 < n, n ≤ 600); H2 is the open tail n > 600.
-- Search (kit/search/b73.py, exact phi sieve, gmpy2 BPSW on p(s)+q(s)): a witness k exists for every 128 ≤ n ≤ 1000 (max least k 456).
-- H1 is the finite range n ≤ 600; H2 (n > 600) is the open tail.

namespace OMA.R_oeis_a236419_R1

open OMA.S_oeis_a236419

/-- Finite range: the statement for `127 < n` and `n ≤ 600`. -/
def H1 : Prop := ∀ n : ℕ, 127 < n → n ≤ 600 → ∃ k s : ℕ, 0 < k ∧ k < n ∧ 6 * s = 6 * Nat.totient k + Nat.totient (n - k) + 6 ∧ s.Prime ∧ (pt s + q s).Prime

/-- Open tail: the statement for every `n > 600`. -/
def H2 : Prop := ∀ n : ℕ, 600 < n → ∃ k s : ℕ, 0 < k ∧ k < n ∧ 6 * s = 6 * Nat.totient k + Nat.totient (n - k) + 6 ∧ s.Prime ∧ (pt s + q s).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236419.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 600
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a236419_R1
