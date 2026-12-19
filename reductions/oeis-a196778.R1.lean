import OMAStatements.S_oeis_a196778

-- Reduction oeis-a196778.R1 of oeis-a196778.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 30); H2 is the open tail n > 30.
-- H1 (n ≤ 30) is a finite witness check (proof file ready: for each n the least prime of the form 4^n ± 4^k ± 1, certified by Lucas/Pratt chains); exact row counts in the agent notes go to n ≤ 250 (min a(n) = 2)

namespace OMA.R_oeis_a196778_R1

open OMA.S_oeis_a196778

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 30`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 30 → ∃ k : ℕ, k < n ∧ ∃ s t : ℤ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ ∃ p : ℕ, p.Prime ∧ (p : ℤ) = 4 ^ n + s * 4 ^ k + t

/-- Open tail: the statement for every `n > 30`. -/
def H2 : Prop := ∀ n : ℕ, 30 < n → ∃ k : ℕ, k < n ∧ ∃ s t : ℤ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ ∃ p : ℕ, p.Prime ∧ (p : ℤ) = 4 ^ n + s * 4 ^ k + t

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a196778.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 30
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a196778_R1
