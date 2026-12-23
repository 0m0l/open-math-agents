import OMAStatements.S_oeis_a293011

-- Reduction oeis-a293011.R1 of oeis-a293011.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 200); H2 is the open tail n > 200.
-- Witness search kit/search/b40.py (exact): smallest witnesses for n ≤ 16 by brute force; for 17 ≤ n ≤ 205 witnesses k with binary weight 1–3 (bits < 260/120), digit sums checked exactly. Holds for n ≤ 205.
-- H1 is the finite range n ≤ 200; H2 (n > 200) is the open tail.

namespace OMA.R_oeis_a293011_R1

open OMA.S_oeis_a293011

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 200`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 200 → ∃ k : ℕ, 0 < k ∧ (Nat.digits 10 k).sum = n * (Nat.digits 2 k).sum

/-- Open tail: the statement for every `n > 200`. -/
def H2 : Prop := ∀ n : ℕ, 200 < n → ∃ k : ℕ, 0 < k ∧ (Nat.digits 10 k).sum = n * (Nat.digits 2 k).sum

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a293011.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 200
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a293011_R1
