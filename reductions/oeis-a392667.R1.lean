import OMAStatements.S_oeis_a392667

-- Reduction oeis-a392667.R1 of oeis-a392667.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 100); H2 is the open tail n > 100.
-- H1 (n ≤ 100) is a finite check: local PARI/GP computes a(n) (least m separating tau(k)(tau(k)-1), k ≤ n) for every n ≤ 400 and finds it prime exactly when n ≠ 1, 37 (largest a(n) for n ≤ 400 is 23873)

namespace OMA.R_oeis_a392667_R1

open OMA.S_oeis_a392667
open Polynomial

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 100`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 100 → n ≠ 1 → n ≠ 37 → ∃ m : ℕ, IsLeast {d : ℕ | Separates n d} m ∧ m.Prime

/-- Open tail: the statement for every `n > 100`. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → n ≠ 1 → n ≠ 37 → ∃ m : ℕ, IsLeast {d : ℕ | Separates n d} m ∧ m.Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a392667.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 100
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a392667_R1
