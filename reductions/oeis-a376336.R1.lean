import OMAStatements.S_oeis_a376336

-- Reduction oeis-a376336.R1 of oeis-a376336.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (0 < n, n ≤ 400); H2 is the open tail n > 400.
-- Numerically checked (PARI/GP ramanujantau, exact) for every 1 ≤ n ≤ 400: some 1 ≤ m ≤ n^2 has n ∣ τ(m) (largest least m = 23563).

namespace OMA.R_oeis_a376336_R1

open OMA.S_oeis_a376336
open Polynomial in

/-- Finite range: the statement for `0 < n` and `n ≤ 400`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 400 → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m

/-- Open tail: the statement for every `n > 400`. -/
def H2 : Prop := ∀ n : ℕ, 400 < n → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a376336.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 400
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a376336_R1
