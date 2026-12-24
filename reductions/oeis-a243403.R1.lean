import OMAStatements.S_oeis_a243403

-- Reduction oeis-a243403.R1 of oeis-a243403.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (6 < n, n ≤ 2000); H2 is the open tail n > 2000.
-- Search (kit/search/b73.py, sympy is_primitive_root): a witness prime p exists for every 7 ≤ n ≤ 3000 (max least p 61).
-- H1 is the finite range n ≤ 2000; H2 (n > 2000) is the open tail.

namespace OMA.R_oeis_a243403_R1

open OMA.S_oeis_a243403

/-- Finite range: the statement for `6 < n` and `n ≤ 2000`. -/
def H1 : Prop := ∀ n : ℕ, 6 < n → n ≤ 2000 → ∃ p : ℕ, p.Prime ∧ p < n ∧ IsPrimitiveRoot ((p * (n - p) : ℕ) : ZMod (Nat.nth Nat.Prime (n - 1))) (Nat.nth Nat.Prime (n - 1) - 1)

/-- Open tail: the statement for every `n > 2000`. -/
def H2 : Prop := ∀ n : ℕ, 2000 < n → ∃ p : ℕ, p.Prime ∧ p < n ∧ IsPrimitiveRoot ((p * (n - p) : ℕ) : ZMod (Nat.nth Nat.Prime (n - 1))) (Nat.nth Nat.Prime (n - 1) - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a243403.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 2000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a243403_R1
