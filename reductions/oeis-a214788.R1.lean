import OMAStatements.S_oeis_a214788

-- Reduction oeis-a214788.R1 of oeis-a214788.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 1000); H2 is the open tail n > 1000.
-- Search (kit/search/b17.py, gmpy2/numpy): no counterexample for n ≤ 3000.
-- H1 is the finite range n ≤ 1000; H2 (n > 1000) is the open tail.

namespace OMA.R_oeis_a214788_R1

open OMA.S_oeis_a214788

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 1000`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 1000 → (n : ℤ) - 3 = (b n : ℤ) → n = 8 ∨ n.Prime

/-- Open tail: the statement for every `n > 1000`. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → (n : ℤ) - 3 = (b n : ℤ) → n = 8 ∨ n.Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214788.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a214788_R1
