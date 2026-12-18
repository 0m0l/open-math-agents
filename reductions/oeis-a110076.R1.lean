import OMAStatements.S_oeis_a110076

-- Reduction oeis-a110076.R1 of A110076: for every n > 3 some m has sigma(m) = 10^n (a(n) > 0).
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `5`. `H1` is the finite range, with witnesses `sigma(9481) = sigma(19 * 499) = 10^4` and `sigma(99301) = sigma(199 * 499) = 10^5`.
`H2` is the open tail.
-/

namespace OMA.R_oeis_a110076_R1

open OMA.S_oeis_a110076

/-- The conjecture on the finite range, with explicit witnesses. -/
def H1 : Prop := ∀ n : ℕ, 3 < n → n ≤ 5 → 0 < a n

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 5 < n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a110076.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 5
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a110076_R1
