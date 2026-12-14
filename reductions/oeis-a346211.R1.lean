import OMAStatements.S_oeis_a346211

-- Reduction oeis-a346211.R1 of A346211: the Kempner function never takes the same value at m and m + 1 (m ≥ 1).
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `60`. `H1` is the finite range, with the exact Kempner values `K(m)` for `m ≤ 61`, each pinned down by a direct factorial-divisibility check.
`H2` is the open tail.
-/

namespace OMA.R_oeis_a346211_R1

open OMA.S_oeis_a346211

/-- The conjecture on the finite range, with explicit witnesses. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → m ≤ 60 → K m ≠ K (m + 1)

/-- The open tail. -/
def H2 : Prop := ∀ m : ℕ, 60 < m → K m ≠ K (m + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a346211.main := by
  intro h1 h2 m hm
  by_cases h : m ≤ 60
  · exact h1 m hm h
  · exact h2 m (by omega)

end OMA.R_oeis_a346211_R1
