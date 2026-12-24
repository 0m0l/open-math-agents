import OMAStatements.S_oeis_a271106

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a271106.R1: positivity after 1 and the value-one list of A271106

A271106 counts the quadruples `(x, y, z, w)` with `x, y >= 0` and `z, w > 0` such that
`n = x^6 + 3 y^3 + z^3 + w(w+1)/2`.  The entry states one conjecture in two parts:

* `H1`: the count is positive for every `n > 1`.
* `H2`: the count is `1` only for the 26 listed `n > 1`.

The hypothesis `n > 1` is part of both parts and is carried into each `∀ n`.
-/

namespace OMA.R_oeis_a271106_R1

open OMA.S_oeis_a271106

/-- Step H1. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → 0 < a n

/-- Step H2. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → (a n = 1 →
     n ∈ ({2, 3, 4, 6, 9, 13, 16, 20, 21, 24, 25, 44, 50, 51, 65, 84, 189, 290, 484, 616, 664,
     680, 917, 1501, 1639, 3013} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a271106.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_oeis_a271106_R1
