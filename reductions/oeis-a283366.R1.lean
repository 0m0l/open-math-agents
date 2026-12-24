import OMAStatements.S_oeis_a283366

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a283366.R1: positivity and the value-one list of A283366

A283366 counts the integer triples `(x, y, z)` with `x^2 + y^2 + 2z^2 = 2n + 1` and `2x + y + z` a
square or a power of two.  The entry states two claims, and `main` is their conjunction:

* `H1`: the count is positive for every `n`.
* `H2`: the count is `1` exactly for the thirteen listed `n`.
-/

namespace OMA.R_oeis_a283366_R1

open OMA.S_oeis_a283366

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  ∀ n : ℕ, a n = 1 ↔ n ∈ ({19, 32, 47, 115, 200, 974, 1271, 2240, 2549, 3185, 4865, 9254, 15881} :
          Finset ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a283366.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a283366_R1
