import OMAStatements.S_oeis_a305502

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a305502.R1: positivity after 1 and the value-one list of A305502

A305502 counts the `x` with `0 < x <= n - x` and `x^3 + n(n-x)^2` prime.  The entry states two
claims, and `main` is their conjunction:

* `H1`: the count is positive for every `n > 1`.
* `H2`: the count is `1` exactly for the sixteen listed `n`.
-/

namespace OMA.R_oeis_a305502_R1

open OMA.S_oeis_a305502

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 < n → 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, a n = 1 ↔
        n ∈ ({2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 16, 20, 22, 28, 42, 50} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a305502.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a305502_R1
