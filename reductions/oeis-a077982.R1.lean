import OMAStatements.S_oeis_a077982

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a077982.R1: the minimum divisor sum over partitions: the even and the odd bound

A077982 is the minimum over the partitions `P` of `n` of `sum_{k in P} d(k)`, where `d` is the
divisor-counting function.  The entry states the two halves of the consequence of Goldbach's
conjecture as a conjecture, and `main` is their conjunction:

* `H1`: for even `n`, the minimum is at most `4`.
* `H2`: for odd `n`, the minimum is at most `5`.

The two parity classes are disjoint, so the split separates the Goldbach representation `2k` from
the odd `2k + 1` (a prime plus an even number).
-/

namespace OMA.R_oeis_a077982_R1

open OMA.S_oeis_a077982

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, Even n → a n ≤ 4)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, Odd n → a n ≤ 5)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a077982.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a077982_R1
