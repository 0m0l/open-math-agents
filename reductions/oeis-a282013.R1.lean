import OMAStatements.S_oeis_a282013

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a282013.R1: positivity and the value-one family of A282013, split under the universal quantifier

A282013 counts the quadruples `(x, y, z, w)` of nonnegative integers with `x` and
`49 x + 48 (y - z)` both squares and `n = x^2 + y^2 + z^2 + w^2`.  The entry states:

* `H1`: the count is positive for every `n`.
* `H2`: the count is `1` only for `n = 0` and for `16^k m` with `m` in `{5, 8, 14, 31, 47, 71, 79, 143, 248, 463, 1039}`.
-/

namespace OMA.R_oeis_a282013_R1

open OMA.S_oeis_a282013

/-- Step H1. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < a n

/-- Step H2. -/
def H2 : Prop :=
  ∀ n : ℕ, (a n = 1 →
     n = 0 ∨
     (∃ k m : ℕ, m ∈ ({5, 8, 14, 31, 47, 71, 79, 143, 248, 463, 1039} : Finset ℕ) ∧ n = 16 ^ k * m))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282013.main := by
  intro h1 h2 n
  exact ⟨h1 n, h2 n⟩

end OMA.R_oeis_a282013_R1
