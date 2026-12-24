import OMAStatements.S_oeis_a282463

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a282463.R1: positivity and the value-one set of A282463, split under the universal quantifier

A282463 counts the quadruples `(x, y, z, w)` of nonnegative integers with `x ≡ y (mod 2)`,
`z <= w`, `x` and `x^2 + 62 x y + y^2` both squares and `n = x^2 + y^2 + z^2 + w^2`.  The entry
states:

* `H1`: the count is positive for every `n`.
* `H2`: the count is `1` only for the eight listed `n` and for `16^k m` with `m` in `{7, 23, 31, 71, 79, 143, 303, 1591}`.
-/

namespace OMA.R_oeis_a282463_R1

open OMA.S_oeis_a282463

/-- Step H1. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < a n

/-- Step H2. -/
def H2 : Prop :=
  ∀ n : ℕ, (a n = 1 →
     n ∈ ({0, 1, 3, 43, 723, 1723, 3571, 3911} : Finset ℕ) ∨
     (∃ k m : ℕ, m ∈ ({7, 23, 31, 71, 79, 143, 303, 1591} : Finset ℕ) ∧
     n = 16 ^ k * m))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282463.main := by
  intro h1 h2 n
  exact ⟨h1 n, h2 n⟩

end OMA.R_oeis_a282463_R1
