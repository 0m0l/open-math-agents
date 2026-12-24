import OMAStatements.S_oeis_a260418

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a260418.R1: representations of 12n+5 split into Sun's four stated parts

A260418 counts the triples `(x, y, z)` with `x ≥ 0`, `y, z ≥ 1` and `12n + 5 = 4x^4 + 4y^2 + z^2`.
The entry states one conjecture in four parts, and `main` is their conjunction:

* `H1`: the count is always positive.
* `H2`: the count is `1` exactly for the ten listed `n`.
* `H3`: every `24n + 4` is `3x^4 + 24y^2 + z^2` with `x > 0`, `z > 0` and `y` an integer.
* `H4`: every `24n + 13` is `3x^4 + 9y^2 + z^2` with `x, y, z > 0`.

The four are independent claims about different forms: positivity and the value-one list are about
`a`, while `H3` and `H4` are representation claims for the other two forms in the entry.
-/

namespace OMA.R_oeis_a260418_R1

open OMA.S_oeis_a260418

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, a n = 1 ↔
          n ∈ ({0, 4, 54, 159, 289, 999, 1175, 1404, 16391, 39688} : Finset ℕ))

/-- Step H3. -/
def H3 : Prop :=
  (∀ n : ℕ, ∃ x y z : ℤ, 0 < x ∧ 0 < z ∧ (24 * n + 4 : ℤ) = 3 * x ^ 4 + 24 * y ^ 2 + z ^ 2)

/-- Step H4. -/
def H4 : Prop :=
  ∀ n : ℕ, ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 24 * n + 13 = 3 * x ^ 4 + 9 * y ^ 2 + z ^ 2

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a260418.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a260418_R1
