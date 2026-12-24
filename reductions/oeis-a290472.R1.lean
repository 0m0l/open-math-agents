import OMAStatements.S_oeis_a290472

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a290472.R1: positivity, the value-one list, and the second form of A290472

A290472 counts the triples `(x, y, z)` with `x >= 1` and `6n + 1 = x^2 + 3y^2 + 7z^2`.  The entry
states two conjectures in three parts, and `main` is their conjunction:

* `H1`: the count is positive for every `n`.
* `H2`: the count is `1` exactly for the 21 listed `n`.
* `H3`: every `6n + 5` is `2x^2 + 3y^2 + 5z^2` with `y > 0`.

`H3` is about a different form and a different arithmetic progression from `H1`/`H2`.
-/

namespace OMA.R_oeis_a290472_R1

open OMA.S_oeis_a290472

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, a n = 1 ↔ n ∈ ({0, 1, 2, 4, 5, 9, 10, 12, 14, 16, 17, 24, 30, 34, 66, 84, 86, 116,
          124, 152, 286} : Finset ℕ))

/-- Step H3. -/
def H3 : Prop :=
  ∀ n : ℕ, ∃ x y z : ℕ, 0 < y ∧ 2 * x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 = 6 * n + 5

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a290472.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a290472_R1
