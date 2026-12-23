import OMAStatements.S_oeis_a300139

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a300139.R1: positivity, the value-one family, and the second form of A300139

A300139 counts the quadruples `(x, y, z, w)` with `z <= w`, `n = x^2 + y^2 + z^2 + w^2`,
`4x - 3y` a square and `10x` or `y` a square.  The entry states two conjectures in three parts,
and `main` is their conjunction:

* `H1`: the count is positive for every `n`.
* `H2`: the count is `1` exactly for `n = 16^k * m` with `k >= 0` and `m` in the listed 21 values.
* `H3`: every `n` is `x^2 + y^2 + z^2 + w^2` with `3x - y` twice a square and `5x` or `y` a square.

`H3` is the entry's second form (it replaces `4x - 3y` by `3x - y` and `10x` by `5x`), so it does
not follow from `H1`/`H2`.
-/

namespace OMA.R_oeis_a300139_R1

open OMA.S_oeis_a300139

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, a n = 1 ↔ ∃ k : ℕ, ∃ m ∈ ({0, 7, 8, 13, 22, 23, 24, 31, 44, 56, 71, 79, 88, 109, 120,
          152, 184, 472, 1912, 6008, 9080} : Finset ℕ), n = 16 ^ k * m)

/-- Step H3. -/
def H3 : Prop :=
  ∀ n : ℕ, ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
          (∃ s : ℤ, 3 * (x : ℤ) - y = 2 * s ^ 2) ∧ (IsSquare (5 * x) ∨ IsSquare y)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a300139.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a300139_R1
