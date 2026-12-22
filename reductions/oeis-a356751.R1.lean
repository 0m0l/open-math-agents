import OMAStatements.S_oeis_a356751

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a356751.R1: the complete list of m with more than m/2 prime values split into its two inclusions

A356751 lists the positive `m` for which more than `m / 2` of the numbers `x^2 - x + m`,
`x = 1, ..., m`, are prime; the statement writes the count as
`m < 2 * (number of x in 1..m with (x^2 - x + m) prime)`. Marco Ripà's entry records the
conjecture that there are only the 16 known terms (brute force below 20000) and that all are
prime or semiprime; the statement keeps the completeness claim and notes that primality or
semiprimality of the sixteen follows by inspection.

The equality splits into its two inclusions:

* `H1` (nothing missing): every `m` satisfying the counting inequality is one of the sixteen.
  This ranges over all `m`, so it asserts that no larger `m` has a majority of prime values —
  the open half, since it is a statement about the density of primes in a quadratic progression.
* `H2` (the sixteen witnesses): each listed `m` is positive and satisfies
  `m < 2 * #prime values`. This is a finite primality check: at most `m ≤ 377` values of
  `x^2 - x + m` per listed term.

`main` is `Set.Subset.antisymm`.
-/

namespace OMA.R_oeis_a356751_R1

open OMA.S_oeis_a356751

/-- Every m with a majority of prime values is in the list: the exhaustive half. -/
def H1 : Prop :=
  {m : ℕ | T m} ⊆ ({3, 5, 7, 11, 17, 41, 47, 59, 67, 101, 107, 161, 221, 227, 347, 377} : Set ℕ)

/-- Each of the sixteen listed m satisfies the counting inequality: the finite half. -/
def H2 : Prop :=
  ({3, 5, 7, 11, 17, 41, 47, 59, 67, 101, 107, 161, 221, 227, 347, 377} : Set ℕ) ⊆ {m : ℕ | T m}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a356751.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a356751_R1
