import OMAStatements.S_oeis_a330076

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a330076.R1: the complete list of k with H k greater than d k split into its two inclusions

A330076 lists the `k` for which `H k > d k`, where `d k` is the number of divisors of `k` and
`H k` is the sum of `1 / (b - a)` over all pairs `a < b` of divisors of `k`. Erdős and Nicolas
conjectured that the sequence is finite with only the 14 terms listed by Amiram Eldar, and the
statement writes that as an equality between the set of such `k` and the 14-element finset
`{12, 24, 60, 120, 180, 240, 360, 420, 720, 840, 1260, 1680, 2520, 5040}`.

The equality splits into its two inclusions:

* `H1` (nothing missing): every positive `k` with `H k > d k` is one of the fourteen. This
  ranges over all `k`; `H` sums over the divisor pairs, so this is the quantitative half about
  how large `H` can be relative to the divisor count — the open one.
* `H2` (the fourteen witnesses): each listed `k` is positive and satisfies the strict
  inequality. This is a finite rational computation on the divisors of the listed numbers.

`main` is `Set.Subset.antisymm`.
-/

namespace OMA.R_oeis_a330076_R1

open OMA.S_oeis_a330076

/-- Every k with H k greater than d k is in the list: the exhaustive half. -/
def H1 : Prop :=
  {k : ℕ | 0 < k ∧ H k > ((k.divisors.card : ℕ) : ℚ)} ⊆ (({12, 24, 60, 120, 180, 240, 360, 420, 720, 840, 1260, 1680, 2520, 5040} : Finset ℕ) : Set ℕ)

/-- Each of the fourteen listed k satisfies the inequality: the finite half. -/
def H2 : Prop :=
  (({12, 24, 60, 120, 180, 240, 360, 420, 720, 840, 1260, 1680, 2520, 5040} : Finset ℕ) : Set ℕ) ⊆ {k : ℕ | 0 < k ∧ H k > ((k.divisors.card : ℕ) : ℚ)}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330076.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a330076_R1
