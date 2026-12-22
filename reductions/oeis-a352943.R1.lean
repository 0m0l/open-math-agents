import OMAStatements.S_oeis_a352943

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a352943.R1: the two-largest-sum permutation split into codomain, distinctness and range

A352943 has `a 1 = 1`, `a 2 = 2`, and each later term is the smallest positive number not used
yet that shares a factor with the sum of the two largest earlier values; the entry conjectures
that it is a permutation of the positive integers. `top2 l` is that sum, and the next term is
the `sInf` of the unused positive multiples of a factor of `top2`.

The three components:

* `H1` (codomain): every term is positive. `top2` is at least 3, so its multiples not yet
  used are available and the `sInf` is a positive integer rather than the junk value 0.
* `H2` (distinctness): no term is repeated, because each is taken outside the earlier ones.
* `H3` (range): every positive integer occurs. This is the open core: the filter refers to the
  sum of the two largest values, and although that sum is large, nothing known forces each
  integer to divide into a later candidate set.

`main` repacks `Set.BijOn`.
-/

namespace OMA.R_oeis_a352943_R1

open OMA.S_oeis_a352943

/-- Every term is positive: the candidate set of multiples is never empty. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- No value repeats. -/
def H2 : Prop :=
  Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every positive integer occurs. The open core. -/
def H3 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a352943.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a352943_R1
