import OMAStatements.S_oeis_a205616

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a205616.R1: the even non-sums of two non-Ramanujan primes split into exhaustiveness and the witnesses

A205616 lists the positive even numbers that are not a sum of two non-Ramanujan primes (A174635),
with data `2, 4, 52, 70, …, 628`; the entry conjectures that the list is complete below no bound, and
we state the set equality with the fifteen listed values.

The two inclusions:

* `H1` (no others): every even number that is not such a sum is one of the fifteen. This is the
  exhaustive half and needs the distribution of non-Ramanujan primes; it says nothing about the
  fifteen small values.
* `H2` (the fifteen witnesses): each listed even number really is not a sum of two non-Ramanujan
  primes. This is finite arithmetic: for each `m` one must know the non-Ramanujan primes below `m`
  and check that no two of them sum to `m` — with `2` and `4` needing that all summands exceed `m`.

`main` is `Set.Subset.antisymm`.
-/

namespace OMA.R_oeis_a205616_R1

open OMA.S_oeis_a205616

/-- No even number outside the list is such a non-sum: the exhaustive half. -/
def H1 : Prop :=
  {m : ℕ | 0 < m ∧ Even m ∧ ¬ ∃ p q : ℕ, IsNonRamanujanPrime p ∧ IsNonRamanujanPrime q ∧ p + q = m} ⊆ ({2, 4, 52, 70, 100, 124, 130, 148, 208, 232, 238, 292, 352, 418, 628} : Set ℕ)

/-- Each of the fifteen listed numbers really is not a sum of two non-Ramanujan primes. -/
def H2 : Prop :=
  ({2, 4, 52, 70, 100, 124, 130, 148, 208, 232, 238, 292, 352, 418, 628} : Set ℕ) ⊆ {m : ℕ | 0 < m ∧ Even m ∧ ¬ ∃ p q : ℕ, IsNonRamanujanPrime p ∧ IsNonRamanujanPrime q ∧ p + q = m}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a205616.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a205616_R1
