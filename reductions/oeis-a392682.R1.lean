import OMAStatements.S_oeis_a392682

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a392682.R1: the intersection conjecture split into its two inclusions

A392682 is the set of primes `p > 3` such that for every `m` with `1 < m < pi(p)` (except
`m = pi(p) - 2` when `p > 5`) some set of `m` distinct primes below `p` has a reciprocal sum whose
reduced numerator is divisible by `p`. The entry conjectures that this set equals the intersection of
A006512 (the greater of a pair of twin primes) and A293457 (primes dividing the numerator of the sum
of the reciprocals of all smaller primes), and the target states exactly that equality.

The two inclusions:

* `H1` (A392682 ⊆ the intersection): every such prime is a greater twin prime and divides the
  numerator of the reciprocal sum over all smaller primes. The `m = pi(p) - 1` case of the defining
  condition is the full reciprocal sum, which gives the A293457 half; the twin-prime half needs the
  condition at the values of `m` near `pi(p)`, and is not a formal consequence of the definition.
* `H2` (the intersection ⊆ A392682): every greater twin prime dividing that numerator has the
  property for **every** admissible `m`, not just for `m = pi(p) - 1`. This is the substantive
  direction: it asks for a set of `m` primes with a prescribed numerator divisibility for each `m`,
  and the twin-prime hypothesis is what the entry expects to supply it from.

`main` is `Set.Subset.antisymm`.
-/

namespace OMA.R_oeis_a392682_R1

open OMA.S_oeis_a392682

/-- Every member of A392682 lies in both A006512 and A293457. -/
def H1 : Prop :=
  {p : ℕ | A392682 p} ⊆ {p : ℕ | A006512 p} ∩ {p : ℕ | A293457 p}

/-- Every prime in the intersection satisfies the condition for all m: the substantive direction. -/
def H2 : Prop :=
  {p : ℕ | A006512 p} ∩ {p : ℕ | A293457 p} ⊆ {p : ℕ | A392682 p}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a392682.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a392682_R1
