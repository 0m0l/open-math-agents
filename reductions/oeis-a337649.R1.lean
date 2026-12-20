import OMAStatements.S_oeis_a337649

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a337649.R1: the complete list of primes first met as 3p split into its two inclusions

A337649 lists the primes `p` whose first multiple among the terms `A336957(i)`, `i ≥ 3`, of the
Enots Wolley sequence is `3 * p`. In the statement `FirstIsThreeP p` says that some `a i` equals
`3 * p` with `i ≥ 3`, and that no `a j` with `3 ≤ j < i` is divisible by `p`; the entry records
the conjecture that the list of 34 primes from 2 to 367 is complete.

The equality splits into its two inclusions:

* `H1` (nothing missing): every prime `p` with that property is one of the 34. This is a
  statement about the whole infinite greedy sequence A336957: no prime outside the list may
  first appear as `3 * p` at any later position. This is the open half.
* `H2` (the 34 witnesses): for each listed prime `p` the first term among `a i`, `i ≥ 3`, that
  is divisible by `p` is `3 * p`. This is finite: it is decided by the finitely many terms of
  A336957 up to the occurrence of `3 * p`, which for these primes happens early.

`main` is `Set.Subset.antisymm`.
-/

namespace OMA.R_oeis_a337649_R1

open OMA.S_oeis_a337649

/-- Every prime whose first multiple is 3p is in the list: the exhaustive half. -/
def H1 : Prop :=
  {p : ℕ | p.Prime ∧ FirstIsThreeP p} ⊆ (({2, 5, 11, 13, 17, 23, 29, 31, 37, 41, 43, 47, 53, 61, 67, 71, 79, 97, 101, 103, 107, 109, 113, 139, 167, 173, 179, 181, 191, 197, 199, 211, 233, 367} : Finset ℕ) : Set ℕ)

/-- For each of the 34 listed primes the first multiple is 3p: the finite half. -/
def H2 : Prop :=
  (({2, 5, 11, 13, 17, 23, 29, 31, 37, 41, 43, 47, 53, 61, 67, 71, 79, 97, 101, 103, 107, 109, 113, 139, 167, 173, 179, 181, 191, 197, 199, 211, 233, 367} : Finset ℕ) : Set ℕ) ⊆ {p : ℕ | p.Prime ∧ FirstIsThreeP p}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a337649.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a337649_R1
