import OMAStatements.S_oeis_a356567

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a356567.R1: the record positions split into exhaustiveness and the five records

A356567 lists the positions of records in A354499: `K ≥ 1` such that the number of consecutive
`x = 1, 2, ...` for which `(2x-1)^2 + 2K` is prime exceeds that number for every smaller `K`. The
entry's data are `1, 2, 11, 29, 326` and it conjectures that the list is complete, since primes get
farther apart. In the statement file `run K` is that number of consecutive primes (the least failing
`x`, minus 1), and the target is the equality of the set of record positions with `{1, 2, 11, 29, 326}`.

The two inclusions:

* `H1` (no other records): every `K ≥ 1` that beats all smaller values of `run` is one of the five.
  This quantifies over all `K` and is the exhaustive half; it is the statement that `run` never sets a
  new record beyond 326, which is what the entry's heuristic about prime gaps predicts.
* `H2` (the five records): each of `1, 2, 11, 29, 326` really is a record, i.e. `run K' < run K` for
  every `1 ≤ K' < K`. This is a finite computation of the runs of `(2x-1)^2 + 2K` at five values.

`main` is `Set.Subset.antisymm`.
-/

namespace OMA.R_oeis_a356567_R1

open OMA.S_oeis_a356567

/-- No record beyond the five: the exhaustive half. -/
def H1 : Prop :=
  {K : ℕ | 1 ≤ K ∧ ∀ K' : ℕ, 1 ≤ K' → K' < K → run K' < run K} ⊆ ({1, 2, 11, 29, 326} : Set ℕ)

/-- Each of the five listed numbers is a record position: the finite check. -/
def H2 : Prop :=
  ({1, 2, 11, 29, 326} : Set ℕ) ⊆ {K : ℕ | 1 ≤ K ∧ ∀ K' : ℕ, 1 ≤ K' → K' < K → run K' < run K}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a356567.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a356567_R1
