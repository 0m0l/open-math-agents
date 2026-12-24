import OMAStatements.S_oeis_a054272

/-!
# Reduction oeis-a054272.R1 of A054272 (Aguilar's and Haga's conjectures)

The pinned statement is the conjunction of the two conjectures of Rivera's puzzle 26 about the
`p` by `p` array that holds `1, ..., p^2` in row-major order: Aguilar's (every row and every
column holds a prime of the array) and Haga's (a set of `p` primes, no two in a common row or
column). Aguilar's own statement is a conjunction, and its two halves are different claims: a
prime in every row constrains the intervals `[r p + 1, r p + p]`, a prime in every column
constrains the residues `1, ..., p` modulo `p`. So the reduction states three claims, each of
which can be attacked on its own; the three together are the target.

Credit: @theopavlove
-/

namespace OMA.R_oeis_a054272_R1

/-- The row half of Aguilar's conjecture: for every prime `p`, every row `r` of the `p` by `p`
array contains a prime of the array, i.e. some `r * p + c + 1` with `c < p` is prime. -/
def H1 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ r : Fin p, ∃ c : Fin p, OMA.S_oeis_a054272.IsPrimeCell p r c

/-- The column half of Aguilar's conjecture: for every prime `p`, every column `c` of the array
contains a prime of the array, i.e. some `r * p + c + 1` with `r < p` is prime. -/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ c : Fin p, ∃ r : Fin p, OMA.S_oeis_a054272.IsPrimeCell p r c

/-- Haga's conjecture: for every prime `p` there is a permutation of the rows that puts a prime
of the array in every row and every column at once (`p` primes, no two in a common row or
column). This is stronger than `H1` and `H2` together, and it is the part of the target that
needs a matching argument rather than a counting one. -/
def H3 : Prop := OMA.S_oeis_a054272.hagaConjecture

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a054272.main := by
  intro h1 h2 h3
  exact ⟨fun p hp => ⟨h1 p hp, h2 p hp⟩, h3⟩

end OMA.R_oeis_a054272_R1
