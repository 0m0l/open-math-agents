import Mathlib

/-!
# Brualdi–Chiang–Li: perfect partitions of the derangements of [n]

Source: https://arxiv.org/abs/2611.07118 (Question 1.2, asked by Brualdi, Chiang and Li in 2005;
conjectured in the affirmative as the first part of Conjecture 5.1)

Let `n ≥ 2` and let `D_n` be the set of derangements of `[n] = {1, …, n}`, the permutations `σ`
with `σ(i) ≠ i` for all `i`. A set `P = {σ_1, …, σ_{n-1}} ⊆ D_n` is a *perfect set* if for every
ordered pair `(i, j)` with `i ≠ j` in `[n]` there is exactly one `σ_k ∈ P` with `σ_k(i) = j`.
Equivalently, the identity permutation and `σ_1, …, σ_{n-1}` are the rows of an `n × n` Latin
square; deleting the first row is a bijection from the reduced Latin squares of order `n` onto the
perfect sets (Lemma 1.3 of the source). In graph language (Definition 1.1 of the source), with
`L_{n,1} = K_{n,n} - I_{n,n}`, a perfect set is a 1-factorization of `L_{n,1}`, that is a set of
`n - 1` pairwise edge-disjoint perfect matchings of `L_{n,1}` whose union is `E(L_{n,1})`, and the
perfect matchings of `L_{n,1}` are exactly the derangements. A *perfect partition* of `L_{n,1}`
is a partition of `D_n` into perfect sets; it then consists of
`|D_n| / (n - 1) = d_{n-1} + d_{n-2}` sets, where `d_m = |D_m|`.

Question 1.2 (Brualdi, Chiang and Li). Does `L_{n,1}` have a perfect partition for every `n ≥ 2`?

Perfect partitions are known for `2 ≤ n ≤ 7` (Brualdi, Chiang and Li for `n ≤ 5`, Li, Soosiah and
Yu for `n = 6`, the source for `n = 7`). The source writes that `n ≥ 8` remains open and
conjectures that a perfect partition exists for every `n ≥ 2`.

Conventions:
- The ground set `[n] = {1, …, n}` is `Fin n = {0, …, n - 1}`; renaming the points does not
  change the question.
- Permutations of `[n]` are `Equiv.Perm (Fin n)`. Derangements are Mathlib's
  `derangements (Fin n)`, the permutations `σ` with `σ x ≠ x` for every `x`; `D n` is this set as
  a `Finset`.
- `IsPerfectSet n P` (for a finset `P` of permutations): `P ⊆ D n`, `P` has `n - 1` elements, and
  for all `i j : Fin n` with `i ≠ j` there is exactly one `σ ∈ P` with `σ i = j`. The cardinality
  clause is the source's `P = {σ_1, …, σ_{n-1}}`; for `n ≥ 1` it already follows from the other
  two clauses (for each `i`, `σ ↦ σ i` is then a bijection from `P` onto the `n - 1` points other
  than `i`).
  The existence half of the last clause is the covering condition of Definition 1.1 and the
  uniqueness half is its pairwise edge-disjointness.
- A partition of `D_n` is Mathlib's `Finpartition (D n)`: a finset `parts` of nonempty, pairwise
  disjoint finsets whose union is `D n`; `main` asks that every part be a perfect set.
- The yes/no question is stated in the affirmative, as the source conjectures (Conjecture 5.1),
  for the source's range `n ≥ 2`; a disproof must exhibit some `n ≥ 2` with no perfect partition.

Not stated here: the second part of Conjecture 5.1, that for every `n ≥ 5` there are at least two
distinct perfect partitions.

Credit: @cenyejinxi
-/

namespace OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n

/-- `D n`: the derangements of `Fin n` (the source's `D_n`), as a finset. -/
def D (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (derangements (Fin n)).toFinset

/-- `P` is a perfect set: a set of `n - 1` derangements of `Fin n` such that for every ordered
pair `(i, j)` with `i ≠ j` there is exactly one `σ ∈ P` with `σ i = j`. -/
def IsPerfectSet (n : ℕ) (P : Finset (Equiv.Perm (Fin n))) : Prop :=
  P ⊆ D n ∧ P.card = n - 1 ∧ ∀ i j : Fin n, i ≠ j → ∃! σ, σ ∈ P ∧ σ i = j

theorem main :
    ∀ n : ℕ, 2 ≤ n → ∃ Q : Finpartition (D n), ∀ P ∈ Q.parts, IsPerfectSet n P := by
  sorry

end OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n
