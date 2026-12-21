import OMAStatements.S_oeis_a329568

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a329568.R1: the nine-prime-sums permutation split into codomain, distinctness and range

A329568 is the lexicographically earliest sequence of distinct positive integers such that for
every `n` exactly 9 of the 15 sums `a (n+i) + a (n+j)`, `0 ≤ i < j < 6`, are prime
(M. F. Hasler); it is conjectured to be a permutation of the positive integers. The statement
encodes the lexicographic condition through `Extendable`: `terms (k+1)` appends the least `m`
such that the prefix is still the start of a valid infinite sequence, and `Valid` bundles
positivity, distinctness and the nine-prime-sums condition on every window.

The three components:

* `H1` (codomain): every term is positive. Each is the `sInf` of a set of positive numbers, so
  the real content is that the set is nonempty — every prefix has an extendable positive
  continuation. The entry notes that the plain greedy choice already fails at `a 4`, so
  extendability is a genuine restriction and not decoration.
* `H2` (distinctness): no integer repeats; distinctness is one of the clauses of `Valid`, hence
  preserved by every chosen term.
* `H3` (range): every positive integer occurs. This is the open core: the window condition ties
  six consecutive terms together, and there is no known bound that keeps an integer out of all
  windows.

`main` repacks `Set.BijOn`.
-/

namespace OMA.R_oeis_a329568_R1

open OMA.S_oeis_a329568

/-- Every term is positive: every prefix has an extendable continuation. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- No value occurs twice. -/
def H2 : Prop :=
  Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every positive integer occurs. The open core. -/
def H3 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a329568.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a329568_R1
