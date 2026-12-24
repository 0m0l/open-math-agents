import OMAStatements.S_oeis_a332803

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a332803.R1: the digit-succession permutation split into codomain, distinctness and range

A332803 is the lexicographically earliest sequence of distinct positive integers whose digit
succession equals the digit succession of its partial sums: writing the terms one after another
in decimal and doing the same with the partial sums gives the same infinite digit string (with
data `10, 1, 12, 3, 2, 6, ...` and partial sums `10, 11, 23, 26, 28, 34, ...`). A plain greedy
start with 1 gets stuck, which is why the sequence starts at 10. It is conjectured that this
sequence is a permutation of the positive integers. `Good f` says: all values positive,
`f` injective, and for every `n` one of the two digit prefixes is a prefix of the other.

The three components:

* `H1` (codomain): every term is positive — the `sInf` over the admissible next values is
  attained, i.e. every prefix has a good continuation; positivity itself is a clause of `Good`.
* `H2` (distinctness): `Good` includes `Function.Injective f`, so no value repeats.
* `H3` (range): every positive integer occurs. This is the open core: the digit condition
  compares each choice with the entire digit string of the running partial sums, and nothing
  known ensures that every integer is eventually forced.

`main` repacks `Set.BijOn`.
-/

namespace OMA.R_oeis_a332803_R1

open OMA.S_oeis_a332803

/-- Every term is positive: every prefix has a good continuation. -/
def H1 : Prop :=
  Set.MapsTo a {n | 1 ≤ n} {m | 1 ≤ m}

/-- No value occurs twice: a clause of `Good`. -/
def H2 : Prop :=
  Set.InjOn a {n | 1 ≤ n}

/-- Every positive integer occurs. The open core. -/
def H3 : Prop :=
  Set.SurjOn a {n | 1 ≤ n} {m | 1 ≤ m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a332803.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a332803_R1
