import OMAStatements.S_oeis_a365642

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a365642.R1: the radical-divisibility sequence split into its bijection parts

A365642 starts `1, 2` and takes the least unused positive `k` whose radical divides the sum of
the two previous terms (`k.primeFactors ⊆ (x + y).primeFactors`). The conjecture is a
permutation of the positive integers.

* `H1` (codomain): every term is positive.
* `H2` (distinctness): no term repeats.
* `H3` (range): every positive integer occurs. Candidates always exist (1 qualifies whenever it
  is unused), so the sequence is infinite; reaching every value is the content.

`main` rebuilds the bijection from the three independent components.
-/

namespace OMA.R_oeis_a365642_R1

open OMA.S_oeis_a365642

/-- Every term lies in the target set. -/
def H1 : Prop :=
  Set.MapsTo a (Set.Ici 1) (Set.Ici 1)

/-- No value occurs twice. -/
def H2 : Prop :=
  Set.InjOn a (Set.Ici 1)

/-- Every element of the target set is attained. -/
def H3 : Prop :=
  Set.SurjOn a (Set.Ici 1) (Set.Ici 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a365642.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a365642_R1
