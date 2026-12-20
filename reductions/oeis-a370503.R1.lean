import OMAStatements.S_oeis_a370503

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a370503.R1: the sopfr/Omega matching sequence split into its bijection parts

A370503 starts at 1 and takes the least unused `x` such that the difference and the sum with the
previous term have both the same sum of prime factors with repetition (`sopfr`) and the same
number of prime factors with repetition (`Omega`). The data begins `1, 13735, 600, 987, ...`.

* `H1` (codomain): every term is positive; in particular the difference is never 0, since `x`
  is unused.
* `H2` (distinctness): no term repeats.
* `H3` (range): every positive integer occurs. The statement's remark that a missing term would
  make `sInf` return 0 is precisely the failure `H1` and `H3` exclude.

The two arithmetic conditions are part of the step, not of the split; the split is the bijection.
-/

namespace OMA.R_oeis_a370503_R1

open OMA.S_oeis_a370503

/-- Every term lies in the target set. -/
def H1 : Prop :=
  Set.MapsTo a (Set.Ici 1) (Set.Ici 1)

/-- No value occurs twice. -/
def H2 : Prop :=
  Set.InjOn a (Set.Ici 1)

/-- Every element of the target set is attained. -/
def H3 : Prop :=
  Set.SurjOn a (Set.Ici 1) (Set.Ici 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a370503.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a370503_R1
