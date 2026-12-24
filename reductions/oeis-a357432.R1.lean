import OMAStatements.S_oeis_a357432

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a357432.R1: the running-sum concatenation sequence split into its bijection parts

A357432 starts `1, 2` and takes the least unused `m` such that `m` plus the sum of all earlier
terms occurs in the decimal concatenation of the earlier terms. The entry conjectures a
permutation of the positive integers.

* `H1` (codomain): every term is positive, so the sum and the concatenation are the intended
  ones and `sInf` never returns the junk value 0.
* `H2` (distinctness): no term repeats.
* `H3` (range): every positive integer occurs. The statement also asserts that the admissible
  set is nonempty at every step, which is exactly what `H3` needs to be meaningful.

The split separates the easy structural parts from the global density argument.
-/

namespace OMA.R_oeis_a357432_R1

open OMA.S_oeis_a357432

/-- Every term lies in the target set. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- No value occurs twice. -/
def H2 : Prop :=
  Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every element of the target set is attained. -/
def H3 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a357432.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a357432_R1
