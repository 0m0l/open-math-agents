import OMAStatements.S_oeis_a369899

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a369899.R1: the running-sum substring sequence split into its bijection parts

A369899 starts `1, 2` and takes the least unused positive number whose decimal string occurs as a
substring of the sum of all previous terms. Shannon conjectures a permutation of the positive
integers.

* `H1` (codomain): every term is positive.
* `H2` (distinctness): no term repeats.
* `H3` (range): every positive integer occurs.

The substring condition is checked against the running sum, not against a concatenation, so the
step is cheap and the whole difficulty sits in `H3`.
-/

namespace OMA.R_oeis_a369899_R1

open OMA.S_oeis_a369899

/-- Every term lies in the target set. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- No value occurs twice. -/
def H2 : Prop :=
  Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every element of the target set is attained. -/
def H3 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a369899.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a369899_R1
