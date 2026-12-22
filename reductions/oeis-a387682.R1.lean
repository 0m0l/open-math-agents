import OMAStatements.S_oeis_a387682

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a387682.R1: the alternating share/coprime walk split into its bijection parts

A387682 starts `1, 2, 4`; for `n > 3`, if `a(n-1) > a(n-2)` the new term is the smallest unused
number sharing a factor with both, and otherwise (the terms are distinct, so `a(n-1) < a(n-2)`)
it is the smallest unused number coprime to both. The entry conjectures a permutation of the
positive integers.

* `H1` (codomain): every term is positive.
* `H2` (distinctness): no term repeats.
* `H3` (range): every positive integer occurs.

The two alternating rules are part of the step; the split is the bijection.
-/

namespace OMA.R_oeis_a387682_R1

open OMA.S_oeis_a387682

/-- Every term lies in the target set. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- No value occurs twice. -/
def H2 : Prop :=
  Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every element of the target set is attained. -/
def H3 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a387682.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a387682_R1
