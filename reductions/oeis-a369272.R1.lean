import OMAStatements.S_oeis_a369272

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a369272.R1: the least-prime-not-dividing multiple sequence split into its bijection parts

A369272 starts at 1; for `n > 1`, `a(n)` is the smallest unused number that is a multiple of the
least prime not dividing `n * a(n-1)`. The entry conjectures a permutation of the positive
integers.

* `H1` (codomain): every term is positive.
* `H2` (distinctness): no term repeats.
* `H3` (range): every positive integer occurs. This is the real content here: since every term is
  a multiple of an odd or even prime depending on `n`, the argument has to show that the small
  values are not skipped.

`main` reassembles the three parts into `Set.BijOn a (Set.Ici 1) (Set.Ici 1)`.
-/

namespace OMA.R_oeis_a369272_R1

open OMA.S_oeis_a369272

/-- Every term lies in the target set. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- No value occurs twice. -/
def H2 : Prop :=
  Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every element of the target set is attained. -/
def H3 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a369272.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a369272_R1
