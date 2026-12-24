import OMAStatements.S_oeis_a357614

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a357614.R1: the prime-shifted gcd walk split into codomain, distinctness and range

A357614 starts at 1 and takes the least unused `k ≠ j` with `gcd(k, j) > 1`, where
`j = a(n) + prime(n)`. The entry conjectures a permutation of the positive integers.

* `H1` (codomain): every term is positive.
* `H2` (distinctness): no term repeats.
* `H3` (range): every positive integer occurs. A candidate always exists (multiples of `j` are
  available), so the sequence is infinite; the content of the conjecture is that no value is
  skipped forever.

`main` rebuilds the bijection from the three components; the shift by `prime(n)` is part of the
step and does not enter the split.
-/

namespace OMA.R_oeis_a357614_R1

open OMA.S_oeis_a357614

/-- Every term lies in the target set. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- No value occurs twice. -/
def H2 : Prop :=
  Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every element of the target set is attained. -/
def H3 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a357614.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a357614_R1
