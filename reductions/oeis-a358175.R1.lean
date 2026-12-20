import OMAStatements.S_oeis_a358175

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a358175.R1: the aliquot-sum coprimality walk split into its bijection parts

A358175 starts `1, 2, 3` and takes the least unused number sharing a factor with the running sum
of the proper-divisor sums (`A001065`) of the earlier terms. The entry conjectures a permutation of
the positive integers.

* `H1` (codomain): every term is positive; the running sum is at least 2 because
  `A001065(2) + A001065(3) = 2`, so `sInf` is never the empty-set value 0.
* `H2` (distinctness): no term repeats.
* `H3` (range): every positive integer occurs.

The three parts are independent; `H3` is the only one that needs the growth of the aliquot sum.
-/

namespace OMA.R_oeis_a358175_R1

open OMA.S_oeis_a358175

/-- Every term lies in the target set. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- No value occurs twice. -/
def H2 : Prop :=
  Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every element of the target set is attained. -/
def H3 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a358175.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a358175_R1
