import OMAStatements.S_oeis_a329452

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a329452.R1: the two-prime-sums walk split into injectivity and surjectivity

A329452 is the lexicographically earliest sequence of distinct nonnegative integers in which any
four consecutive terms have exactly two prime pairwise sums, built greedily as in the PARI program
of the entry: `a(0), a(1), a(2) = 0, 1, 2`, and each later term is the least unused `k` such that
`x + y, x + z, y + z, k + x, k + y, k + z` (with `x, y, z` the three preceding terms) contain
exactly two primes.

* `H1`: `a` is injective, the "distinct" part of the construction.
* `H2`: `a` is surjective: every nonnegative integer occurs, which is the conjecture.

`Function.Bijective` is the conjunction of these two, so `main` only repacks them.
-/

namespace OMA.R_oeis_a329452_R1

open OMA.S_oeis_a329452

/-- No value occurs twice. -/
def H1 : Prop :=
  Function.Injective a

/-- Every nonnegative integer occurs. -/
def H2 : Prop :=
  Function.Surjective a

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329452.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a329452_R1
