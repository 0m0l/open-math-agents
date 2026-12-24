import OMAStatements.S_oeis_a271861

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a271861.R1: the successive-reversal permutation split into injectivity and range

A271861 starts from the positive integers and, at step `n`, reverses the block immediately after
position `n` with length read at the address given by A002260; the prefix is already fixed. The
conjecture is that the resulting sequence is a permutation of the positive integers.

* `H1`: `term` is injective.
* `H2`: every positive integer occurs in `term`.

The block reversals are permutations of the tail, so injectivity and range are the two genuinely
different obligations: `H1` says no value is lost, `H2` says no value is stranded at the far end.
-/

namespace OMA.R_oeis_a271861_R1

open OMA.S_oeis_a271861

/-- No value occurs twice. -/
def H1 : Prop :=
  Function.Injective term

/-- Every positive integer occurs. -/
def H2 : Prop :=
  Set.range term = {k : ℕ | 0 < k}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a271861.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a271861_R1
