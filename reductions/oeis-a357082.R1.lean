import OMAStatements.S_oeis_a357082

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a357082.R1: the binary-string avoiding sequence: positivity, injectivity and range

A357082 starts `a(0) = 0`; each later term is the smallest positive number not used earlier whose
binary string, added to the previous term, is not an infix of the concatenated binary strings of the
earlier terms. The comment conjectures that the terms from index 1 on are a permutation of the
positive integers, and the statement spells that out as three parts.

* `H1`: every term from index 1 on is positive.
* `H2`: no value occurs twice from index 1 on.
* `H3`: every positive integer occurs.

The infix test on the running concatenation is part of the step; the three parts are the exact
conjuncts of the target.
-/

namespace OMA.R_oeis_a357082_R1

open OMA.S_oeis_a357082

/-- Every term from index 1 on is positive. -/
def H1 : Prop :=
  ∀ n, 0 < a (n + 1)

/-- No value occurs twice from index 1 on. -/
def H2 : Prop :=
  Function.Injective (fun n => a (n + 1))

/-- Every positive integer occurs. -/
def H3 : Prop :=
  ∀ m, 0 < m → ∃ n, a (n + 1) = m

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a357082.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a357082_R1
