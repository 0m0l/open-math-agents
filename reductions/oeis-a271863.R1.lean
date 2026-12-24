import OMAStatements.S_oeis_a271863

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a271863.R1: successive reversals with A004736 widths: injectivity, positivity and range

A271863 applies the same successive-reversal construction as A271861 but with the block lengths of
A004736 (`1; 2, 1; 3, 2, 1; ...`). The conjecture is that the resulting sequence is a permutation of
the positive integers.

* `H1`: `a` is injective.
* `H2`: every term is positive (the construction starts from the positive integers and only
  permutes them, so this is a separate bookkeeping obligation for the stated function).
* `H3`: every positive integer occurs.

The three conjuncts are exactly the target; `main` repacks them in the statement's order.
-/

namespace OMA.R_oeis_a271863_R1

open OMA.S_oeis_a271863

/-- No value occurs twice. -/
def H1 : Prop :=
  Function.Injective a

/-- Every term is a positive integer. -/
def H2 : Prop :=
  ∀ i, 0 < a i

/-- Every positive integer occurs. -/
def H3 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ i, a i = m

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a271863.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a271863_R1
