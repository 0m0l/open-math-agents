import OMAStatements.S_oeis_a268630

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a268630.R1: the prime-sum greedy sequence split into injectivity and surjectivity

A268630 starts at 0 and takes the least unused `m` with `a(n)^2 + m` prime; the offset is 0. The
comment conjectures that the result is a permutation of the nonnegative integers, stated here as
`Function.Bijective a`.

* `H1`: `a` is injective. This is immediate from the greedy rule (the new term is never among the
  earlier ones) and is what makes the "least unused" choice well defined.
* `H2`: `a` is surjective. Every nonnegative integer has to appear eventually; nothing about the
  prime condition guarantees it, and this is the whole content of the conjecture.

`Function.Bijective` unfolds to exactly this pair, so the split loses nothing.
-/

namespace OMA.R_oeis_a268630_R1

open OMA.S_oeis_a268630

/-- No value occurs twice. -/
def H1 : Prop :=
  Function.Injective a

/-- Every nonnegative integer occurs. -/
def H2 : Prop :=
  Function.Surjective a

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a268630.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a268630_R1
