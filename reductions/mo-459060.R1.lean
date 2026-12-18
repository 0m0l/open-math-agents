import OMAStatements.S_mo_459060

-- Reduction mo-459060.R1 of Max-cut from Laplacian
-- Credit: @shika198610
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The question asks two things at once: whether the two relaxations (A') and (B') give
different bounds on some weighted graph, and whether sign-rounding a dominant
eigenvector of the Laplacian has a constant approximation ratio.  The two conjuncts are
independent, so the problem splits into the positive half `H1` and the negative half
`H2 = ¬Question2`.

`H1` is an existence statement: one explicit weighted graph whose two bounds differ.
`H2` is a refutation: for every `α > 0` there must be a weighted graph and a dominant
eigenvector on which sign-rounding does worse than `α` times some cut; this is the
concrete counterexample family that the source's answer exhibits.
-/

namespace OMA.R_mo_459060_R1

open OMA.S_mo_459060

/-- Question 1: the two relaxations give different bounds on some weighted graph. -/
def H1 : Prop := Question1

/-- Question 2 is false: sign-rounding a dominant eigenvector has no constant
approximation ratio. -/
def H2 : Prop := ¬ Question2

theorem main : H1 → H2 → type_of% @OMA.S_mo_459060.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_459060_R1
