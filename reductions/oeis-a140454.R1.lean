import OMAStatements.S_oeis_a140454

/-!
# Reduction of OEIS A140454

The target is a **conjunction of nine independent value claims** about consecutive terms of the sequence:

  `a 1 = 4 ∧ a 2 = 13 ∧ a 3 = 52 ∧ a 4 = 259 ∧ a 5 = 1595 ∧ a 6 = 10548 ∧ a 7 = 74914 ∧ a 8 = 563533 ∧ a 9 = 4387106`

Each conjunct fixes one term, and establishing one term gives no information about the next (the sequence is
defined recursively, so a proof of `a 5` neither uses nor yields `a 6`). Splitting the conjunction therefore
turns one unattacked nine-fold statement into four independently checkable groups of concrete values, and
`main` regroups them.
-/

namespace OMA.R_oeis_a140454_R1

open OMA.S_oeis_a140454

/-- The first three terms: `a 1`, `a 2`, `a 3`. -/
def H1 : Prop := a 1 = 4 ∧ a 2 = 13 ∧ a 3 = 52

/-- The next three terms: `a 4`, `a 5`, `a 6`. -/
def H2 : Prop := a 4 = 259 ∧ a 5 = 1595 ∧ a 6 = 10548

/-- The next two terms: `a 7`, `a 8`. -/
def H3 : Prop := a 7 = 74914 ∧ a 8 = 563533

/-- The last term: `a 9`. -/
def H4 : Prop := a 9 = 4387106

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a140454.main := by
  intro h1 h2 h3 h4
  obtain ⟨p1, p2, p3⟩ := h1
  obtain ⟨p4, p5, p6⟩ := h2
  obtain ⟨p7, p8⟩ := h3
  exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, h4⟩

end OMA.R_oeis_a140454_R1
