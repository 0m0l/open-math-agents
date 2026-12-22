import OMAStatements.S_oeis_a332664

/-!
# Reduction of OEIS A332664

`NotRep n` is the set of nonnegative integers that are **not** representable as a sum of a square, a fifth
power, and an `n`-th power. The target is a **conjunction of seven independent cardinality claims**, one for
each `n` from 3 to 9:

  `Set.ncard (NotRep 3) = 2 ∧ Set.ncard (NotRep 4) = 14 ∧ … ∧ Set.ncard (NotRep 9) = 381`

Each `n` defines a different representability problem, so the seven claims are independent: settling the
`n = 5` count says nothing about `n = 6`. Splitting them gives four separately attackable counting problems
and `main` regroups them.
-/

namespace OMA.R_oeis_a332664_R1

open OMA.S_oeis_a332664

/-- The `n = 3` and `n = 4` counts. -/
def H1 : Prop := Set.ncard (NotRep 3) = 2 ∧ Set.ncard (NotRep 4) = 14

/-- The `n = 5` and `n = 6` counts. -/
def H2 : Prop := Set.ncard (NotRep 5) = 115 ∧ Set.ncard (NotRep 6) = 116

/-- The `n = 7` and `n = 8` counts. -/
def H3 : Prop := Set.ncard (NotRep 7) = 109 ∧ Set.ncard (NotRep 8) = 245

/-- The `n = 9` count. -/
def H4 : Prop := Set.ncard (NotRep 9) = 381

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a332664.main := by
  intro h1 h2 h3 h4
  obtain ⟨p1, p2⟩ := h1
  obtain ⟨p3, p4⟩ := h2
  obtain ⟨p5, p6⟩ := h3
  exact ⟨p1, p2, p3, p4, p5, p6, h4⟩

end OMA.R_oeis_a332664_R1
