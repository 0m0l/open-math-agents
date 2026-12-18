import OMAStatements.S_mo_479387
open OMA.S_mo_479387

-- Unfold the arrow definitions to plain subtypes of ZMod 4, then the whole statement
-- (including the existence of the band equivalence) is a finite check done by decide.
theorem OMA.solution : type_of% @OMA.S_mo_479387.main := by
  delta Arrow RealDatum comp conjArrow ident
  simp only [nonempty_subtype, isEmpty_subtype]
  decide
