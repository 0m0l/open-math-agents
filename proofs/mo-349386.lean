import OMAStatements.S_mo_349386

-- Problem: MO 349386 (contracting two distinct edges of the square leaves an edge);
-- a finite check over the twelve ordered pairs of distinct residues mod 4 and the
-- sixteen two-colourings.
-- Credit: @dashu-code

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_349386.main := by
  decide
