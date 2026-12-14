import OMAStatements.S_mo_299522

-- Problem: MO 299522 (for simple graphs on three vertices the triangle vector is
-- (0,0,0) or (1,1,1)); a finite check over the eight symmetric loopless Boolean
-- three-by-three matrices.
-- Credit: @dashu-code

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_299522.main := by
  decide
