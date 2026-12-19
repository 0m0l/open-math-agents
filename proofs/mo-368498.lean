import OMAStatements.S_mo_368498

-- Problem: MO 368498 (the incidence matrix of a tripartite hypergraph need not be
-- totally unimodular).  Every hyperedge meets every part in exactly one vertex, and
-- the 3x3 submatrix on the rows 3, 4, 5 has determinant -2.
-- Credit: @dashu-code

set_option maxRecDepth 10000 in
theorem OMA.solution : type_of% @OMA.S_mo_368498.main := by
  constructor
  · decide
  · intro h
    have hmem := h 3 ![3, 4, 5] ![0, 1, 2] (by decide) (by decide)
    have hdet : (OMA.S_mo_368498.inc.submatrix ![3, 4, 5] ![0, 1, 2]).det = -2 := by decide
    rw [hdet] at hmem
    obtain ⟨s, hs⟩ := hmem
    fin_cases s <;> norm_num at hs
