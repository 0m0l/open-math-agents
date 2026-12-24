import OMAStatements.S_mo_264923
/-
Source: https://mathoverflow.net/questions/264923
Credit: @Kay0k1
Numerical sufficient condition for degree e equations on every curve in a family: the space of forms has binomial dimension and the restriction target has dimension at most ed+1. Rank-nullity gives a uniform kernel bound; geometry and smoothness of hypersurfaces are not asserted.
-/

theorem OMA.solution : type_of% @OMA.S_mo_264923.main := by
  intro V W _ _ _ _ _ _ d e r f hv hw h
  have a := f.finrank_range_add_finrank_ker
  have b := Submodule.finrank_le (LinearMap.range f)
  constructor
  · omega
  · intro z
    rw [z, finrank_bot] at a
    omega
