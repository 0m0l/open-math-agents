import OMAStatements.S_mo_49616

/-!
Source: https://mathoverflow.net/questions/49616
Credit: @Kay0k1

Finite discrete spaces: the trace of the induced degree-zero map counts fixed points for any self-map, including noninjective maps. No infinite-dimensional extension.
-/

open OMA.S_mo_49616

theorem OMA.solution : type_of% @OMA.S_mo_49616.main := by
  intro X _ _ f
  simp [Matrix.trace, Matrix.diag, eq_comm, ← Finset.sum_filter]
