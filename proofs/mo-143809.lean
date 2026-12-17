import OMAStatements.S_mo_143809
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_143809.main := by
  intro 𝕜 _ E _ _ x hx
  exact exists_dual_vector 𝕜 x (norm_ne_zero_iff.mpr hx)
