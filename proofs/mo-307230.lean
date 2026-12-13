import OMAStatements.S_mo_307230
import Mathlib

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_307230.main := by
  intro H _ _ K _ u F h v hv
  rw [← h v hv, K.inner_starProjection_left_eq_right u v, K.starProjection_eq_self_iff.mpr hv]
