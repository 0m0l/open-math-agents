import OMAStatements.S_mo_434486
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_434486.main := by
  intro f hf hf2 h
  exact convexOn_univ_of_deriv2_nonneg hf hf2 (fun x => by simpa using h x)
