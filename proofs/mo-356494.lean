import OMAStatements.S_mo_356494
import Mathlib

open OMA.S_mo_356494 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356494.main) := by
  intro h
  exact h (W := Unit) ⟨fun _ => True, fun _ => False⟩ () trivial
