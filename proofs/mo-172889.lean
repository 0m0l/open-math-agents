import OMAStatements.S_mo_172889
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_172889.main) := by
  intro h
  have := (h Unit () (fun _ _ => ())).1
  simp at this
