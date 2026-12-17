import OMAStatements.S_mo_449997
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449997.main) := by
  intro h
  have h2 := (h 2 ⊥).mpr (by simp)
  have := h2 0 Fin.elim0 (fun i => i.elim0) (by simp)
  simp at this
