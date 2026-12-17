import OMAStatements.S_mo_370503
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370503.main) := by
  intro h
  have h1 := h 0 1 (Or.inl rfl) 1 0
  simp [OMA.S_mo_370503.f] at h1
