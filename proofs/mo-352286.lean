import OMAStatements.S_mo_352286
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352286.main) := by
  intro h
  obtain ⟨n, s, ⟨e⟩⟩ := h 0 1 ⟨1, by simp [OMA.S_mo_352286.totalChernPoint]⟩
  have := e.finrank_eq
  simp [Module.finrank_prod] at this
