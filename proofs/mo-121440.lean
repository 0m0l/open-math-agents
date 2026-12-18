import OMAStatements.S_mo_121440
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_121440.main := by
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp
  · rintro ⟨e⟩
    have h := e.finrank_eq
    simp at h
