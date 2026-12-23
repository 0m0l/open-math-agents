import OMAStatements.S_mo_423839
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423839.main) := by
  intro h
  obtain ⟨a, b, hn⟩ := h 1 0 0 (by decide) (by decide) (by decide) (0, 0, 1) (by decide)
  simp at hn
