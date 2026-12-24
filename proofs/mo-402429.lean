import OMAStatements.S_mo_402429
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402429.main := by
  intro a b c d e f Q
  refine ⟨fun t x y z => by simp only [Q]; ring, ?_, ?_⟩
  · intro h
    have := h 1 0 0 0 (Or.inl rfl)
    simp only [Q] at this
    linarith
  · intro h s x y z _
    simp only [Q]
    linear_combination (2*s) * h
