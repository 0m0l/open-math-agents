import OMAStatements.S_mo_335201
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_335201.main := by

  intro A B _ s d₀ d₁ ba bb h0 h1 hs hb a b
  have h := hb (d₀ a) b
  rw [hs, hs, h0, h0, h1] at h
  simpa using h
