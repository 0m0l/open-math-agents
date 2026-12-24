import OMAStatements.S_mo_456404
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_456404.main := by
  intro k x y
  simp only [OMA.S_mo_456404.pairing, OMA.S_mo_456404.reflect]
  refine ⟨by ring, by simp, by simp, by simp, by simp⟩
