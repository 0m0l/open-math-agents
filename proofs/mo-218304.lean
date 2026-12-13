import OMAStatements.S_mo_218304
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_218304.main := by
  intro p _ F a h
  obtain ⟨z, hz, hz2, -⟩ := hensels_lemma h
  exact ⟨z, hz, hz2⟩
