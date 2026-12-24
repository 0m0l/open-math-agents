import OMAStatements.S_mo_211839
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_211839.main := by
  intro a b c ha hb hc
  refine ⟨![0,1,0,-c/a], ![0,0,a,b], ?_, ?_⟩
  · intro s t h
    have h1 := h 1
    have h2 := h 2
    simp at h1 h2
    exact ⟨h1, by simpa [h1, ha] using h2⟩
  · simp
    field_simp
