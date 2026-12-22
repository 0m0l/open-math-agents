import OMAStatements.S_mo_442137
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_442137.main := by
  intro A B f
  exact ⟨⟨(Set.image_preimage (f := f)).adjunction⟩, ⟨(Set.preimage_kernImage (f := f)).adjunction⟩⟩
