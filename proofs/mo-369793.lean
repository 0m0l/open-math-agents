import OMAStatements.S_mo_369793
import Mathlib

open OMA.S_mo_369793


theorem OMA.solution : type_of% @OMA.S_mo_369793.main := by
  intro X Y f g s
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := s
  simp only [step, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    subst h3 h4
    exact ⟨⟨rfl, rfl⟩, h1, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    subst h1 h2
    exact ⟨⟨h3, h4⟩, rfl, rfl⟩
