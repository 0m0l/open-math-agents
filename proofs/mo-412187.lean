import OMAStatements.S_mo_412187

open OMA.S_mo_412187
open CategoryTheory CategoryTheory.Limits Opposite

theorem OMA.solution : type_of% @OMA.S_mo_412187.main := by
  intro C _ _ _ A B Z
  constructor
  · intro f g
    dsimp [Span.comp, inward, outward]
    exact ⟨Iso.refl _, by simp⟩
  · intro f g
    dsimp [Span.comp, inward, outward]
    exact ⟨pushoutIsoUnopPullback f g, by simp⟩
