import OMAStatements.S_mo_412187
import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_412187

theorem OMA.solution : type_of% @OMA.S_mo_412187.main := by
  intro C _ _ _ A B Z
  refine ⟨fun f g => ⟨Iso.refl _, ?_, ?_⟩, fun f g => ⟨pushoutIsoUnopPullback f g, ?_, ?_⟩⟩
  all_goals simp [Span.comp, inward, outward]
