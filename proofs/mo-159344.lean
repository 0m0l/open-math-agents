import OMAStatements.S_mo_159344
import Mathlib
open OMA.S_mo_159344

theorem OMA.solution : type_of% @OMA.S_mo_159344.main := by
  intro C _ closed F
  constructor
  · rintro ⟨hf, allM⟩
    exact ⟨hf, fun M h => allM M (.single h)⟩
  · rintro ⟨hf, one⟩
    refine ⟨hf, ?_⟩
    intro M h
    induction h with
    | single s => exact one _ s
    | tail _ s ih => exact closed _ _ s ih
