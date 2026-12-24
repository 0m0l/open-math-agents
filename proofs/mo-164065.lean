import OMAStatements.S_mo_164065
import Mathlib.RingTheory.Localization.Finiteness

theorem OMA.solution : type_of% @OMA.S_mo_164065.main := by
  intro A _ s hs h
  constructor
  intro I
  apply Ideal.fg_of_localizationSpan (s : Set A) hs
  intro f
  letI := h f.val f.property
  exact IsNoetherian.noetherian _
