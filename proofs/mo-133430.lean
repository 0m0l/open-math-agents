import OMAStatements.S_mo_133430

open OMA.S_mo_133430

theorem OMA.solution : type_of% @OMA.S_mo_133430.main := by
  intro V G h
  exact ⟨h.connected, h.isAcyclic⟩
