import OMAStatements.S_mo_366715
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_366715.main := by
  intro p hp h2
  haveI := Fact.mk hp
  exact FiniteField.exists_nonsquare (by rwa [ZMod.ringChar_zmod_n])
