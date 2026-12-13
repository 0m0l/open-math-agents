import OMAStatements.S_mo_438524
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_438524.main := by
  intro p hp
  haveI := Fact.mk hp
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  exact ⟨g, hg⟩
