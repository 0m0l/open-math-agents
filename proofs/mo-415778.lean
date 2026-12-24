import OMAStatements.S_mo_415778
import Mathlib

open groupCohomology CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_415778.main := by
  intro k G _ _ A _
  exact ⟨⟨H0IsoOfIsTrivial A⟩, ⟨H1IsoOfIsTrivial A⟩⟩
