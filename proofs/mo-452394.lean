import OMAStatements.S_mo_452394
import Mathlib

open CategoryTheory in
/-- The right Kan extension functor along `i` exists because `C` has small limits, and it is right adjoint to restriction. -/
theorem OMA.solution : type_of% @OMA.S_mo_452394.main := by
  intro J K C _ _ _ _ i
  exact ⟨i.ran, ⟨i.ranAdjunction C⟩⟩
