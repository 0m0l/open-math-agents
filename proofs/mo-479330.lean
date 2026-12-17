import OMAStatements.S_mo_479330
import Mathlib

open CategoryTheory
theorem OMA.solution : type_of% @OMA.S_mo_479330.main := by
  intro C _ D _ F G adj₁ adj₂ h
  have e : adj₁ = adj₂ := Adjunction.ext h
  subst e
  exact ⟨rfl, rfl⟩
