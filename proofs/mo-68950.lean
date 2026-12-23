import OMAStatements.S_mo_68950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_68950.main := by
  intro K V _ _ _
  exact ⟨_, ⟨Module.Basis.ofVectorSpace K V⟩⟩
