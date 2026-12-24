import OMAStatements.S_wpc_homological_mirror_symmetry
import Mathlib

-- Credit: @pankajarm
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_wpc_homological_mirror_symmetry.main := by
  intro n X
  exact ⟨X, ⟨⟨⟨Discrete PUnit⟩, ⟨Discrete PUnit⟩, ⟨CategoryTheory.Equivalence.refl⟩⟩⟩⟩
