-- Upstream: statements/mo-137201.lean (declaration OMA.S_mo_137201.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_137201
import Mathlib

open OMA.S_mo_137201

theorem OMA.solution : type_of% @OMA.S_mo_137201.main := by
  refine ⟨fun C _ X Y f g h1 h2 => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [CategoryTheory.Category.assoc]
    rw [h2]
  · simp only [CategoryTheory.Category.assoc]
    rw [h1]
  · simp only [CategoryTheory.Category.assoc]
    exact h1
  · exact h1
  · simp only [CategoryTheory.Category.assoc]
    exact h2
  · exact h2
  · exact ⟨CategoryTheory.Limits.IsInitial.ofUniqueHom (fun j => CategoryTheory.homOfLE (Fin.zero_le j)) (fun _ _ => Subsingleton.elim _ _)⟩
  · exact ⟨CategoryTheory.Limits.IsTerminal.ofUniqueHom (fun j => CategoryTheory.homOfLE (Fin.le_last j)) (fun _ _ => Subsingleton.elim _ _)⟩
