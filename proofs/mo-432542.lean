import OMAStatements.S_mo_432542
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_432542.main := by
  intro C _ I ⟨hI⟩
  refine ⟨Limits.IsInitial.ofUniqueHom (fun Y => ⟨hI.to Y.X, hI.hom_ext _ _⟩) ?_⟩
  intro Y g
  ext
  exact hI.hom_ext _ _
