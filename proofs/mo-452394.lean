import OMAStatements.S_mo_452394
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_452394.main := by
  intro J K C _ _ _ _ i
  exact ⟨i.ran, ⟨i.ranAdjunction C⟩⟩
