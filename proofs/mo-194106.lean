import OMAStatements.S_mo_194106
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_194106.main := by
  refine ⟨⟨AddCommGrpCat.adj⟩, CategoryTheory.Abelian.DoldKan.equivalence, ⟨?_⟩⟩
  exact (AddCommGrpCat.adj.whiskerRight SimplexCategoryᵒᵖ).comp
    CategoryTheory.Abelian.DoldKan.equivalence.toAdjunction
