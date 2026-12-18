import OMAStatements.S_arxiv_2105_04237
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_04237.main := by
  intro C _ _ _ _
  exact ⟨CategoryTheory.BraidedCategory.rightRigidCategoryOfLeftRigidCategory⟩
