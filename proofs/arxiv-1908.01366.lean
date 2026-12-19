import OMAStatements.S_arxiv_1908_01366
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_1908_01366.main := by
  intro P Q _ _ α
  exact ⟨CategoryTheory.Over.mapPullbackAdj _⟩
