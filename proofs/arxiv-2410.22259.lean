import OMAStatements.S_arxiv_2410_22259
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_22259.main := by
  unfold OMA.S_arxiv_2410_22259.reflectionA OMA.S_arxiv_2410_22259.reflectionB OMA.S_arxiv_2410_22259.discrClass
  refine ⟨⟨1, 0, by decide⟩, ⟨0, 1, by decide⟩, ⟨0, 1, by decide⟩, ⟨1, 0, by decide⟩, ?_⟩
  decide
