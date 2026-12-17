import OMAStatements.S_arxiv_1910_06843
import Mathlib

open Set

 theorem OMA.solution : type_of% @OMA.S_arxiv_1910_06843.main := by
  intro a d μ α hμ hα
  ext p
  simp [OMA.S_arxiv_1910_06843.withRectangle]
  grind
