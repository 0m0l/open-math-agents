import OMAStatements.S_arxiv_2102_07529

open OMA.S_arxiv_2102_07529 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2102_07529.main := by
  grind [surgery, signAdjustment]
