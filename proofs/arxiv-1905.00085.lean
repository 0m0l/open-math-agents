import OMAStatements.S_arxiv_1905_00085

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_00085.main := by
  intro n κ
  rw [sq (∑ i, κ i ^ 2), Finset.sum_mul_sum]
  ring
