import OMAStatements.S_arxiv_2510_07939

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_07939.main := by
  intro n
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
  refine ⟨a, b, c, d, ?_⟩
  first
  | exact h
  | exact h.symm
