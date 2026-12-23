import OMAStatements.S_arxiv_2207_09757

open OMA.S_arxiv_2207_09757

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2207_09757.main) := by
  intro h
  have h1 := h 0 2 (by decide) 1 (by decide)
  norm_num [L, Finset.prod_range_succ] at h1
