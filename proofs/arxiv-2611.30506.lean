import OMAStatements.S_arxiv_2611_30506

-- For n = 2, ell = 3 the claimed dimension 2! exceeds finrank of the ambient space Index 2 3 -> C,
-- which is the card of Index 2 3 (only (1,1)), computed by decide.
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2611_30506.main) := fun h =>
  absurd ((h 2 3 two_pos le_rfl).symm.trans_le (Submodule.finrank_le _)) (by simp; decide)
