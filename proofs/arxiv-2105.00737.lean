import OMAStatements.S_arxiv_2105_00737

open OMA.S_arxiv_2105_00737

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_00737.main := by
  intro n m a b α κ t x y _ _ _ _ _ _
  have h : interaction n m a b α κ t x y m n = interaction n m a b α κ t x y n m := by
    funext modes
    unfold interaction
    ring
  dsimp only
  rw [h]
  simp
