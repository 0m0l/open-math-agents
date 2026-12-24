import OMAStatements.S_arxiv_1912_10385

open OMA.S_arxiv_1912_10385 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1912_10385.main := by
  intro ι _ parent sA sP rank h1 h2 h3
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fintype.card_prod, Fintype.card_fin]
  rw [mul_comm]
  congr 1
  have e1 := h1 i
  have e2 := h2 i
  have e3 := h3 i
  rcases hp : parent i with _ | p
  · simp [previous, width, hp] at e1 e3 ⊢
    omega
  · have e4 := h2 p
    simp [previous, width, hp] at e1 e3 ⊢
    omega
