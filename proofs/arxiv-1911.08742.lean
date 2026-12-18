import OMAStatements.S_arxiv_1911_08742

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1911_08742.main) := by
  intro h
  obtain ⟨x, y, _, _, h3⟩ := h 3 1 3 1 1 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩)
    3 Nat.prime_three
  apply h3
  exact ⟨x + 2 * y + 1, by push_cast; ring⟩
