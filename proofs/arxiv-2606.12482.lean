import OMAStatements.S_arxiv_2606_12482

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_12482.main := by
  intro X I G H G' H' _ _ _ _ _ _ _ _ _ M M' W _ _ g h F₀ F₁ c₀ c₁ hb ha ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i x hi
    simp [h1 i x hi]
  · intro i j k x hi hj hk
    have := congrArg F₀ (h2 i j k x hi hj hk)
    simpa [map_mul, hb] using this
  · intro i j x hi hj
    obtain ⟨a, b⟩ := h3 i j x hi hj
    simp [a, b]
  · intro i j k l x hi hj hk hl
    have := congrArg F₁ (h4 i j k l x hi hj hk hl)
    simpa [map_mul, ha] using this
