import OMAStatements.S_arxiv_2606_12482

open OMA.S_arxiv_2606_12482 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_12482.main := by
  intro X I G H G' H' _ _ _ _ _ _ _ _ _ M M' W _ _ g h F₀ F₁ c₀ c₁ hb ha hc
  obtain ⟨h1, h2, h3, h4⟩ := hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i x hi
    have := congrArg F₀ (h1 i x hi)
    simpa using this
  · intro i j k x hi hj hk
    have := congrArg F₀ (h2 i j k x hi hj hk)
    simpa [hb] using this
  · intro i j x hi hj
    have := h3 i j x hi hj
    exact ⟨by simpa using congrArg F₁ this.1, by simpa using congrArg F₁ this.2⟩
  · intro i j k l x hi hj hk hl
    have := congrArg F₁ (h4 i j k l x hi hj hk hl)
    simpa [ha] using this
