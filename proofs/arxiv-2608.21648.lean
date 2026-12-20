import OMAStatements.S_arxiv_2608_21648

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_21648.main := by
  intro X _ _ _ f ⟨K, hK, hlt, hdist⟩
  have hc : ContractingWith ⟨K, hK⟩ f := ⟨by exact_mod_cast hlt, LipschitzWith.of_dist_le_mul hdist⟩
  exact ⟨hc.fixedPoint f, hc.fixedPoint_isFixedPt, fun _ hy => hc.fixedPoint_unique hy⟩
