import OMAStatements.S_arxiv_2607_06247

open OMA.S_arxiv_2607_06247

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06247.main := by
  refine fun _ τ => ⟨fun h i j hij hi _ => ?_, fun h ⟨a, b, c, hab, hbc, hcb, hba⟩ => ?_⟩
  · by_contra hle
    unfold IsLRMax at hi
    push Not at hi
    obtain ⟨a, hai, ha⟩ := hi
    exact h ⟨a, i, j, hai, hij, (not_lt.1 hle).lt_of_ne (τ.injective.ne hij.ne'), ha.lt_of_ne (τ.injective.ne hai.ne')⟩
  · exact lt_asymm hcb (h b c hbc (fun hm => lt_asymm hba (hm a hab))
      (fun hm => lt_asymm hcb (hm b hbc)))
