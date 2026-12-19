import OMAStatements.S_mo_235103

theorem OMA.solution : type_of% @OMA.S_mo_235103.main := by
  intro f a b hab hf hfa
  constructor
  · intro hn t ht
    by_contra! hft
    have H := intermediate_value_Icc' ht.1 (hf.mono (Set.Icc_subset_Icc_right ht.2))
    obtain ⟨s, hs, hfs⟩ := H (show 0 ∈ Set.Icc (f t) (f a) from ⟨hft,hfa.le⟩)
    exact hn s ⟨hs.1, hs.2.trans ht.2⟩ hfs
  · exact fun hp t ht => ne_of_gt (hp t ht)
