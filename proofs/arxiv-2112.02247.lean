import OMAStatements.S_arxiv_2112_02247

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_02247.main := by
  intro a b γ _ hcont hend hdisjoint t ht x y hxy
  rcases eq_or_lt_of_le hxy with rfl | hxy
  · exact le_rfl
  change γ x t ≤ γ y t
  by_contra horder
  have hdiff : ContinuousOn (fun s => γ y s - γ x s) (Set.Icc t b) :=
    ((hcont y).sub (hcont x)).mono (Set.Icc_subset_Icc_left ht.1)
  have hzero : (0 : ℝ) ∈ Set.Ioo (γ y t - γ x t) (γ y b - γ x b) :=
    ⟨sub_neg.mpr (lt_of_not_ge horder), by simpa only [hend] using sub_pos.mpr hxy⟩
  obtain ⟨s, hs, heq⟩ := intermediate_value_Ioo ht.2 hdiff hzero
  exact hdisjoint y x hxy.ne' s ⟨ht.1.trans_lt hs.1, hs.2⟩ (sub_eq_zero.mp heq)
