import OMAReductions.R_Erdos501_erdos_501_R1

theorem OMA.solution : OMA.R_Erdos501_erdos_501_R1.H1 := by
  intro hopen A hA_bdd hA_vol
  have hex : ∀ x : ℝ, ∃ R : ℝ, ∃ U : Set ℝ,
      IsOpen U ∧ A x ⊆ U ∧ U ⊆ Set.Ioo (-R) R ∧ MeasureTheory.volume U < 1 := by
    intro x
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : ℝ)).mp (hA_bdd x)
    obtain ⟨V, hAV, hVopen, hVlt⟩ := Set.exists_isOpen_lt_of_lt (A x) 1 (hA_vol x)
    exact ⟨r, V ∩ Set.Ioo (-r) r, hVopen.inter isOpen_Ioo,
      fun y hy => ⟨hAV hy, by simpa [Real.ball_eq_Ioo] using hr hy⟩, Set.inter_subset_right,
      (MeasureTheory.measure_mono Set.inter_subset_left).trans_lt hVlt⟩
  choose R U hU_open hAU hU_sub hU_vol using hex
  obtain ⟨f, hf_inj, hf_ind⟩ := hopen U R hU_open hU_sub hU_vol
  refine ⟨Set.range f, Set.infinite_range_of_injective hf_inj, ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  exact fun hmem => hf_ind i j (fun h => hne (congrArg f h)) (hAU (f j) hmem)
