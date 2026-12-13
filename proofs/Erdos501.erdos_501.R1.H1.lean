import OMAReductions.R_Erdos501_erdos_501_R1

theorem OMA.solution : OMA.R_Erdos501_erdos_501_R1.H1 := by
  classical
  intro hopen A hA_bdd hA_vol
  have hex : ∀ x : ℝ, ∃ R : ℝ, ∃ U : Set ℝ,
      IsOpen U ∧ A x ⊆ U ∧ U ⊆ Set.Ioo (-R) R ∧ MeasureTheory.volume U < 1 := by
    intro x
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : ℝ)).mp (hA_bdd x)
    have hvol : MeasureTheory.volume (A x) < 1 := hA_vol x
    obtain ⟨V, hAV, hVopen, hVlt⟩ := Set.exists_isOpen_lt_of_lt (A x) 1 hvol
    refine ⟨r, V ∩ Set.Ioo (-r) r, hVopen.inter isOpen_Ioo, ?_, Set.inter_subset_right, ?_⟩
    · intro y hy
      refine ⟨hAV hy, ?_⟩
      have hball : y ∈ Metric.ball (0 : ℝ) r := hr hy
      rw [Real.ball_eq_Ioo] at hball
      simpa using hball
    · exact lt_of_le_of_lt (MeasureTheory.measure_mono Set.inter_subset_left) hVlt
  choose R U hU_open hAU hU_sub hU_vol using hex
  obtain ⟨f, hf_inj, hf_ind⟩ := hopen U R hU_open hU_sub hU_vol
  refine ⟨Set.range f, Set.infinite_range_of_injective hf_inj, ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  have hij : i ≠ j := fun h => hne (congrArg f h)
  exact fun hmem => hf_ind i j hij (hAU (f j) hmem)
