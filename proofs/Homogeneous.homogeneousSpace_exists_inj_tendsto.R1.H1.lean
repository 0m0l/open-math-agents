import OMAReductions.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R1

open Filter Topology in
theorem OMA.solution : OMA.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R1.H1 := by
  classical
  intro X t hX h3 h4 h5 ⟨x, hx⟩
  have := not_finite_iff_infinite.1 hX
  obtain ⟨a, ha⟩ := exists_nhds_ne_neBot X
  obtain ⟨f, hf⟩ := h5.exists_equiv x a
  have : (𝓝 a).IsCountablyGenerated := by
    rw [← hf, ← f.map_nhds_eq]
    infer_instance
  obtain ⟨s, hs⟩ := exists_seq_tendsto (𝓝[≠] a)
  have hK : {k | ∀ j < k, s j ≠ s k}.Infinite := fun hK => by
    obtain ⟨n, hn⟩ := ((hs.mono_right (nhdsNE_le_cofinite a)).eventually (hK.image s).compl_mem_cofinite).exists
    have h : ∃ k, s k = s n := ⟨n, rfl⟩
    exact hn ⟨_, fun j hj e => Nat.find_min h hj (e.trans (Nat.find_spec h)), Nat.find_spec h⟩
  obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop (Nat.frequently_atTop_iff_infinite.2 hK)
  exact ⟨s ∘ φ, .of_lt_imp_ne fun m n h => hP n (φ m) (hφ h), a, (hs.mono_right nhdsWithin_le_nhds).comp hφ.tendsto_atTop⟩
