import OMAReductions.R_Green7_green_7_variants_positive_density_R1

open Nat Set Filter

theorem OMA.solution :
    OMA.R_Green7_green_7_variants_positive_density_R1.H1 := by
  intro hcore a ha
  obtain ⟨m, hm1, hm⟩ := hcore a ha
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hfreq : ∃ᶠ N : ℕ in atTop, 1 / (m : ℝ) ≤ (Set.range a).partialDensity Set.univ N := by
    rw [Filter.frequently_atTop]
    intro N₀
    obtain ⟨N, hN0, hN1, hbound⟩ := hm N₀
    refine ⟨N, hN0, ?_⟩
    unfold Set.partialDensity
    simp only [Set.inter_univ, Set.univ_inter]
    have hIio : (Set.Iio N).ncard = N := by
      have heq : Set.Iio N = ((Finset.range N : Finset ℕ) : Set ℕ) := by
        ext x; simp
      rw [heq, Set.ncard_coe_finset, Finset.card_range]
    rw [hIio]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    rw [div_le_div_iff₀ hm_pos hN_pos, one_mul, mul_comm]
    exact_mod_cast hbound
  have hle : 1 / (m : ℝ) ≤ Set.upperDensity (Set.range a) := by
    unfold Set.upperDensity
    exact Filter.le_limsup_of_frequently_le hfreq
      (Filter.isBoundedUnder_of ⟨1, fun N => Set.partialDensity_le_one _ _ N⟩)
  exact lt_of_lt_of_le (by positivity) hle
