import OMAReductions.R_Erdos340_erdos_340_variants_sub_hasPosDensity_R1

-- Step Erdos340.erdos_340.variants.sub_hasPosDensity.R1.H2: hypothesis H2 of reduction Erdos340.erdos_340.variants.sub_hasPosDensity.R1
-- Credit: @AlexZander-666
-- H2 := (∀ᶠ n in cofinite, n ∈ Set.range Finset.greedySidon - Set.range Finset.greedySidon) →     Set.HasPosDensity (Set.range Finset.greedySidon - Set.range Finset.greedySidon)

theorem OMA.solution : OMA.R_Erdos340_erdos_340_variants_sub_hasPosDensity_R1.H2 := by
  suffices h : ∀ S : Set ℕ, Sᶜ.Finite → S.HasPosDensity by
    intro hD
    apply h
    exact Filter.eventually_cofinite.mp hD
  intro S hS
  refine ⟨1, one_pos, ?_⟩
  have hU := Set.HasDensity.univ_nat_hasDensity_one
  have hC := Nat.hasDensity_zero_of_finite hS
  unfold Set.HasDensity at hU hC ⊢
  have h := hU.sub hC
  rw [sub_zero] at h
  refine h.congr ?_
  intro b
  symm
  apply eq_sub_iff_add_eq.mpr
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter]
  rw [← add_div, ← Nat.cast_add, Set.inter_comm S, Set.inter_comm Sᶜ,
    ← Set.sdiff_eq, Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _ (Set.finite_Iio b)]
