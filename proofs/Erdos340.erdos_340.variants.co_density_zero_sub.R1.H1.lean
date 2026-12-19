import OMAReductions.R_Erdos340_erdos_340_variants_co_density_zero_sub_R1

theorem OMA.solution : OMA.R_Erdos340_erdos_340_variants_co_density_zero_sub_R1.H1 := by
  classical
  intro hK
  let P : ℕ → Prop := fun n =>
    ∀ i d : ℕ, 1 ≤ d → Finset.greedySidon (i + d) ≠ Finset.greedySidon i + n
  let S : Set ℕ := {n : ℕ | 1 ≤ n ∧ P n}
  refine ⟨S, ?_, ?_⟩
  · simp only [Set.HasDensity, Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio]
    rw [Metric.tendsto_atTop]
    intro ε hε
    let K : ℕ := Nat.floor (1 / ε) + 1
    have hK_ge : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
    have hK_gt : (1 : ℝ) / ε < (K : ℝ) := by
      dsimp only [K]
      push_cast
      exact Nat.lt_floor_add_one (1 / ε)
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hinv_lt : (1 : ℝ) / (K : ℝ) < ε := by
      rw [div_lt_iff₀ hK_pos]
      have h1 : 1 < (K : ℝ) * ε := by
        have := (div_lt_iff₀ hε).mp hK_gt
        linarith
      linarith
    obtain ⟨N₀, hN₀⟩ := hK K hK_ge
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hN_ge : N ≥ N₀ := le_trans (le_max_left _ _) hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : 1 ≤ N := le_trans (le_max_right _ _) hN
      positivity
    have hset_eq : S ∩ Set.Iio N = ↑((Finset.Ico 1 N).filter P) := by
      ext n
      simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_Ico]
      tauto
    have hcard_eq : (S ∩ Set.Iio N).ncard = ((Finset.Ico 1 N).filter P).card := by
      rw [hset_eq, Set.ncard_coe_finset]
    have hbound_nat : K * (S ∩ Set.Iio N).ncard ≤ N := by
      rw [hcard_eq]
      convert hN₀ N hN_ge
    have hbound_real : (K : ℝ) * ((S ∩ Set.Iio N).ncard : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hbound_nat
    have hdiv_le : ((S ∩ Set.Iio N).ncard : ℝ) / (N : ℝ) ≤ 1 / (K : ℝ) := by
      rw [div_le_div_iff₀ hN_pos hK_pos]
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    exact lt_of_le_of_lt hdiv_le hinv_lt
  · intro n hn
    rw [Set.mem_compl_iff] at hn
    by_cases hn0 : n = 0
    · subst hn0
      have h0 : (0 : ℕ) = Finset.greedySidon 0 - Finset.greedySidon 0 := (Nat.sub_self _).symm
      rw [h0]
      exact Set.sub_mem_sub (Set.mem_range_self 0) (Set.mem_range_self 0)
    · have h1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hnotP : ¬ P n := fun hP => hn ⟨h1, hP⟩
      dsimp only [P] at hnotP
      push Not at hnotP
      obtain ⟨i, d, _, hid⟩ := hnotP
      have hsub : n = Finset.greedySidon (i + d) - Finset.greedySidon i := by omega
      rw [hsub]
      exact Set.sub_mem_sub (Set.mem_range_self (i + d)) (Set.mem_range_self i)
