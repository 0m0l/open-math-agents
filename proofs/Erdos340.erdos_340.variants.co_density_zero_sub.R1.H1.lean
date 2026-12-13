import OMAReductions.R_Erdos340_erdos_340_variants_co_density_zero_sub_R1

-- Step Erdos340.erdos_340.variants.co_density_zero_sub.R1.H1
-- Credit: @PhantasticUniverse

namespace Erdos340R1H1

open Filter
open scoped Pointwise Classical Topology

theorem co_density_zero_of_bound : OMA.R_Erdos340_erdos_340_variants_co_density_zero_sub_R1.H1 := by
  intro hbound
  let D : Set ℕ := Set.range Finset.greedySidon - Set.range Finset.greedySidon
  let S : Set ℕ := Dᶜ
  refine ⟨S, ?_, fun n hn => by simpa [S] using hn⟩
  rw [Set.HasDensity, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt ε⁻¹
  have hK1 : 1 ≤ K := by
    have : (0 : ℝ) < ε⁻¹ := inv_pos.mpr hε
    have : (0 : ℝ) < (K : ℝ) := this.trans hK
    have : 0 < K := by exact_mod_cast this
    omega
  obtain ⟨N₀, hN₀⟩ := hbound K hK1
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hsub : ((S ∩ Set.univ) ∩ Set.Iio N) ⊆
      (((Finset.Ico 1 N).filter (fun n =>
        ∀ i d : ℕ, 1 ≤ d → Finset.greedySidon (i + d) ≠ Finset.greedySidon i + n)) : Set ℕ) := by
    intro n hn
    simp only [Set.mem_inter_iff, Set.mem_univ, and_true, Set.mem_Iio] at hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
    have hn0 : n ≠ 0 := by
      rintro rfl
      apply hn.1
      refine ⟨Finset.greedySidon 0, ⟨0, rfl⟩, Finset.greedySidon 0, ⟨0, rfl⟩, ?_⟩
      simp
    refine ⟨⟨by omega, hn.2⟩, ?_⟩
    intro i d _ heq
    apply hn.1
    refine ⟨Finset.greedySidon (i + d), ⟨i + d, rfl⟩, Finset.greedySidon i, ⟨i, rfl⟩, ?_⟩
    dsimp only
    omega
  have hncard_le : ((S ∩ Set.univ) ∩ Set.Iio N).ncard ≤
      ((Finset.Ico 1 N).filter (fun n =>
        ∀ i d : ℕ, 1 ≤ d → Finset.greedySidon (i + d) ≠ Finset.greedySidon i + n)).card := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  have hdenom : (Set.univ ∩ Set.Iio N).ncard = N := by
    rw [Set.univ_inter]
    have hIio : Set.Iio N = (Finset.range N : Set ℕ) := by
      ext x; simp [Finset.mem_range]
    rw [hIio, Set.ncard_coe_finset, Finset.card_range]
  have hKN : K * ((S ∩ Set.univ) ∩ Set.Iio N).ncard ≤ N :=
    (Nat.mul_le_mul_left K hncard_le).trans (hN₀ N hNN₀)
  have hpd_nn : 0 ≤ S.partialDensity Set.univ N := by
    unfold Set.partialDensity
    positivity
  have hpd_le : S.partialDensity Set.univ N ≤ (K : ℝ)⁻¹ := by
    unfold Set.partialDensity
    rw [hdenom]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    rw [div_le_iff₀ hN_pos]
    have hKN_r : (K : ℝ) * (((S ∩ Set.univ) ∩ Set.Iio N).ncard : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hKN
    rw [inv_mul_eq_div, le_div_iff₀ hK_pos]
    linarith
  have hKinv_lt : (K : ℝ)⁻¹ < ε := by
    rw [inv_lt_comm₀ (by exact_mod_cast (by omega : 0 < K)) hε]
    exact hK
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hpd_nn]
  exact hpd_le.trans_lt hKinv_lt

end Erdos340R1H1

theorem OMA.solution : OMA.R_Erdos340_erdos_340_variants_co_density_zero_sub_R1.H1 :=
  Erdos340R1H1.co_density_zero_of_bound
