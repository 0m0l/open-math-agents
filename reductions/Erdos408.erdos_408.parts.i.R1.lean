import FormalConjectures.ErdosProblems.«408»

-- Reduction Erdos408.erdos_408.parts.i.R1 of Erdos Problem 408 (part i)
-- Credit: @green-notes
-- Decomposes the existence of a distribution function for f(n)/log(n) into existence of natural densities at all rational thresholds (H1) and Pillai's linear-in-log upper bound on f(n) (H2, a known theorem).

namespace OMA.R_Erdos408_erdos_408_parts_i_R1

open Filter
open scoped Topology

private lemma partialDensity_mono {A B : Set ℕ} (h : A ⊆ B) (b : ℕ) :
    A.partialDensity Set.univ b ≤ B.partialDensity Set.univ b := by
  unfold Set.partialDensity
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hfin : ((B ∩ Set.univ) ∩ Set.Iio b).Finite :=
    (Set.finite_Iio b).subset Set.inter_subset_right
  exact Nat.cast_le.mpr (Set.ncard_le_ncard
    (Set.inter_subset_inter_left _ (Set.inter_subset_inter_left _ h)) hfin)

def H1 : Prop :=
  ∀ q : ℚ, ∃ d : ℝ, {n : ℕ | (Erdos408.f n : ℝ) / Real.log n ≤ (q : ℝ)}.HasDensity d

def H2 : Prop :=
  ∃ M : ℝ, ∀ n : ℕ, 2 ≤ n → (Erdos408.f n : ℝ) ≤ M * Real.log n

theorem main : H1 → H2 → type_of% @Erdos408.erdos_408.parts.i := by
  intro h1 h2
  let S : ℝ → Set ℕ := fun x => {n : ℕ | (Erdos408.f n : ℝ) / Real.log n ≤ x}
  have hS_mono : ∀ {x y : ℝ}, x ≤ y → S x ⊆ S y := fun hxy _ hn => le_trans hn hxy
  let g : ℚ → ℝ := fun q => Classical.choose (h1 q)
  have hg : ∀ q : ℚ, (S (q : ℝ)).HasDensity (g q) := fun q => Classical.choose_spec (h1 q)
  have hg_mono : Monotone g := fun q₁ q₂ hq =>
    Set.HasDensity.mono (hS_mono (Rat.cast_le.mpr hq)) (hg q₁) (hg q₂)
  have hg_nonneg : ∀ q : ℚ, 0 ≤ g q := fun q => Set.HasDensity.nonneg (hg q)
  let E : ℝ → Set ℝ := fun c => {y : ℝ | ∃ q : ℚ, c ≤ (q : ℝ) ∧ y = g q}
  have hE_ne : ∀ c : ℝ, (E c).Nonempty := fun c => by
    obtain ⟨q, hq⟩ := exists_rat_gt c
    exact ⟨g q, q, le_of_lt hq, rfl⟩
  have hE_bdd : ∀ c : ℝ, BddBelow (E c) := fun c =>
    ⟨0, fun y hy => by rcases hy with ⟨q, _, rfl⟩; exact hg_nonneg q⟩
  let F : ℝ → ℝ := fun c => sInf (E c)
  have hF_mono : Monotone F := fun c₁ c₂ hle =>
    csInf_le_csInf (hE_bdd c₁) (hE_ne c₂) (fun y ⟨q, hq, hy⟩ => ⟨q, le_trans hle hq, hy⟩)
  have hF_rat : ∀ q : ℚ, F (q : ℝ) = g q := fun q => by
    apply le_antisymm
    · exact csInf_le (hE_bdd (q : ℝ)) ⟨q, le_rfl, rfl⟩
    · refine le_csInf (hE_ne (q : ℝ)) (fun y ⟨r, hqr, hy⟩ => ?_)
      rw [hy]
      exact hg_mono (Rat.cast_le.mp hqr)
  have hF_bot : Tendsto F atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with c hc
    obtain ⟨q, hcq, hq0⟩ := exists_rat_btwn hc
    have hSq : S (q : ℝ) = ∅ := by
      ext n
      simp only [S, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have hdiv : 0 ≤ (Erdos408.f n : ℝ) / Real.log n :=
        div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg n)
      linarith
    have hgq : g q = 0 := by
      have h0 : (S (q : ℝ)).HasDensity 0 := by rw [hSq]; exact Set.HasDensity.empty
      exact tendsto_nhds_unique (hg q) h0
    have hFc0 : F c = 0 := by
      apply le_antisymm
      · calc F c ≤ g q := csInf_le (hE_bdd c) ⟨q, le_of_lt hcq, rfl⟩
          _ = 0 := hgq
      · exact le_csInf (hE_ne c) (fun y ⟨r, _, hy⟩ => hy ▸ hg_nonneg r)
    exact hFc0.symm
  have hF_top : Tendsto F atTop (𝓝 1) := by
    obtain ⟨M, hM⟩ := h2
    let M' : ℝ := max M 0
    have hbound : ∀ n : ℕ, (Erdos408.f n : ℝ) / Real.log n ≤ M' := fun n => by
      by_cases hn : 2 ≤ n
      · have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        have hfn : (Erdos408.f n : ℝ) ≤ M' * Real.log n := by
          calc (Erdos408.f n : ℝ) ≤ M * Real.log n := hM n hn
            _ ≤ M' * Real.log n := mul_le_mul_of_nonneg_right (le_max_left M 0) (le_of_lt hlog)
        exact (div_le_iff₀ hlog).mpr hfn
      · have hn01 : n = 0 ∨ n = 1 := by omega
        rcases hn01 with rfl | rfl
        · simp [M']
        · simp [M']
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop M'] with c hc
    have hFc1 : F c = 1 := by
      have hEq1 : ∀ y ∈ E c, y = 1 := fun y ⟨q, hcq, hy⟩ => by
        rw [hy]
        have hSq : S (q : ℝ) = Set.univ := by
          ext n
          simp only [S, Set.mem_setOf_eq, Set.mem_univ, iff_true]
          exact le_trans (hbound n) (le_trans (le_of_lt hc) hcq)
        have h1d : (S (q : ℝ)).HasDensity 1 := by
          rw [hSq]
          exact Set.HasDensity.univ_nat_hasDensity_one
        exact tendsto_nhds_unique (hg q) h1d
      apply le_antisymm
      · obtain ⟨y, hy⟩ := hE_ne c
        calc F c ≤ y := csInf_le (hE_bdd c) hy
          _ = 1 := hEq1 y hy
      · exact le_csInf (hE_ne c) (fun y hy => le_of_eq (hEq1 y hy).symm)
    exact hFc1.symm
  refine ⟨F, hF_mono, hF_bot, hF_top, ?_⟩
  intro c hc_cont
  rw [Set.HasDensity, Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hc_cont (ε / 2) hε2
  obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (sub_lt_self c hδ)
  obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (lt_add_of_pos_right c hδ)
  have hFq₁ : |F (q₁ : ℝ) - F c| < ε / 2 := by
    have hd : dist (q₁ : ℝ) c < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    simpa [Real.dist_eq] using hcont hd
  have hFq₂ : |F (q₂ : ℝ) - F c| < ε / 2 := by
    have hd : dist (q₂ : ℝ) c < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    simpa [Real.dist_eq] using hcont hd
  rw [hF_rat q₁, abs_lt] at hFq₁
  rw [hF_rat q₂, abs_lt] at hFq₂
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hg q₁) (ε / 2) hε2
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hg q₂) (ε / 2) hε2
  refine ⟨max N₁ N₂, fun b hb => ?_⟩
  have h1b := hN₁ b (le_trans (le_max_left N₁ N₂) hb)
  have h2b := hN₂ b (le_trans (le_max_right N₁ N₂) hb)
  rw [Real.dist_eq, abs_lt] at h1b h2b
  have hlo : (S (q₁ : ℝ)).partialDensity Set.univ b ≤ (S c).partialDensity Set.univ b :=
    partialDensity_mono (hS_mono (le_of_lt hq₁_hi)) b
  have hhi : (S c).partialDensity Set.univ b ≤ (S (q₂ : ℝ)).partialDensity Set.univ b :=
    partialDensity_mono (hS_mono (le_of_lt hq₂_lo)) b
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.R_Erdos408_erdos_408_parts_i_R1
