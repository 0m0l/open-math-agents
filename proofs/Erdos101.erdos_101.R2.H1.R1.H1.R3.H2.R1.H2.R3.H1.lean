import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R3

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R1.H2.R3
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R3_H1

open EuclideanGeometry 
open scoped BigOperators Classical

/-! Opus-D (@dogaozden) helper lemmas: four-point line counting. -/

theorem leaf : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R3.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R3.H1
  intro W A c hc
  let alive : Finset (AffineSubspace ℝ ℝ²) → Finset ℝ² :=
    fun B => W.filter (fun p => ∃ L ∈ B, p ∈ L)
  have key : ∀ n : ℕ, ∀ B : Finset (AffineSubspace ℝ ℝ²), B.card ≤ n →
      ∃ A' ⊆ B, (B.card : ℝ) - c * W.card * (alive B).card ≤ A'.card ∧
        ∀ L ∈ A', ∀ p ∈ W, p ∈ L → c * (W.card : ℝ) ≤ ((A'.filter (fun L' => p ∈ L')).card : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro B hB
      have hB0 : B = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hB0
      refine ⟨∅, subset_refl _, ?_, ?_⟩
      · have : 0 ≤ c * (W.card : ℝ) * ((alive ∅).card : ℝ) := by positivity
        simp only [Finset.card_empty, Nat.cast_zero]
        linarith
      · intro L hL
        simp at hL
    | succ n ih =>
      intro B hB
      by_cases hg : ∀ L ∈ B, ∀ p ∈ W, p ∈ L →
          c * (W.card : ℝ) ≤ ((B.filter (fun L' => p ∈ L')).card : ℝ)
      · refine ⟨B, subset_refl _, ?_, hg⟩
        have : 0 ≤ c * (W.card : ℝ) * ((alive B).card : ℝ) := by positivity
        linarith
      · push_neg at hg
        obtain ⟨L, hL, p, hp, hpL, hlow⟩ := hg
        have hsplit : (B.filter (fun L' => p ∈ L')).card + (B.filter (fun L' => ¬ p ∈ L')).card =
            B.card := Finset.card_filter_add_card_filter_not _
        have hpos : 0 < (B.filter (fun L' => p ∈ L')).card :=
          Finset.card_pos.mpr ⟨L, Finset.mem_filter.mpr ⟨hL, hpL⟩⟩
        have hB1n : (B.filter (fun L' => ¬ p ∈ L')).card ≤ n := by omega
        obtain ⟨A', hA'1, hA'2, hA'3⟩ := ih _ hB1n
        have hpA : p ∈ alive B := Finset.mem_filter.mpr ⟨hp, L, hL, hpL⟩
        have halive : (alive (B.filter (fun L' => ¬ p ∈ L'))).card + 1 ≤ (alive B).card := by
          have hsub : alive (B.filter (fun L' => ¬ p ∈ L')) ⊆ (alive B).erase p := by
            intro q hq
            obtain ⟨hqW, L', hL', hqL'⟩ := Finset.mem_filter.mp hq
            have hL'B := (Finset.mem_filter.mp hL').1
            have hpL' := (Finset.mem_filter.mp hL').2
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hqW, L', hL'B, hqL'⟩⟩
            rintro rfl
            exact hpL' hqL'
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hpA] at h1
          have h2 := Finset.card_pos.mpr ⟨p, hpA⟩
          omega
        refine ⟨A', hA'1.trans (Finset.filter_subset _ _), ?_, hA'3⟩
        have h1 : ((B.filter (fun L' => p ∈ L')).card : ℝ) +
            ((B.filter (fun L' => ¬ p ∈ L')).card : ℝ) = B.card := by exact_mod_cast hsplit
        have h2 : ((alive (B.filter (fun L' => ¬ p ∈ L'))).card : ℝ) + 1 ≤ (alive B).card := by
          exact_mod_cast halive
        have h3 : 0 ≤ c * (W.card : ℝ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h2 h3]
  obtain ⟨A', hA', h1, h2⟩ := key A.card A le_rfl
  refine ⟨A', hA', ?_, h2⟩
  have h4 : ((alive A).card : ℝ) ≤ W.card := by exact_mod_cast Finset.card_filter_le _ _
  have h3 : 0 ≤ c * (W.card : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h4 h3]

end ODStep_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R3.H1 := ODStep_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R3_H1.leaf
