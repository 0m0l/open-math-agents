import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H2_R1

/-! Count the two-element neighbors of a block by the weight of its incident pairs. -/

-- Credit: @AlexZander-666
-- Uses neighbor_rank_sum_eq from the merged reduction
-- Erdos19.erdos_19.variants.large_n.R1.H2.R1 by @mucoucah (Apache-2.0).

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H2_R1.H2 := by
  classical
  intro n K hsize hpair S hSK hdeg A hA htwo
  let T := (S.erase A).filter fun B => (A ∩ B).Nonempty
  let N := (K.erase A).filter fun B => (A ∩ B).Nonempty
  have hsub : T ⊆ N := by
    intro B hB
    obtain ⟨he, hm⟩ := mem_filter.mp hB
    obtain ⟨hne, hBS⟩ := mem_erase.mp he
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hSK hBS⟩, hm⟩
  have hbudget : ∑ B ∈ T, (B.card - 1) ≤ 2 * (n - 2) := calc
    _ ≤ ∑ B ∈ N, (B.card - 1) := sum_le_sum_of_subset hsub
    _ = _ := by
      simpa only [htwo] using
        OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1.neighbor_rank_sum_eq hpair (hSK hA)
  have hcharge : 2 * T.card ≤ (∑ B ∈ T, (B.card - 1)) + (T.filter fun B => B.card = 2).card := calc
    _ = ∑ _B ∈ T, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ B ∈ T, ((B.card - 1) + if B.card = 2 then 1 else 0) := by
      apply sum_le_sum
      intro B hB
      have hmin := hsize B (mem_of_mem_erase (mem_filter.mp (hsub hB)).1)
      split <;> omega
    _ = _ := by rw [sum_add_distrib, Finset.card_filter]
  have hcount : n ≤ T.card := hdeg A hA
  have hAn : 2 ≤ n := by simpa [htwo] using card_le_univ A
  have hfour : 4 ≤ (T.filter fun B => B.card = 2).card := by omega
  simpa only [T, filter_filter] using (show 2 ≤ 4 by decide).trans hfour
