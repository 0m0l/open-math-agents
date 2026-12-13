import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1_H2_R1_H2_R1

/- The ordered-pair count from reduction #268702. Each pair of different points
   determines the line that contributed it to the union. -/

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1_H2_R1_H2_R1.H2 := by
  intro W A lines rich
  let pairs (L : AffineSubspace ℝ ℝ²) := (W.filter (fun p => p ∈ L)).offDiag
  have determines : ∀ L ∈ A, ∀ z ∈ pairs L, line[ℝ, z.1, z.2] = L := by
    intro L hL z hz
    obtain ⟨p, q, _, rfl⟩ := lines L hL
    obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hz
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne (mem_filter.mp hx).2 (mem_filter.mp hy).2 hne
  have disj : (A : Set _).PairwiseDisjoint pairs := by
    intro L hL M hM hne
    exact disjoint_left.mpr fun z hz hz' =>
      hne ((determines L hL z hz).symm.trans (determines M hM z hz'))
  have count {α : Type} (s : Finset α) : s.offDiag.card = s.card * (s.card - 1) := by
    rw [offDiag_card, Nat.mul_sub, Nat.mul_one]
  calc
    12 * A.card = ∑ _L ∈ A, 12 := by simp [Nat.mul_comm]
    _ ≤ ∑ L ∈ A, (pairs L).card := by
      refine sum_le_sum fun L hL => ?_
      unfold pairs
      rw [count]
      exact Nat.mul_le_mul (rich L hL) (Nat.sub_le_sub_right (rich L hL) 1)
    _ = (A.biUnion pairs).card := (card_biUnion disj).symm
    _ ≤ W.offDiag.card := card_le_card (biUnion_subset.mpr fun L _ =>
      offDiag_mono (filter_subset _ W))
    _ = W.card * (W.card - 1) := count W

