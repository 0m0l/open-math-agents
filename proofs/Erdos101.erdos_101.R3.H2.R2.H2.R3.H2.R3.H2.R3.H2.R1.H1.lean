import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R3_H2_R1
import Mathlib

-- Credit: The counting argument adapts @weed1231's proof in PR #89194 for
-- Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R3.H2.R1.H1.
-- Every quadruple of points in B determines at most one intersection
-- of the two distinct lines it spans.

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R3_H2_R1.H1 := by
  intro T B hW
  classical
  let P : ℝ² × ℝ² × ℝ² × ℝ² → Finset ℝ² := fun q => (T \ B).filter (fun p =>
    line[ℝ, q.1, q.2.1] ≠ line[ℝ, q.2.2.1, q.2.2.2] ∧
      p ∈ line[ℝ, q.1, q.2.1] ∧ p ∈ line[ℝ, q.2.2.1, q.2.2.2])
  have hsub : T \ B ⊆ (B ×ˢ B ×ˢ B ×ˢ B).biUnion P := by
    intro p hp
    obtain ⟨a, ha, b, hb, c, hc, d, hd, -, -, hne, h1, h2⟩ := hW p hp
    refine Finset.mem_biUnion.mpr ⟨(a, b, c, d), ?_, ?_⟩
    · simp only [Finset.mem_product]
      exact ⟨ha, hb, hc, hd⟩
    · exact Finset.mem_filter.mpr ⟨hp, hne, h1, h2⟩
  have hone : ∀ q, (P q).card ≤ 1 := by
    intro q
    rw [Finset.card_le_one]
    intro p hp p' hp'
    simp only [P, Finset.mem_filter] at hp hp'
    obtain ⟨-, hne, h1, h2⟩ := hp
    obtain ⟨-, -, h1', h2'⟩ := hp'
    by_contra hpp
    exact hne ((affineSpan_pair_eq_of_mem_of_mem_of_ne h1 h1' hpp).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne h2 h2' hpp))
  calc (T \ B).card ≤ ((B ×ˢ B ×ˢ B ×ˢ B).biUnion P).card := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ B ×ˢ B ×ˢ B ×ˢ B, (P q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ B ×ˢ B ×ˢ B ×ˢ B, 1 := Finset.sum_le_sum (fun q _ => hone q)
    _ = B.card ^ 4 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_product, Finset.card_product,
        Finset.card_product]
      ring
