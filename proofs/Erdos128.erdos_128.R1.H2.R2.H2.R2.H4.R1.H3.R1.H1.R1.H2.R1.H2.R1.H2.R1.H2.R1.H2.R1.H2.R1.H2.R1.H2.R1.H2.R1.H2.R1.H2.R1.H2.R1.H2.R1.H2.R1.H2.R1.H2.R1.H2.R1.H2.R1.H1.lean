import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Partition the other vertices into neighbors and nonneighbors. -/

open scoped BigOperators
open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ G _ P p hp
  let _ := Classical.decEq V
  let Q := P.filter (Gᶜ.Adj p)
  let D := P.filter (G.Adj p)
  change #Q = #P - 1 - (G.neighborSet p ∩ (↑P : Set V)).ncard
  have hD : (↑D : Set V) = G.neighborSet p ∩ ↑P := by
    ext q
    simp [D, SimpleGraph.mem_neighborSet, and_comm]
  have hcover : Q ∪ D = P.erase p := by
    ext q
    simp only [Q, D, mem_union, mem_filter, mem_erase, SimpleGraph.compl_adj]
    constructor
    · rintro (⟨hq, hne, _⟩ | ⟨hq, hadj⟩)
      · exact ⟨Ne.symm hne, hq⟩
      · exact ⟨hadj.ne.symm, hq⟩
    · intro ⟨hne, hq⟩
      by_cases hadj : G.Adj p q
      · exact Or.inr ⟨hq, hadj⟩
      · exact Or.inl ⟨hq, Ne.symm hne, hadj⟩
  have hdis : Disjoint Q D := by
    refine disjoint_left.mpr ?_
    intro q hq hqd
    exact (mem_filter.mp hq).2.2 (mem_filter.mp hqd).2
  have hcard := card_union_of_disjoint hdis
  rw [hcover, card_erase_of_mem hp, ← Set.ncard_coe_finset D, hD] at hcard
  omega
