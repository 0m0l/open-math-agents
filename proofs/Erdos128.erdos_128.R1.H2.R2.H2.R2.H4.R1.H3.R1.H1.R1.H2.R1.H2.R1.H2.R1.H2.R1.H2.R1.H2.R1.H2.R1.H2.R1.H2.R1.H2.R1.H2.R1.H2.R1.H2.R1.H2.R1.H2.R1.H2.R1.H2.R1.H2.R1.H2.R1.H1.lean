import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Sum the local nonedge counts using the degree-sum formula on the induced graph. -/

open scoped BigOperators
open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ G _ P
  classical
  let R := (↑P : Set V)
  let I := G.induce R
  let d (p : V) := (G.neighborSet p ∩ R).ncard
  change (∑ p ∈ P, (#P - 1 - d p)) = #P * (#P - 1) - 2 * I.edgeSet.ncard
  have hfilter (p : V) : d p = #(P.filter (G.Adj p)) := by
    have hset : (↑(P.filter (G.Adj p)) : Set V) = G.neighborSet p ∩ R := by
      ext q
      simp [R, SimpleGraph.mem_neighborSet, and_comm]
    rw [← Set.ncard_coe_finset, hset]
  have hbound (p : V) (hp : p ∈ P) : d p ≤ #P - 1 := by
    rw [hfilter, ← card_erase_of_mem hp]
    apply card_le_card
    intro q hq
    exact mem_erase.mpr ⟨(mem_filter.mp hq).2.ne.symm, (mem_filter.mp hq).1⟩
  have hdegrees : (∑ p ∈ P, d p) = 2 * I.edgeSet.ncard := by
    rw [← I.coe_edgeFinset, Set.ncard_coe_finset, ← I.sum_degrees_eq_twice_card_edges]
    rw [← Finset.sum_coe_sort P d]
    apply Finset.sum_congr rfl
    intro p _
    rw [hfilter, SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ P))]
    congr 1
    ext q
    simp only [mem_filter, mem_map, SimpleGraph.mem_neighborFinset,
      Function.Embedding.coe_subtype, Subtype.exists]
    constructor
    · rintro ⟨hq, ha⟩
      exact ⟨q, hq, ha, rfl⟩
    · rintro ⟨z, hz, ha, rfl⟩
      exact ⟨hz, ha⟩
  rw [Finset.sum_tsub_distrib P hbound, hdegrees]
  simp
