import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H2_R1

/-! Round the cut after setting the weights of the pinned vertices to one. -/

open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H2_R1.H2 := by
  classical
  intro V _ G
  dsimp only
  intro hFail col root w hBox hMass
  by_contra! hCost
  let f (v : V) : ℚ :=
    if (G.neighborSet v).ncard = 0 ∨ (∃ u, root = some u ∧ G.Adj u v) then 1 else w (col v)
  have hWeights (v : V) : 0 ≤ f v ∧ f v ≤ 1 := by
    dsimp only [f]
    split_ifs
    · norm_num
    · exact hBox (col v)
  obtain ⟨S, hSize, hEdge⟩ := fractional_sparse_half G f hWeights hMass hCost
  exact (not_lt_of_ge hEdge) (hFail S hSize)
