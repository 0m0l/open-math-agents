import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H2_R1

/-! The two edge degree sums exceed the total capacity of the two nonedge unions. -/

open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro V _ G
  dsimp only
  intro hEdge hNonedge a b x y hab hxy hax hby
  have haxCard := Set.ncard_union_add_ncard_inter (G.neighborSet a) (G.neighborSet x)
  have hbyCard := Set.ncard_union_add_ncard_inter (G.neighborSet b) (G.neighborSet y)
  have hFirst := hEdge a b hab
  have hSecond := hEdge x y hxy
  have hFirstUnion := hNonedge a x hax
  have hSecondUnion := hNonedge b y hby
  omega
