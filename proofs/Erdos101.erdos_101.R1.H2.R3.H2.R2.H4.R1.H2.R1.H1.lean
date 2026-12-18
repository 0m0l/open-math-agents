import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R1_H2_R1

-- Step Erdos101.erdos_101.R1.H2.R3.H2.R2.H4.R1.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R3.H2.R2.H4.R1.H2.R1
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R1_H2_R1_H1

open EuclideanGeometry 
open scoped BigOperators Classical

/-! Opus-D (@dogaozden) helper lemmas: four-point line counting. -/

theorem leaf : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R1_H2_R1.H1
  intro W1 W2 W3 h12 h13 h23
  have hd : Disjoint (W1 ∪ W2) W3 := Finset.disjoint_union_left.mpr ⟨h13, h23⟩
  first
    | rw [Finset.card_union_of_disjoint hd, Finset.card_union_of_disjoint h12]
    | rw [Finset.card_union_eq_card_add_card.mpr hd, Finset.card_union_eq_card_add_card.mpr h12]

end ODStep_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R1_H2_R1.H1 := ODStep_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R1_H2_R1_H1.leaf
