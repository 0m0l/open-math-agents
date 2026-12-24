import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Apply the deletion budget to an independent set of size one or two. -/

open scoped BigOperators
open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ G R W x y t s e q
  dsimp only
  intro hW hind hx hy hr hlo hhi hcut
  have hm : (R \ (↑W : Set V)).ncard = R.ncard - W.card := by
    rw [Set.ncard_sdiff hW, Set.ncard_coe_finset]
  have hsize : max x y ≤ (R \ (↑W : Set V)).ncard := by
    apply max_le
    · omega
    · omega
  have hml : (R \ (↑W : Set V)).ncard ≤ x+y := by omega
  have hEmpty : (G.induce (↑W : Set V)).edgeSet = ∅ := by
    apply SimpleGraph.edgeSet_eq_empty.mpr
    apply SimpleGraph.eq_bot_iff_forall_not_adj.mpr
    intro i j h
    have hne : (i : V) ≠ (j : V) := fun heq => (G.induce (↑W : Set V)).irrefl (Subtype.ext heq ▸ h)
    exact hind i.property j.property hne h
  simpa only [hEmpty, Set.ncard_empty, Nat.mul_zero, Nat.add_zero, hm] using hcut hsize hml
