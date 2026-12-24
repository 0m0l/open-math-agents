import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H1_R1

-- Credit: @NathanNT
open Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H1_R1.H3 := by
  intro α β _ _ U G B blocks unique T ht
  classical
  let lost := G.filter (fun n => ¬ Disjoint (B n) T)
  -- A discarded block is specified by one exceptional vertex and
  -- any other vertex in the block. The order fixes their roles.
  have mark : ∀ n : lost, ∃ z : ↥(T ×ˢ U),
      z.val.1 ∈ B n ∧ z.val.2 ∈ B n ∧ z.val.1 ≠ z.val.2 := by
    intro n
    obtain ⟨ng, bad⟩ := mem_filter.mp n.property
    obtain ⟨x, xb, xt⟩ := not_disjoint_iff.mp bad
    obtain ⟨y, yb, yx⟩ := exists_mem_ne (blocks n ng).2 x
    exact ⟨⟨(x, y), mem_product.mpr ⟨xt, (blocks n ng).1 yb⟩⟩, xb, yb, yx.symm⟩
  choose f hf using mark
  have inj : Function.Injective f := by
    intro n m h
    obtain ⟨nx, ny, ne⟩ := hf n
    rw [h] at nx ny ne
    exact Subtype.ext (unique n (mem_filter.mp n.property).1 m (mem_filter.mp m.property).1
      _ nx _ ny ne (hf m).1 (hf m).2.1)
  have bound : lost.card ≤ 4 * U.card := by
    calc
      _ ≤ (T ×ˢ U).card := card_le_card_of_injective inj
      _ = T.card * U.card := card_product _ _
      _ ≤ _ := Nat.mul_le_mul_right _ ht
  exact (card_filter_add_card_filter_not (s := G) (fun n => Disjoint (B n) T)).symm.le.trans
    (Nat.add_le_add_left bound _)
