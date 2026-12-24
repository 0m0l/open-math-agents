import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R2
open Finset

-- Step Erdos101.erdos_101.R1.H2.R1.H1.R2.H1.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H2.R1.H1.R2.H1.R2
-- Credit: @davidtorcivia
-- The pairs counted lie in (B × S) ∪ (S × B) ∪ diagonal(S).

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R2.H2 := by
  classical
  intro S B _
  refine (card_le_card (t := (B ×ˢ S) ∪ (S ×ˢ B) ∪ S.diag) ?_).trans ?_
  · rintro ⟨a, b⟩ hv
    rcases mem_filter.mp hv with ⟨hv1, h⟩
    rw [mem_product] at hv1
    simp only [mem_union, mem_product, mem_diag]
    rcases h with h | h | h
    · exact Or.inl (Or.inl ⟨h, hv1.2⟩)
    · exact Or.inl (Or.inr ⟨hv1.1, h⟩)
    · exact Or.inr ⟨hv1.1, h⟩
  · refine (card_union_le _ _).trans ?_
    refine (Nat.add_le_add_right (card_union_le _ _) _).trans ?_
    rw [card_product, card_product, diag_card]
    apply le_of_eq
    ring
