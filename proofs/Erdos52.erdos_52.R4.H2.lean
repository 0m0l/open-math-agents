import OMAReductions.R_Erdos52_erdos_52_R4

-- Credit: @Deldor14

open Finset
open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos52_erdos_52_R4.H2 := by
  intro A hA
  let P := A.filter fun x => 0 < x
  let N := A.filter fun x => x < 0
  have hp : P ⊆ A := filter_subset _ _
  have hn : N ⊆ A := filter_subset _ _
  have bound : A.card ≤ P.card + N.card + 1 := by
    have sub : A ⊆ insert 0 (P ∪ N) := by
      intro x hx
      rcases lt_trichotomy x 0 with h | h | h
      · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hx, h⟩))
      · exact h.symm ▸ mem_insert_self _ _
      · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hx, h⟩))
    have := card_le_card sub
    have := card_insert_le (0 : ℤ) (P ∪ N)
    have := card_union_le P N
    omega
  by_cases h : N.card ≤ P.card
  · refine ⟨P, fun b hb => (mem_filter.mp hb).2, ?_, card_le_card (add_subset_add hp hp),
      card_le_card (mul_subset_mul hp hp)⟩
    exact_mod_cast (show A.card ≤ 3 * P.card by omega)
  · refine ⟨-N, ?_, ?_, ?_, ?_⟩
    · intro b hb
      obtain ⟨x, hx, rfl⟩ := mem_neg.mp hb
      exact neg_pos.mpr (mem_filter.mp hx).2
    · rw [card_neg]
      exact_mod_cast (show A.card ≤ 3 * N.card by omega)
    · have sub : -N + -N ⊆ -(A + A) := by
        intro z hz
        obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
        obtain ⟨u, hu, rfl⟩ := mem_neg.mp hx
        obtain ⟨v, hv, rfl⟩ := mem_neg.mp hy
        exact mem_neg.mpr ⟨u + v, add_mem_add (hn hu) (hn hv), by ring⟩
      exact (card_le_card sub).trans_eq (card_neg _)
    · apply card_le_card
      intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp hz
      obtain ⟨u, hu, rfl⟩ := mem_neg.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_neg.mp hy
      rw [neg_mul_neg]
      exact mul_mem_mul (hn hu) (hn hv)
