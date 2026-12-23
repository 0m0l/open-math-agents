import OMAReductions.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1
import Mathlib
open Finset

theorem OMA.solution : OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1.H2 := by
  intro B
  induction B using induction_on_max with
  | empty => simp
  | insert M s hM ih =>
    intro r hr
    have hMs : M ∉ s := fun h => (hM M h).false
    rw [card_insert_of_notMem hMs] at hr ⊢
    obtain hrs | rfl : r ≤ s.card ∨ r = s.card + 1 := by omega
    · obtain ⟨T, hT, hm⟩ := exists_max_image _ (∑ x ∈ ·, x) (powersetCard_nonempty.2 hrs)
      rw [mem_powersetCard] at hT
      have hMT : M ∉ T := fun h => hMs (hT.1 h)
      have hd : Disjoint ((s.powersetCard r).image (∑ x ∈ ·, x)) (T.image (M + ∑ x ∈ T, x - ·)) := by
        simp only [disjoint_iff_ne, forall_mem_image]
        intro U hU t ht
        have := hm U hU
        have := hM t (hT.1 ht)
        omega
      have := (card_union_of_disjoint hd).symm.trans_le (card_le_card (union_subset
        (image_subset_image (powersetCard_mono (subset_insert M s)))
        (image_subset_iff.2 fun t ht => mem_image.2 ⟨(insert M T).erase t, mem_powersetCard.2
          ⟨(erase_subset _ _).trans (insert_subset_insert _ hT.1), by simp [hMT, ht, hT.2]⟩,
          Nat.eq_sub_of_add_eq ((sum_erase_add _ _ (mem_insert_of_mem ht)).trans (sum_insert hMT))⟩)))
      rw [card_image_of_injOn (s := T), hT.2] at this
      · rw [Nat.sub_add_comm hrs, mul_add_one]
        have := ih r hrs
        omega
      · intro a ha b hb hab
        have := hM a (hT.1 ha)
        have := hM b (hT.1 hb)
        beta_reduce at hab
        omega
    · simp [hMs]
