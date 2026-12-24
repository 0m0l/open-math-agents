import OMAStatements.S_mo_333645

-- Take C of maximal size with pairwise disjoint translates c+T (Set.PairwiseDisjoint);
-- maximality gives univ ⊆ C + (T - T), then Finset.card_add_le and Finset.card_sub_le.
open Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_333645.main := by
  intro G _ _ _ T p ε ⟨a, ha⟩ _ hn hm
  classical
  obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image {C : Finset G | (C : Set G).PairwiseDisjoint fun c => T.image (c + ·)} Finset.card ⟨∅, by simp⟩
  simp only [Finset.mem_filter_univ] at hC hmax
  refine ⟨C, hC, (Finset.card_le_card fun x _ => ?_).trans (Finset.card_add_le.trans (Nat.mul_le_mul_left _ (Finset.card_sub_le.trans (sq _).ge))), fun c _ => by simp [← Finset.compl_filter]; linarith [Finset.sum_compl_add_sum T p]⟩
  by_contra h
  simp [Finset.mem_add, Finset.mem_sub] at h
  exact (hmax _ (Finset.coe_insert x C ▸ hC.insert fun d hd _ => Finset.disjoint_left.2 fun y hy hy' => by simp at hy hy'; exact h d hd _ hy' _ hy (by abel))).not_gt (Finset.card_lt_card (Finset.ssubset_insert fun hx => h x hx a ha a ha (by simp)))
