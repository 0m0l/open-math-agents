import OMAStatements.S_mo_259540

open Finset OMA.S_mo_259540

theorem OMA.solution : type_of% @OMA.S_mo_259540.main := by
  intro N _ k σ
  let all := (univ : Finset (Fin N)).powersetCard k
  let seen := univ.image (window σ k)
  refine ⟨all \ seen, ?_, ?_, ?_⟩
  · intro s hs
    exact (mem_powersetCard.mp (mem_sdiff.mp hs).1).2
  · intro j hj
    exact (mem_sdiff.mp hj).2 (mem_image_of_mem _ (mem_univ j))
  · have htotal : all.card = N.choose k := by simp [all]
    have hseen : seen.card ≤ N := by
      simpa using (card_image_le (f := window σ k) (s := univ))
    have hle : all ⊆ (all \ seen) ∪ seen := by
      intro s hs
      by_cases h : s ∈ seen
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hs,h⟩)
    calc
      N.choose k = all.card := htotal.symm
      _ ≤ _ := card_le_card hle
      _ ≤ _ := card_union_le _ _
      _ ≤ _ := Nat.add_le_add_left hseen _
