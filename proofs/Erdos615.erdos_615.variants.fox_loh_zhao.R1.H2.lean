import OMAReductions.R_Erdos615_erdos_615_variants_fox_loh_zhao_R1

open Finset SimpleGraph

theorem OMA.solution : OMA.R_Erdos615_erdos_615_variants_fox_loh_zhao_R1.H2 := by
  intro m G hG n hmn
  classical
  let f : Fin m ↪ Fin n := Fin.castLEEmb hmn
  refine ⟨G.map f, ?_, ?_, by rw [edgeSet_map, Set.ncard_image_of_injective _ f.sym2Map.injective]⟩
  · rcases isEmpty_or_nonempty (Fin m) with h | h
    · rw [show G.map f = ⊥ by ext; simp]; exact cliqueFree_bot (by norm_num)
    · simpa
  obtain ⟨s, hs⟩ := (G.map f).exists_isNIndepSet_indepNum
  rw [← hs.card_eq]
  calc s.card ≤ ((s.preimage f f.injective.injOn).map f ∪ (univ.map f)ᶜ).card := by
        refine card_le_card fun w hw => ?_
        rcases em (w ∈ Set.range f) with ⟨a, rfl⟩ | h
        exacts [mem_union_left _ (mem_map_of_mem f (mem_preimage.2 hw)), mem_union_right _ (by simpa using h)]
    _ ≤ _ := (card_union_le _ _).trans (add_le_add (by rw [card_map]; exact IsIndepSet.card_le_indepNum fun u hu v hv huv hadj => hs.isIndepSet (by simpa using hu) (by simpa using hv) (f.injective.ne huv) (map_adj_apply.2 hadj)) (by rw [card_compl, card_map]; simp))
