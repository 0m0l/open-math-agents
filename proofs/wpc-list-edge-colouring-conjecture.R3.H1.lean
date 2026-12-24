import OMAReductions.R_wpc_list_edge_colouring_conjecture_R3

-- Credit: @Cameron-Lyons
-- Step H1 of @KOTATOYADA's reduction of the list edge-colouring conjecture.
-- If Hall fails on the incident edges, delete the colours seen by a deficient
-- family. The remaining palette loses more edges than colours.

open Finset

theorem OMA.solution : OMA.R_wpc_list_edge_colouring_conjecture_R3.H1 := by
  classical
  intro E S L D
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    intro hne hsup hle
    let T := S.filter (fun e => (L e ∩ D).Nonempty)
    have hT : T.Nonempty := by
      obtain ⟨a, ha⟩ := hne
      obtain ⟨e, he, hea⟩ := mem_biUnion.mp (hsup ha)
      exact ⟨e, mem_filter.mpr ⟨he, a, mem_inter.mpr ⟨hea, ha⟩⟩⟩
    let M : T → Finset ℕ := fun e => L e.val ∩ D
    by_cases hall : ∀ X : Finset T, X.card ≤ (X.biUnion M).card
    · obtain ⟨g, hg, hmem⟩ := (all_card_le_biUnion_card_iff_exists_injective M).mp hall
      let c : E → ℕ := fun e => if h : e ∈ T then g ⟨e, h⟩ else 0
      have hc (e : E) (he : e ∈ T) : c e = g ⟨e, he⟩ := dif_pos he
      refine ⟨T, hT, filter_subset _ _, c, ?_, ?_⟩
      · intro a ha b hb heq
        rw [hc a ha, hc b hb] at heq
        exact congrArg Subtype.val (hg heq)
      · intro e he
        rw [hc e he]
        obtain ⟨ha, hb⟩ := mem_inter.mp (hmem ⟨e, he⟩)
        refine ⟨ha, fun f hf hf' hc' => hf' ?_⟩
        exact mem_filter.mpr ⟨hf, _, mem_inter.mpr ⟨hc', hb⟩⟩
    · push Not at hall
      obtain ⟨X, hX⟩ := hall
      let C := X.biUnion M
      let U := X.image Subtype.val
      have hUT : U ⊆ T := by
        intro e he
        obtain ⟨u, _, rfl⟩ := mem_image.mp he
        exact u.property
      have hU : U.card = X.card := card_image_of_injective _ Subtype.val_injective
      have hUX : X.card ≤ T.card := hU ▸ card_le_card hUT
      change C.card < X.card at hX
      change T.card ≤ D.card at hle
      have hne' := sdiff_nonempty_of_card_lt_card (show C.card < D.card by omega)
      have hlt : D \ C ⊂ D := by
        obtain ⟨u, hu⟩ := card_pos.mp (show 0 < X.card by omega)
        obtain ⟨a, ha⟩ := (mem_filter.mp u.property).2
        refine ⟨sdiff_subset, fun h => ?_⟩
        exact (mem_sdiff.mp (h (mem_inter.mp ha).2)).2 (mem_biUnion.mpr ⟨u, hu, ha⟩)
      refine ih (D \ C) hlt hne' (Subset.trans sdiff_subset hsup) ?_
      have hsub : S.filter (fun e => (L e ∩ (D \ C)).Nonempty) ⊆ T \ U := by
        intro e he
        obtain ⟨hs, a, ha⟩ := mem_filter.mp he
        obtain ⟨haL, haD⟩ := mem_inter.mp ha
        obtain ⟨had, hac⟩ := mem_sdiff.mp haD
        refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hs, a, mem_inter.mpr ⟨haL, had⟩⟩, ?_⟩
        intro heU
        obtain ⟨u, hu, rfl⟩ := mem_image.mp heU
        exact hac (mem_biUnion.mpr ⟨u, hu, mem_inter.mpr ⟨haL, had⟩⟩)
      have hCD : C ⊆ D := by
        intro a ha
        obtain ⟨u, _, hu⟩ := mem_biUnion.mp ha
        exact (mem_inter.mp hu).2
      apply (card_le_card hsub).trans
      rw [card_sdiff_of_subset hUT, card_sdiff_of_subset hCD]
      omega
