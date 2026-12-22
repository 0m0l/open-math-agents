import OMAStatements.S_mo_451314

open Set

theorem OMA.solution : type_of% @OMA.S_mo_451314.main := by
  intro L _
  constructor
  · intro h A hbot hA
    obtain ⟨C, hCA, hCc, hCs⟩ := (h A).1
    refine hCc.mono ?_
    intro a ha
    by_contra haC
    apply hbot
    have h2 : a ⊓ sSup C = ⊥ := by
      rw [inf_sSup_eq]
      apply iSup₂_eq_bot.mpr
      intro c hc
      have hne : a ≠ c := fun e => haC (e ▸ hc)
      exact (hA ha (hCA hc) hne).eq_bot
    have : a = ⊥ := by
      calc a = a ⊓ sSup A := (inf_eq_left.mpr (le_sSup ha)).symm
        _ = a ⊓ sSup C := by rw [hCs]
        _ = ⊥ := h2
    exact this ▸ ha
  · intro hccc
    have hsup : ∀ S : Set L, ∃ C ⊆ S, C.Countable ∧ sSup C = sSup S := by
      intro S
      obtain ⟨A, hAmax⟩ := zorn_subset
        {A : Set L | A ⊆ {b | b ≠ ⊥ ∧ ∃ s ∈ S, b ≤ s} ∧ A.PairwiseDisjoint id} (by
        intro c hc hch
        refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
        · rintro x ⟨s, hs, hxs⟩; exact (hc hs).1 hxs
        · rintro x ⟨sx, hsx, hxs⟩ y ⟨sy, hsy, hys⟩ hxy
          obtain rfl | hne := eq_or_ne sx sy
          · exact (hc hsx).2 hxs hys hxy
          rcases hch hsx hsy hne with h | h
          · exact (hc hsy).2 (h hxs) hys hxy
          · exact (hc hsx).2 hxs (h hys) hxy)
      obtain ⟨⟨hAP, hAd⟩, hAm⟩ := hAmax
      have hAc : A.Countable := hccc A (fun h => (hAP h).1 rfl) hAd
      choose! f hfS hfle using fun a (ha : a ∈ A) => (hAP ha).2
      refine ⟨f '' A, ?_, hAc.image f, ?_⟩
      · rintro _ ⟨a, ha, rfl⟩; exact hfS a ha
      · apply le_antisymm (sSup_le_sSup (by rintro _ ⟨a, ha, rfl⟩; exact hfS a ha))
        apply sSup_le
        intro s hs
        by_contra hsx
        have hb : s ⊓ (sSup (f '' A))ᶜ ≠ ⊥ := fun h => hsx (disjoint_compl_right_iff.mp (disjoint_iff.mpr h))
        have hdis : ∀ a ∈ A, Disjoint a (s ⊓ (sSup (f '' A))ᶜ) := by
          intro a ha
          have : a ≤ sSup (f '' A) := (hfle a ha).trans (le_sSup ⟨a, ha, rfl⟩)
          exact Disjoint.mono_left this (disjoint_compl_right.mono_right inf_le_right)
        have hnot : s ⊓ (sSup (f '' A))ᶜ ∉ A := fun hm => hb (by simpa using hdis _ hm)
        have hins : insert (s ⊓ (sSup (f '' A))ᶜ) A ∈
            {A : Set L | A ⊆ {b | b ≠ ⊥ ∧ ∃ s ∈ S, b ≤ s} ∧ A.PairwiseDisjoint id} := by
          refine ⟨Set.insert_subset ⟨hb, s, hs, inf_le_left⟩ hAP, ?_⟩
          refine hAd.insert ?_
          intro j hj _; exact (hdis j hj).symm
        exact hnot (hAm hins (Set.subset_insert _ _) (Set.mem_insert _ _))
    refine fun S => ⟨hsup S, ?_⟩
    obtain ⟨C, hCS, hCc, hCs⟩ := hsup (compl '' S)
    refine ⟨compl '' C, ?_, hCc.image _, ?_⟩
    · rintro _ ⟨c, hc, rfl⟩
      obtain ⟨s, hs, rfl⟩ := hCS hc
      simpa using hs
    · apply compl_injective
      rw [compl_sInf', compl_sInf', Set.image_image]
      simpa using hCs
