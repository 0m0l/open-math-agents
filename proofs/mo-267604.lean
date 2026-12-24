import OMAStatements.S_mo_267604
open OMA.S_mo_267604
instance (b : Bool) (I : Finset (Fin 8)) : Decidable (extensionIndep b I) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))
theorem OMA.solution : type_of% @OMA.S_mo_267604.main := by
  have fc (b) : ∀ F ∈ forbidden b, F.card = 3 := by cases b <;> simp [forbidden]
  have fo (b) : ∀ F ∈ forbidden b, ∀ G ∈ forbidden b, F ≠ G → (F ∩ G).card ≤ 1 := by cases b <;> simp [forbidden]
  have A (b) (I J : Finset (Fin 8)) (hI : extensionIndep b I) (hJ : extensionIndep b J) (hlt : I.card < J.card) : ∃ e ∈ J, e ∉ I ∧ extensionIndep b (insert e I) := by
    have ok e (he : e ∈ J) (hne : e ∉ I) : insert e I ⊆ ground b ∧ (insert e I).card ≤ 3 :=
      ⟨Finset.insert_subset_iff.2 ⟨hJ.1 he, hI.1⟩, Finset.card_insert_of_notMem hne ▸ hlt.trans_le hJ.2.1⟩
    obtain ⟨e, he, hne⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    by_cases hbad : insert e I ∈ forbidden b
    · obtain ⟨f, hf, hnf⟩ := Finset.not_subset.1 (show ¬ J ⊆ insert e I from fun h => hJ.2.2 (Finset.eq_of_subset_of_card_le h (by rwa [Finset.card_insert_of_notMem hne]) ▸ hbad))
      have hnfI : f ∉ I := fun h => hnf (Finset.mem_insert_of_mem h)
      refine ⟨f, hf, hnfI, (ok f hf hnfI).1, (ok f hf hnfI).2, fun hfBad => ?_⟩
      have := fc b _ hbad
      have := fo b _ hbad _ hfBad fun h => hnf (h ▸ Finset.mem_insert_self f I)
      have := Finset.card_le_card (Finset.subset_inter (Finset.subset_insert e I) (Finset.subset_insert f I))
      rw [Finset.card_insert_of_notMem hne] at *
      omega
    · exact ⟨e, he, hne, (ok e he hne).1, (ok e he hne).2, hbad⟩
  let M (b : Bool) : IndepMatroid (Fin 8) := IndepMatroid.ofFinset (ground b : Set (Fin 8)) (extensionIndep b) (by cases b <;> decide)
    (fun {I J} hJ hIJ => ⟨hIJ.trans hJ.1, (Finset.card_le_card hIJ).trans hJ.2.1, fun h => hJ.2.2 (Finset.eq_of_subset_of_card_le hIJ ((fc b I h).symm ▸ hJ.2.1) ▸ h)⟩)
    (fun {I J} => A b I J) (fun {I} h => Finset.coe_subset.2 h.1)
  have E (b) (I : Finset (Fin 8)) : (M b).matroid.Indep I ↔ extensionIndep b I := by
    rw [IndepMatroid.matroid_indep_iff]; apply IndepMatroid.ofFinset_indep
  refine ⟨(M false).matroid, (M true).matroid, rfl, rfl, E false, E true, ?_⟩
  rintro ⟨P, hL, hR⟩
  have hb (b) : P.restrict (ground b) = (M b).matroid := by cases b; exacts [hL, hR]
  have up (b) (I : Finset (Fin 8)) (hi : extensionIndep b I) : P.Indep I := (Matroid.restrict_indep_iff.1 ((hb b).symm ▸ (E b I).2 hi)).1
  have dn (b) (I : Finset (Fin 8)) (hs : I ⊆ ground b) (hi : ¬ extensionIndep b I) : ¬ P.Indep I := fun h => hi ((E b I).1 (hb b ▸ Matroid.restrict_indep_iff.2 ⟨h, Finset.coe_subset.2 hs⟩))
  have R (a c : Fin 8) (hac : a ≠ c) (I : Finset (Fin 8)) (hI : I.card = 3) (hS : I ⊆ {a, c, 6, 7}) (hp : P.Indep ↑({a, c} : Finset (Fin 8))) (hl : ¬ P.Indep ↑({6, a, c} : Finset (Fin 8))) (hr : ¬ P.Indep ↑({7, a, c} : Finset (Fin 8))) : ¬ P.Indep I := fun hi => by
    obtain ⟨e, he, hnot, heI⟩ := hp.augment_finset hi (by simp [hac, hI])
    have := hS he
    simp only [Finset.mem_insert, Finset.mem_singleton] at this hnot
    rcases this with rfl | rfl | rfl | rfl
    · exact hnot (.inl rfl)
    · exact hnot (.inr rfl)
    · exact hl (by simpa only [Finset.coe_insert] using heI)
    · exact hr (by simpa only [Finset.coe_insert] using heI)
  have h1 I hc hs := R 0 1 (by decide) I hc hs (up false {0, 1} (by decide)) (dn false {6, 0, 1} (by decide) (by decide)) (dn true {7, 0, 1} (by decide) (by decide))
  have h2 I hc hs := R 2 3 (by decide) I hc hs (up false {2, 3} (by decide)) (dn false {6, 2, 3} (by decide) (by decide)) (dn true {7, 2, 3} (by decide) (by decide))
  have hxy : ¬ P.Indep ↑({6, 7} : Finset (Fin 8)) := fun h => by
    obtain ⟨e, he, _, heI⟩ := h.augment_finset (up false {0, 1, 2} (by decide)) (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact h1 {0, 6, 7} (by decide) (by decide) (by simpa only [Finset.coe_insert] using heI)
    · exact h1 {1, 6, 7} (by decide) (by decide) (by simpa only [Finset.coe_insert] using heI)
    · exact h2 {2, 6, 7} (by decide) (by decide) (by simpa only [Finset.coe_insert] using heI)
  obtain ⟨e, he, hnot, heI⟩ := (up false {6, 4} (by decide)).augment_finset (up true {7, 4, 5} (by decide)) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact hxy (heI.subset (by simpa only [← Finset.coe_insert] using (Finset.coe_subset.mpr (by decide : ({6, 7} : Finset (Fin 8)) ⊆ {7, 6, 4}))))
  · exact hnot (by simp)
  · exact dn false {5, 6, 4} (by decide) (by decide) (by simpa only [Finset.coe_insert] using heI)
