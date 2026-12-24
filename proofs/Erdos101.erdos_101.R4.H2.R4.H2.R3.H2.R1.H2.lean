import OMAReductions.R_Erdos101_erdos_101_R4_H2_R4_H2_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R3_H2_R1.H2 := by
  classical
  intro T X hXT hdeg
  let f0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun w => w 0
  let f1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun w => w 1
  let f2 : EuclideanSpace ℝ (Fin 2) → ℝ := fun w => w 1 / w 0
  let S : Finset (Finset (EuclideanSpace ℝ (Fin 2))) :=
    X.powerset.filter (fun P =>
      Set.InjOn f0 (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Set.InjOn f1 (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Set.InjOn f2 (P : Set (EuclideanSpace ℝ (Fin 2))))
  have hS : S.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset X), ?_⟩⟩
    simp [Set.InjOn]
  obtain ⟨P, hPS, hPmax⟩ := Finset.exists_max_image S Finset.card hS
  obtain ⟨hPsub, h0, h1, h2⟩ := Finset.mem_filter.mp hPS
  rw [Finset.mem_powerset] at hPsub
  refine ⟨P, hPsub, ?_, h0, h1, h2⟩
  let bad : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2)) := fun w =>
    X.filter (fun q => q 0 = w 0 ∨ q 1 = w 1 ∨ q 1 * w 0 = q 0 * w 1)
  have hXcov : X ⊆ P.biUnion bad := by
    intro q hqX
    rw [Finset.mem_biUnion]
    by_cases hqP : q ∈ P
    · refine ⟨q, hqP, Finset.mem_filter.mpr ⟨hqX, Or.inl rfl⟩⟩
    · have hnot : insert q P ∉ S := by
        intro hmem
        have hle := hPmax (insert q P) hmem
        rw [Finset.card_insert_of_notMem hqP] at hle
        omega
      have hsub_ins : insert q P ⊆ X := Finset.insert_subset_iff.mpr ⟨hqX, hPsub⟩
      have hfail : ¬ (Set.InjOn f0 (insert q P : Finset (EuclideanSpace ℝ (Fin 2))) ∧
          Set.InjOn f1 (insert q P : Finset (EuclideanSpace ℝ (Fin 2))) ∧
          Set.InjOn f2 (insert q P : Finset (EuclideanSpace ℝ (Fin 2)))) := by
        intro hok
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub_ins, hok⟩)
      have hex_inj : ∀ (f : EuclideanSpace ℝ (Fin 2) → ℝ),
          Set.InjOn f (P : Set (EuclideanSpace ℝ (Fin 2))) →
          ¬ Set.InjOn f (insert q P : Finset (EuclideanSpace ℝ (Fin 2))) →
          ∃ w ∈ P, f q = f w := by
        intro f hPinj hnotins
        by_contra hnone
        apply hnotins
        intro a ha b hb hab
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rcases ha with rfl | haP <;> rcases hb with rfl | hbP
        · rfl
        · exfalso; exact hnone ⟨b, hbP, hab⟩
        · exfalso; exact hnone ⟨a, haP, hab.symm⟩
        · exact hPinj haP hbP hab
      by_cases hf0 : Set.InjOn f0 (insert q P : Finset (EuclideanSpace ℝ (Fin 2)))
      · by_cases hf1 : Set.InjOn f1 (insert q P : Finset (EuclideanSpace ℝ (Fin 2)))
        · have hf2 : ¬ Set.InjOn f2 (insert q P : Finset (EuclideanSpace ℝ (Fin 2))) :=
            fun h => hfail ⟨hf0, hf1, h⟩
          obtain ⟨w, hwP, hw⟩ := hex_inj f2 h2 hf2
          have hq0 : q 0 ≠ 0 := (hdeg q hqX).1
          have hw0 : w 0 ≠ 0 := (hdeg w (hPsub hwP)).1
          have hmul : q 1 * w 0 = q 0 * w 1 := by
            have hdiv : q 1 / q 0 = w 1 / w 0 := hw
            field_simp [hq0, hw0] at hdiv
            linarith
          exact ⟨w, hwP, Finset.mem_filter.mpr ⟨hqX, Or.inr (Or.inr hmul)⟩⟩
        · obtain ⟨w, hwP, hw⟩ := hex_inj f1 h1 hf1
          exact ⟨w, hwP, Finset.mem_filter.mpr ⟨hqX, Or.inr (Or.inl hw)⟩⟩
      · obtain ⟨w, hwP, hw⟩ := hex_inj f0 h0 hf0
        exact ⟨w, hwP, Finset.mem_filter.mpr ⟨hqX, Or.inl hw⟩⟩
  have hbad_card : ∀ w ∈ P, (bad w).card ≤ 10 := by
    intro w hwP
    obtain ⟨_, hc0, hc1, hc2⟩ := hdeg w (hPsub hwP)
    have hsub : bad w ⊆ T.filter (fun q => q 0 = w 0) ∪
        (T.filter (fun q => q 1 = w 1) ∪ T.filter (fun q => q 1 * w 0 = q 0 * w 1)) := by
      intro q hq
      obtain ⟨hqX, hqcond⟩ := Finset.mem_filter.mp hq
      have hqT : q ∈ T := hXT hqX
      rcases hqcond with hq0 | hq1 | hq2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqT, hq0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqT, hq1⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqT, hq2⟩))
    have h12 := Finset.card_le_card hsub
    have h3 := Finset.card_union_le (T.filter (fun q => q 0 = w 0))
      (T.filter (fun q => q 1 = w 1) ∪ T.filter (fun q => q 1 * w 0 = q 0 * w 1))
    have h4 := Finset.card_union_le (T.filter (fun q => q 1 = w 1))
      (T.filter (fun q => q 1 * w 0 = q 0 * w 1))
    omega
  calc
    X.card ≤ (P.biUnion bad).card := Finset.card_le_card hXcov
    _ ≤ ∑ w ∈ P, (bad w).card := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ P, 10 := Finset.sum_le_sum hbad_card
    _ = 10 * P.card := by simp [mul_comm]
