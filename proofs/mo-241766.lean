import OMAStatements.S_mo_241766

theorem OMA.solution : type_of% @OMA.S_mo_241766.main := by
  intro α M k hrank I _
  classical
  have hpart1 : (∀ B, M.IsBase B → ∃ b, OMA.S_mo_241766.Represents I B b) ↔
      OMA.S_mo_241766.RankTest M I := by
    constructor
    · intro hrep J A hA hA_sub
      obtain ⟨B, hB, hAB⟩ := hA.exists_isBase_superset
      obtain ⟨b, hb_inj, hb_range, hb_mem⟩ := hrep B hB
      have hsub : A ⊆ b '' ((Jᶜ : Finset (Fin k)) : Set (Fin k)) := by
        intro a ha
        have haB : a ∈ Set.range b := hb_range.symm ▸ hAB ha
        rcases haB with ⟨i, rfl⟩
        refine ⟨i, ?_, rfl⟩
        rw [Finset.mem_coe, Finset.mem_compl]
        intro hiJ
        exact (hA_sub ha).2 (Set.mem_biUnion hiJ (hb_mem i))
      have hfin : (b '' ((Jᶜ : Finset (Fin k)) : Set (Fin k))).Finite :=
        (Jᶜ : Finset (Fin k)).finite_toSet.image b
      calc
        A.ncard ≤ (b '' ((Jᶜ : Finset (Fin k)) : Set (Fin k))).ncard :=
          Set.ncard_le_ncard hsub hfin
        _ ≤ ((Jᶜ : Finset (Fin k)) : Set (Fin k)).ncard :=
          Set.ncard_image_le (Jᶜ : Finset (Fin k)).finite_toSet
        _ = (Jᶜ : Finset (Fin k)).card := Set.ncard_coe_finset _
        _ = k - J.card := by
          rw [Finset.card_compl, Fintype.card_fin]
    · intro hRT B hB
      rcases hrank B hB with ⟨hB_fin, hB_card⟩
      let t : Fin k → Finset α := fun i => (hB_fin.subset Set.inter_subset_left : (B ∩ I i).Finite).toFinset
      have ht_mem : ∀ (i : Fin k) (a : α), a ∈ t i ↔ a ∈ B ∧ a ∈ I i := by
        intro i a
        simp [t]
      have hhall : ∀ J : Finset (Fin k), J.card ≤ (J.biUnion t).card := by
        intro J
        let A : Set α := B \ ⋃ i ∈ J, I i
        have hA_ind : M.Indep A := hB.indep.subset Set.sdiff_subset
        have hA_sub : A ⊆ M.E \ ⋃ i ∈ J, I i :=
          Set.sdiff_subset_sdiff_left hB.subset_ground
        have hA_card : A.ncard ≤ k - J.card := hRT J A hA_ind hA_sub
        have hJ_le : J.card ≤ k := by
          simpa using Finset.card_le_univ J
        have hunion : B = A ∪ (J.biUnion t : Set α) := by
          ext a
          simp only [A, Set.mem_union, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_coe,
            Finset.mem_biUnion, ht_mem]
          constructor
          · intro haB
            by_cases h : ∃ i ∈ J, a ∈ I i
            · rcases h with ⟨i, hiJ, hai⟩
              exact Or.inr ⟨i, hiJ, haB, hai⟩
            · exact Or.inl ⟨haB, fun ⟨i, hiJ, hai⟩ => h ⟨i, hiJ, hai⟩⟩
          · rintro (⟨haB, _⟩ | ⟨_, _, haB, _⟩)
            · exact haB
            · exact haB
        have hdisj : Disjoint A (J.biUnion t : Set α) := by
          rw [Set.disjoint_left]
          intro a haA haU
          simp only [Finset.mem_coe, Finset.mem_biUnion, ht_mem] at haU
          rcases haU with ⟨i, hiJ, _, hai⟩
          exact haA.2 (Set.mem_biUnion hiJ hai)
        have hA_fin : A.Finite := hB_fin.subset Set.sdiff_subset
        have hsum : B.ncard = A.ncard + (J.biUnion t : Set α).ncard := by
          rw [hunion, Set.ncard_union_eq hdisj hA_fin (J.biUnion t).finite_toSet]
        rw [hB_card, Set.ncard_coe_finset] at hsum
        omega
      obtain ⟨b, hb_inj, hb_t⟩ :=
        (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
      have hb_sub : Set.range b ⊆ B := by
        rintro _ ⟨i, rfl⟩
        exact ((ht_mem i (b i)).mp (hb_t i)).1
      have hrange_card : (Set.range b).ncard = B.ncard := by
        rw [hB_card, Set.ncard_range_of_injective hb_inj, Nat.card_eq_fintype_card,
          Fintype.card_fin]
      have hb_range : Set.range b = B :=
        Set.eq_of_subset_of_ncard_le hb_sub (le_of_eq hrange_card.symm) hB_fin
      exact ⟨b, hb_inj, hb_range, fun i => ((ht_mem i (b i)).mp (hb_t i)).2⟩
  refine ⟨hpart1, ?_⟩
  have huniq_iff : ∀ (B : Set α) (b : Fin k → α),
      OMA.S_mo_241766.Represents I B b →
      ((∀ b', OMA.S_mo_241766.Represents I B b' → b' = b) ↔ OMA.S_mo_241766.Rigid I b) := by
    intro B b ⟨hb_inj, hb_range, _⟩
    constructor
    · intro huniq p hp
      have hbp : OMA.S_mo_241766.Represents I B (b ∘ p) := by
        refine ⟨hb_inj.comp p.injective, ?_, hp⟩
        rw [Set.range_comp, p.range_eq_univ, Set.image_univ, hb_range]
      have heq : b ∘ p = b := huniq (b ∘ p) hbp
      exact Equiv.ext fun i => hb_inj (congrFun heq i)
    · intro hrig b' ⟨hb'_inj, hb'_range, hb'_mem⟩
      have hex_i : ∀ i : Fin k, ∃ j : Fin k, b j = b' i := by
        intro i
        have : b' i ∈ Set.range b := hb_range.symm ▸ hb'_range ▸ Set.mem_range_self i
        exact this
      let f : Fin k → Fin k := fun i => Classical.choose (hex_i i)
      have hf : ∀ i, b (f i) = b' i := fun i => Classical.choose_spec (hex_i i)
      have hf_inj : Function.Injective f := by
        intro i₁ i₂ h
        apply hb'_inj
        rw [← hf i₁, ← hf i₂, h]
      let p : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
      have hp_mem : ∀ i, b (p i) ∈ I i := by
        intro i
        change b (f i) ∈ I i
        rw [hf i]
        exact hb'_mem i
      have hp1 : p = 1 := hrig p hp_mem
      funext i
      rw [← hf i]
      have hfi : f i = i := by
        change p i = i
        rw [hp1]
        rfl
      rw [hfi]
  constructor
  · intro hexu
    have hRT : OMA.S_mo_241766.RankTest M I :=
      hpart1.mp fun B hB => (hexu B hB).exists
    refine ⟨hRT, fun B hB b hb => ?_⟩
    rcases hexu B hB with ⟨b₀, hb₀, huniq⟩
    have hb_eq : b = b₀ := huniq b hb
    subst hb_eq
    exact (huniq_iff B b hb).mp huniq
  · rintro ⟨hRT, hrig⟩ B hB
    obtain ⟨b, hb⟩ := hpart1.mpr hRT B hB
    exact ⟨b, hb, (huniq_iff B b hb).mpr (hrig B hB b hb)⟩
