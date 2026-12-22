import OMAReductions.R_Erdos544_erdos_544_parts_i_R2_H1_R1

open Finset

theorem OMA.solution : OMA.R_Erdos544_erdos_544_parts_i_R2_H1_R1.H2 := by
  intro X inst ne dec t E D N p A hN hp hE hind
  have pos (j) (hj : j ∈ D) : 0 < 1 - p j := sub_pos.mpr ((hp j).2 hj)
  have main (S : Finset (Fin t)) (hs : S ⊆ D) :
      (A S).Nonempty ∧ ∀ i, i ∉ S → ((E i ∩ A S).card : ℚ) ≤ p i * (A S).card := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      -- Remove a subset of the conditioning events one at a time.
      have lower (R : Finset (Fin t)) (hr : R ⊆ S) :
          (∏ j ∈ R, (1 - p j)) * (A (S \ R)).card ≤ ((A S).card : ℚ) := by
        induction R using Finset.induction_on with
        | empty => simp
        | @insert j R hj rec =>
          obtain ⟨hjs,hrs⟩ := insert_subset_iff.mp hr
          let U := S \ insert j R
          have hu : U ⊆ S := sdiff_subset
          have hju : j ∉ U := by simp [U]
          have hlt := (ssubset_iff_of_subset hu).mpr ⟨j,hjs,hju⟩
          have b := (ih U hlt (hu.trans hs)).2 j hju
          have eq : A (S \ R) = A U \ E j := by
            have he : S \ R = insert j U := by
              ext y
              by_cases hy : y = j
              · subst y; simp [hjs,hj]
              · simp [U,hy]
            rw [he]
            ext x
            simp [A, and_comm]
          have c : ((A (S \ R)).card : ℚ) + (E j ∩ A U).card = (A U).card := by
            rw [eq, inter_comm]
            exact_mod_cast card_sdiff_add_card_inter (A U) (E j)
          rw [prod_insert hj, mul_comm (1 - p j), mul_assoc]
          apply le_trans _ (rec hrs)
          apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun a ha => (pos a (hs (hrs ha))).le)
          change (1 - p j) * ((A U).card : ℚ) ≤ _
          linarith
      constructor
      · have h := lower S (Subset.refl _)
        rw [sdiff_self] at h
        have ha : 0 < ((A ∅).card : ℚ) := by simp [A, Fintype.card_pos]
        have hpos := (mul_pos (prod_pos fun j hj => pos j (hs hj)) ha).trans_le h
        exact card_pos.mp (by exact_mod_cast hpos)
      intro i hi
      let U := S \ N i
      have hu : U ⊆ S := sdiff_subset
      have hdis : Disjoint U (N i) := disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2
      have hbound : ((E i ∩ A U).card : ℚ) * Fintype.card X ≤
          (E i).card * ((A U).card : ℚ) := by
        exact_mod_cast hind i U (hu.trans hs) (fun h => hi (hu h)) hdis
      have hm : A S ⊆ A U := by
        intro x hx
        exact mem_filter.mpr ⟨mem_univ _,fun j hj => (mem_filter.mp hx).2 j (hu hj)⟩
      have hprod : (∏ j ∈ N i, (1-p j)) * ((A U).card : ℚ) ≤ (A S).card := by
        have h := lower (S ∩ N i) inter_subset_left
        rw [show S \ (S ∩ N i) = U by ext y; simp only [U, mem_sdiff, mem_inter]; tauto] at h
        apply le_trans _ h
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact prod_le_prod_of_subset_of_le_one inter_subset_right
          (fun j hj => (pos j ((hN i).1 hj)).le) (fun j _ _ => sub_le_self _ (hp j).1)
      have hx : 0 < (Fintype.card X : ℚ) := by exact_mod_cast Fintype.card_pos
      apply le_trans (Nat.cast_le.mpr (card_le_card (inter_subset_inter (Subset.refl _) hm)))
      apply le_of_mul_le_mul_right _ hx
      calc
        _ ≤ _ := hbound
        _ ≤ (p i * (∏ j ∈ N i, (1-p j)) * Fintype.card X) * (A U).card :=
          mul_le_mul_of_nonneg_right (hE i) (by positivity)
        _ = p i * ((∏ j ∈ N i, (1-p j)) * (A U).card) * Fintype.card X := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (hp i).1) hx.le
  obtain ⟨h,b⟩ := main D (Subset.refl _)
  exact ⟨h,fun i hi => b i (mem_compl.mp hi)⟩
