import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2_H3_R1

open Finset

private theorem card_le_weight {V : Type} (B : Finset V) (w : V → ℕ)
    (h : ∀ x ∈ B, 1 ≤ w x) : B.card ≤ ∑ x ∈ B, w x := by
  calc
    B.card = ∑ _x ∈ B, (1 : ℕ) := by simp
    _ ≤ ∑ x ∈ B, w x := Finset.sum_le_sum h

private theorem omitted {V : Type} [DecidableEq V] {B C S : Finset V}
    (hSB : S ⊆ B) (hSC : ¬ S ⊆ C) : ∃ x, x ∈ S ∧ x ∈ B \ C := by
  change ¬ (∀ ⦃x⦄, x ∈ S → x ∈ C) at hSC
  push Not at hSC
  obtain ⟨x, hx, hxc⟩ := hSC
  exact ⟨x, hx, Finset.mem_sdiff.mpr ⟨hSB hx, hxc⟩⟩

private theorem point_le_weight {V : Type} {B : Finset V} (w : V → ℕ)
    {x : V} (hx : x ∈ B) : w x ≤ ∑ y ∈ B, w y :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx

theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2_H3_R1.H1 := by
  intro V _ B w i hSize hPos hTotal hi
  have weight_ge_card (C : Finset V) :
      (B \ C).card ≤ ∑ x ∈ B \ C, w x :=
    card_le_weight _ w (fun x hx => hPos x (Finset.mem_sdiff.mp hx).1)
  obtain rfl | rfl := hi
  · obtain ⟨T, hTB, hT⟩ := Finset.exists_subset_card_eq hSize
    have hTpos : T.Nonempty := Finset.card_pos.mp (by omega)
    left
    refine ⟨∅, T, Finset.empty_subset _, hTB, Or.inl rfl, Or.inr hT, by simp,
      by simp, ?_⟩
    intro C _ _ _ hmiss
    obtain ⟨x, _, hx⟩ := omitted hTB (hmiss hTpos)
    exact (hPos x (Finset.mem_sdiff.mp hx).1).trans (point_le_weight w hx)
  · by_cases hFive : 5 ≤ B.card
    · have hTwo : 2 ≤ B.card := by omega
      obtain ⟨E, hEB, hE⟩ := Finset.exists_subset_card_eq hTwo
      have hThree : 3 ≤ (B \ E).card := by
        rw [Finset.card_sdiff_of_subset hEB]
        omega
      obtain ⟨T, hTBE, hT⟩ := Finset.exists_subset_card_eq hThree
      have hTB : T ⊆ B := fun x hx => (Finset.mem_sdiff.mp (hTBE hx)).1
      have hDisj : ∀ x ∈ T, x ∉ E := fun x hx => (Finset.mem_sdiff.mp (hTBE hx)).2
      have hEpos : E.Nonempty := Finset.card_pos.mp (by omega)
      have hTpos : T.Nonempty := Finset.card_pos.mp (by omega)
      left
      refine ⟨E, T, hEB, hTB, Or.inr hE, Or.inr hT, fun _ => rfl, ?_, ?_⟩
      · intro x hx
        exact False.elim (hDisj x (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hx).1)
      · intro C _ _ he ht
        obtain ⟨a, haE, ha⟩ := omitted hEB (he hEpos)
        obtain ⟨b, hbT, hb⟩ := omitted hTB (ht hTpos)
        have hab : a ≠ b := by
          rintro rfl
          exact hDisj a hbT haE
        have hp : ({a,b} : Finset V) ⊆ B \ C := Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
        have hCard := Finset.card_le_card hp
        simp [hab] at hCard
        exact hCard.trans (weight_ge_card C)
    · obtain ⟨x, hxB, hxW⟩ : ∃ x ∈ B, 2 ≤ w x := by
        by_contra! h
        have hs : ∑ b ∈ B, w b ≤ ∑ _b ∈ B, (1 : ℕ) :=
          Finset.sum_le_sum (fun b hb => by have := h b hb; omega)
        simp at hs
        omega
      by_cases hFour : B.card = 4
      · have hErase : (B.erase x).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem hxB]
          omega)
        obtain ⟨y, hy⟩ := hErase
        obtain ⟨hyx, hyB⟩ := Finset.mem_erase.mp hy
        let E : Finset V := {x,y}
        let T := B.erase y
        have hEB : E ⊆ B := by
          exact Finset.insert_subset_iff.mpr ⟨hxB, Finset.singleton_subset_iff.mpr hyB⟩
        have hTB : T ⊆ B := Finset.erase_subset _ _
        have hE : E.card = 2 := by simp [E, Ne.symm hyx]
        have hT : T.card = 3 := by
          change (B.erase y).card = 3
          rw [Finset.card_erase_of_mem hyB, hFour]
        have hEpos : E.Nonempty := Finset.card_pos.mp (by omega)
        have hTpos : T.Nonempty := Finset.card_pos.mp (by omega)
        have hOverlap : ∀ a ∈ E ∩ T, a = x := by
          intro a ha
          have haE := (Finset.mem_inter.mp ha).1
          have haT := (Finset.mem_inter.mp ha).2
          simp only [E, Finset.mem_insert, Finset.mem_singleton] at haE
          exact haE.resolve_right (Finset.mem_erase.mp haT).1
        left
        refine ⟨E, T, hEB, hTB, Or.inr hE, Or.inr hT, fun _ => rfl,
          fun a ha => by simpa [hOverlap a ha] using hxW, ?_⟩
        intro C _ _ he ht
        obtain ⟨a, haE, ha⟩ := omitted hEB (he hEpos)
        obtain ⟨b, hbT, hb⟩ := omitted hTB (ht hTpos)
        by_cases hab : a = b
        · subst b
          have hax := hOverlap a (Finset.mem_inter.mpr ⟨haE,hbT⟩)
          subst a
          exact hxW.trans (point_le_weight w ha)
        · have hp : ({a,b} : Finset V) ⊆ B \ C := Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
          have hCard := Finset.card_le_card hp
          simp [hab] at hCard
          exact hCard.trans (weight_ge_card C)
      · have hThree : B.card = 3 := by omega
        by_cases hOther : ∃ y ∈ B.erase x, 2 ≤ w y
        · obtain ⟨y, hy, hyW⟩ := hOther
          obtain ⟨hyx, hyB⟩ := Finset.mem_erase.mp hy
          let E : Finset V := {x,y}
          have hEB : E ⊆ B := by
            exact Finset.insert_subset_iff.mpr ⟨hxB, Finset.singleton_subset_iff.mpr hyB⟩
          have hE : E.card = 2 := by simp [E, Ne.symm hyx]
          left
          refine ⟨E, ∅, hEB, Finset.empty_subset _, Or.inr hE, Or.inl rfl,
            fun _ => rfl, by simp, ?_⟩
          intro C _ _ he _
          obtain ⟨a, haE, ha⟩ := omitted hEB (he (Finset.card_pos.mp (by omega)))
          have haW : 2 ≤ w a := by
            simp only [E, Finset.mem_insert, Finset.mem_singleton] at haE
            rcases haE with rfl | rfl
            · exact hxW
            · exact hyW
          exact haW.trans (point_le_weight w ha)
        · right
          push Not at hOther
          refine ⟨rfl, hThree, x, hxB, hxW, ?_⟩
          intro y hy
          have h₁ := hPos y (Finset.mem_erase.mp hy).2
          have h₂ := hOther y hy
          omega
