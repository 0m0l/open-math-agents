import OMAReductions.R_Erdos835_erdos_835_R1_H2_R1

-- Step Erdos835.erdos_835.R1.H2.R1.H1: hypothesis H1 of reduction Erdos835.erdos_835.R1.H2.R1
-- Credit: @vadimloginov
-- H1 := let U := (Finset.univ : Finset (Fin 32)).erase 31   ∀ c : Finset (Fin 32) → Fin 17,     (∀ A ∈ U.powersetCard 15, ∀ B ∈ U.powersetCard 15,       A ≠ B → (A ∩ B).card = 14 → c A ≠ c B) →     ∀ A ∈ U.powersetCard 15, ∀ B ∈ U.powersetCard 15, Disjoint A B → c A ≠ c B

/-! Each colour class is a Steiner system S(14,15,31); with g = 17 * indicator - 1, every
  t-subset (t at most 14) has zero g-weight above it, and inclusion-exclusion over subsets
  of A shows the 16 blocks disjoint from A carry total weight -16, so none has colour c A. -/


open Finset

namespace OMA.E835H1

theorem sum_fin17 (col : Fin 17) :
    ∑ y : Fin 17, (if y = col then (16 : ℤ) else -1) = 0 := by
  revert col
  decide

theorem noDisjoint {α : Type*} [DecidableEq α] (U : Finset α) (hU : U.card = 31)
    (c : Finset α → Fin 17)
    (hproper : ∀ A ∈ U.powersetCard 15, ∀ B ∈ U.powersetCard 15,
      A ≠ B → (A ∩ B).card = 14 → c A ≠ c B)
    (A : Finset α) (hA : A ∈ U.powersetCard 15) (B0 : Finset α)
    (hB0 : B0 ∈ U.powersetCard 15) (hdis : Disjoint A B0) (hc : c A = c B0) : False := by
  set P := U.powersetCard 15 with hP
  set col := c A with hcol
  set g : Finset α → ℤ := fun B => if c B = col then 16 else -1 with hg
  set F : Finset α → ℤ := fun I => ∑ B ∈ P, if I ⊆ B then g B else 0 with hF
  have hins : ∀ I ⊆ U, ∀ x ∈ U \ I, insert x I ⊆ U ∧ (insert x I).card = I.card + 1 := by
    intro I hIU x hx
    rw [mem_sdiff] at hx
    exact ⟨insert_subset hx.1 hIU, card_insert_of_notMem hx.2⟩
  -- level 15
  have hF15 : ∀ J ∈ P, F J = g J := by
    intro J hJ
    simp only [hF]
    rw [Finset.sum_eq_single J]
    · simp
    · intro B hB hne
      rw [if_neg]
      intro hsub
      apply hne
      exact (Finset.eq_of_subset_of_card_le hsub
        (by rw [(mem_powersetCard.mp hB).2, (mem_powersetCard.mp hJ).2])).symm
    · intro h
      exact absurd hJ h
  -- key identity
  have key : ∀ I ⊆ U, I.card ≤ 15 →
      ∑ x ∈ U \ I, F (insert x I) = ((15 : ℤ) - I.card) * F I := by
    intro I hIU hI
    simp only [hF]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro B hB
    obtain ⟨hBU, hBc⟩ := mem_powersetCard.mp hB
    by_cases hIB : I ⊆ B
    · simp only [Finset.insert_subset_iff, hIB, and_true, if_true]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hfil : (U \ I).filter (fun x => x ∈ B) = B \ I := by
        ext x
        simp only [mem_filter, mem_sdiff]
        constructor
        · rintro ⟨⟨_, h1⟩, h2⟩
          exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩
          exact ⟨⟨hBU h2, h1⟩, h2⟩
      rw [hfil, Finset.card_sdiff_of_subset hIB, hBc,
        Nat.cast_sub (by rw [← hBc]; exact card_le_card hIB)]
      push_cast
      ring
    · rw [if_neg hIB, mul_zero]
      apply Finset.sum_eq_zero
      intro x _
      rw [if_neg]
      exact fun h => hIB ((Finset.subset_insert _ _).trans h)
  -- level 14
  have h14 : ∀ S ⊆ U, S.card = 14 → ∑ x ∈ U \ S, g (insert x S) = 0 := by
    intro S hSU hS
    have hmem : ∀ x ∈ U \ S, insert x S ∈ P := by
      intro x hx
      obtain ⟨h1, h2⟩ := hins S hSU x hx
      exact mem_powersetCard.mpr ⟨h1, by rw [h2, hS]⟩
    have hinj : ∀ x ∈ U \ S, ∀ y ∈ U \ S, c (insert x S) = c (insert y S) → x = y := by
      intro x hx y hy hxy
      by_contra hne
      have hxS := (mem_sdiff.mp hx).2
      have hyS := (mem_sdiff.mp hy).2
      have hneq : insert x S ≠ insert y S := by
        intro he
        have : x ∈ insert y S := he ▸ mem_insert_self x S
        rcases mem_insert.mp this with h | h
        · exact hne h
        · exact hxS h
      have hint : insert x S ∩ insert y S = S := by
        ext z
        simp only [mem_inter, mem_insert]
        constructor
        · rintro ⟨h1 | h1, h2 | h2⟩
          · exact absurd (h1.symm.trans h2) hne
          · exact h2
          · exact h1
          · exact h1
        · intro h
          exact ⟨Or.inr h, Or.inr h⟩
      exact hproper _ (hmem x hx) _ (hmem y hy) hneq (by rw [hint, hS]) hxy
    have hcard : (U \ S).card = 17 := by
      rw [card_sdiff_of_subset hSU, hU, hS]
    have himg : (U \ S).image (fun x => c (insert x S)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn (fun x hx y hy h => hinj x hx y hy h), hcard]
      simp
    have := Finset.sum_image (f := fun y : Fin 17 => if y = col then (16 : ℤ) else -1) hinj
    rw [himg, sum_fin17] at this
    simp only [hg]
    exact this.symm
  -- all lower levels vanish
  have hzero : ∀ k : ℕ, ∀ I ⊆ U, I.card + k = 14 → F I = 0 := by
    intro k
    induction k with
    | zero =>
      intro I hIU hI
      have h := key I hIU (by omega)
      rw [Finset.sum_congr rfl (fun x hx => hF15 _ (mem_powersetCard.mpr
        ⟨(hins I hIU x hx).1, by rw [(hins I hIU x hx).2]; omega⟩)),
        h14 I hIU (by omega)] at h
      have h1 : ((15 : ℤ) - I.card) = 1 := by
        rw [show I.card = 14 by omega]
        norm_num
      rw [h1, one_mul] at h
      exact h.symm
    | succ k ih =>
      intro I hIU hI
      have h := key I hIU (by omega)
      rw [Finset.sum_eq_zero (fun x hx => ih _ (hins I hIU x hx).1
        (by rw [(hins I hIU x hx).2]; omega))] at h
      have hne : ((15 : ℤ) - I.card) ≠ 0 := by
        have : I.card ≤ 13 := by omega
        have : (I.card : ℤ) ≤ 13 := by exact_mod_cast this
        omega
      exact (mul_eq_zero.mp h.symm).resolve_left hne
  obtain ⟨hAU, hAc⟩ := mem_powersetCard.mp hA
  -- inclusion-exclusion
  have hie : ∑ B ∈ P, (if Disjoint A B then g B else 0) = -16 := by
    have h1 : ∀ B ∈ P, (if Disjoint A B then g B else 0) =
        ∑ I ∈ A.powerset, (if I ⊆ B then (-1 : ℤ) ^ I.card * g B else 0) := by
      intro B _
      have hpow : (A ∩ B).powerset = A.powerset.filter (fun I => I ⊆ B) := by
        ext I
        simp only [mem_powerset, mem_filter, subset_inter_iff]
      rw [← Finset.sum_filter, ← hpow, ← Finset.sum_mul, Finset.sum_powerset_neg_one_pow_card]
      by_cases hd : Disjoint A B
      · rw [if_pos hd, if_pos (disjoint_iff_inter_eq_empty.mp hd), one_mul]
      · rw [if_neg hd, if_neg (fun h => hd (disjoint_iff_inter_eq_empty.mpr h)), zero_mul]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ I ∈ A.powerset, ∑ B ∈ P, (if I ⊆ B then (-1 : ℤ) ^ I.card * g B else 0) =
        (-1 : ℤ) ^ I.card * F I := by
      intro I _
      simp only [hF, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro B _
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h2, Finset.sum_eq_single A]
    · have hgA : g A = 16 := by
        simp only [hg]
        rw [if_pos hcol.symm]
      rw [hF15 A hA, hAc, hgA]
      norm_num
    · intro I hI hne
      have hIA := mem_powerset.mp hI
      have hlt : I.card < 15 := by
        rw [← hAc]
        exact card_lt_card (lt_of_le_of_ne hIA hne)
      rw [hzero (14 - I.card) I (hIA.trans hAU) (by omega), mul_zero]
    · intro h
      exact absurd (mem_powerset_self A) h
  -- final count
  set D := P.filter (fun B => Disjoint A B) with hD
  have hDsum : ∑ B ∈ D, g B = -16 := by
    rw [hD, Finset.sum_filter]
    exact hie
  have hDcard : D.card ≤ 16 := by
    have hsub : D ⊆ (U \ A).powersetCard 15 := by
      intro B hB
      rw [hD, mem_filter] at hB
      obtain ⟨hBP, hBd⟩ := hB
      obtain ⟨hBU, hBc⟩ := mem_powersetCard.mp hBP
      refine mem_powersetCard.mpr ⟨?_, hBc⟩
      intro x hx
      exact mem_sdiff.mpr ⟨hBU hx, fun hxA => Finset.disjoint_left.mp hBd hxA hx⟩
    have := card_le_card hsub
    rw [card_powersetCard, card_sdiff_of_subset hAU, hU, hAc] at this
    simpa using this
  have hB0D : B0 ∈ D := by
    rw [hD, mem_filter]
    exact ⟨hB0, hdis⟩
  have hpos : ∀ B ∈ D, (0 : ℤ) ≤ g B + 1 := by
    intro B _
    simp only [hg]
    split_ifs <;> norm_num
  have hge := Finset.single_le_sum hpos hB0D
  have hgB0 : g B0 + 1 = 17 := by
    simp only [hg]
    rw [if_pos hc.symm]
    norm_num
  rw [Finset.sum_add_distrib, hDsum, Finset.sum_const, nsmul_eq_mul, mul_one, hgB0] at hge
  have : (D.card : ℤ) ≤ 16 := by exact_mod_cast hDcard
  omega

end OMA.E835H1

theorem OMA.solution : OMA.R_Erdos835_erdos_835_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos835_erdos_835_R1_H2_R1.H1
  intro U c hproper A hA B hB hdis hc
  have hU : U.card = 31 := by
    simp [U]
  exact OMA.E835H1.noDisjoint U hU c hproper A hA B hB hdis hc
