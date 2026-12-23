import OMAStatements.S_mo_38221

open OMA.S_mo_38221

private lemma dist_eq_zero_iff {n : ℕ} (x y : Finset (Fin n)) :
    OMA.S_mo_38221.dist x y = 0 ↔ x = y := by
  unfold OMA.S_mo_38221.dist
  simp [Finset.card_eq_zero, symmDiff_eq_bot]

private lemma boundary_eq_sdiff (n p r : ℕ) :
    boundary n (ball n p) r = ball n (p + r) \ ball n p := by
  ext x
  simp only [boundary, ball, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
    not_le]
  constructor
  · rintro ⟨h1, y, hy, hxy⟩
    have hx_gt : p < x.card := by
      by_contra hle
      push_neg at hle
      have hpos := h1 x hle
      dsimp only [OMA.S_mo_38221.dist] at hpos
      simp at hpos
    have hsub : x ⊆ y ∪ symmDiff x y := by
      intro a ha
      by_cases hay : a ∈ y
      · exact Finset.mem_union_left _ hay
      · exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inl ⟨ha, hay⟩))
    have hcard : x.card ≤ y.card + OMA.S_mo_38221.dist x y := by
      calc x.card ≤ (y ∪ symmDiff x y).card := Finset.card_le_card hsub
        _ ≤ y.card + (symmDiff x y).card := Finset.card_union_le _ _
    omega
  · rintro ⟨hxle, hxgt⟩
    refine ⟨?_, ?_⟩
    · intro y _
      by_contra hzero
      have h0 : OMA.S_mo_38221.dist x y = 0 := by omega
      rw [dist_eq_zero_iff] at h0
      subst h0
      omega
    · obtain ⟨y, hy_sub, hy_card⟩ := Finset.exists_subset_card_eq (le_of_lt hxgt)
      refine ⟨y, hy_card.le, ?_⟩
      have hsymm : symmDiff x y = x \ y := by
        ext a
        simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
        constructor
        · rintro (⟨ha, hna⟩ | ⟨ha, hna⟩)
          · exact ⟨ha, hna⟩
          · exact False.elim (hna (hy_sub ha))
        · rintro ⟨ha, hna⟩
          exact Or.inl ⟨ha, hna⟩
      dsimp only [OMA.S_mo_38221.dist]
      rw [hsymm]
      have hcard_eq : (x \ y).card + y.card = x.card := Finset.card_sdiff_add_card_eq_card hy_sub
      omega

theorem OMA.solution : type_of% @OMA.S_mo_38221.main := by
  intro n p r
  have hbound := boundary_eq_sdiff n p r
  refine ⟨hbound, ?_⟩
  rw [hbound]
  have hsdiff : ball n (p + r) \ ball n p =
      (Finset.Ioc p (p + r)).biUnion (fun i => Finset.powersetCard i (Finset.univ : Finset (Fin n))) := by
    ext x
    simp only [ball, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_le,
      Finset.mem_biUnion, Finset.mem_Ioc, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · rintro ⟨hle, hgt⟩
      exact ⟨x.card, ⟨hgt, hle⟩, rfl⟩
    · rintro ⟨i, ⟨hgt, hle⟩, hcard⟩
      rw [hcard]
      exact ⟨hle, hgt⟩
  rw [hsdiff, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rw [Finset.mem_powersetCard] at hxi hxj
    exact hij (hxi.2.symm.trans hxj.2)
