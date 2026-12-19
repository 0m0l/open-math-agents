import OMAStatements.S_arxiv_2310_17756

open OMA.S_arxiv_2310_17756 in
open scoped Nat in
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_17756.main := by
  intro A _ r s j i hji hir γ δ hdisj hγ hδ
  classical
  have hord : ∀ (n : ℕ) (S : Finset A), S.card = n → orderedInsertions n S = n ! := by
    intro n S hS
    unfold orderedInsertions
    have e : Fin n ≃ ↥S := Fintype.equivOfCardEq (by simp [hS])
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv e, Fintype.card_fin]
  unfold insertionCoeff
  have hterm : ∀ β ∈ γ.powersetCard j, ∀ B ∈ δ.powersetCard (r - i),
      orderedInsertions (r + s - j) ((γ \ β) ∪ (δ \ B)) *
        orderedInsertions (r - j) ((γ \ β) ∪ B) = (r + s - j)! * (r - j)! := by
    intro β hβ B hB
    rw [Finset.mem_powersetCard] at hβ hB
    have h1 : (γ \ β).card = i - j := by rw [Finset.card_sdiff_of_subset hβ.1, hγ, hβ.2]
    have h2 : (δ \ B).card = 2 * (r - i) + s - (r - i) := by
      rw [Finset.card_sdiff_of_subset hB.1, hδ, hB.2]
    have d1 : Disjoint (γ \ β) (δ \ B) :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset
        (Finset.disjoint_of_subset_right Finset.sdiff_subset hdisj)
    have d2 : Disjoint (γ \ β) B :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset
        (Finset.disjoint_of_subset_right hB.1 hdisj)
    rw [hord (r + s - j) _ (by rw [Finset.card_union_of_disjoint d1, h1, h2]; omega),
      hord (r - j) _ (by rw [Finset.card_union_of_disjoint d2, h1, hB.2]; omega)]
  rw [Finset.sum_congr rfl (fun β hβ => Finset.sum_congr rfl (fun B hB => hterm β hβ B hB))]
  simp only [Finset.sum_const, Finset.card_powersetCard, hγ, hδ, smul_eq_mul]
  ring
