import OMAStatements.S_arxiv_2310_17756

open scoped Nat

open OMA.S_arxiv_2310_17756 in
lemma OMA.oi_eq {A : Type*} (n : ℕ) (S : Finset A) (h : S.card = n) :
    orderedInsertions n S = n ! := by
  unfold orderedInsertions
  classical
  rw [Nat.card_eq_fintype_card]
  have e : Fin n ≃ S := (S.equivFinOfCardEq h).symm
  rw [Fintype.card_equiv e, Fintype.card_fin]

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_17756.main := by
  intro A _ r s j i hji hir gamma delta hd hg hdl
  unfold OMA.S_arxiv_2310_17756.insertionCoeff
  have key : ∀ beta ∈ gamma.powersetCard j, ∀ B ∈ delta.powersetCard (r - i),
      OMA.S_arxiv_2310_17756.orderedInsertions (r + s - j) ((gamma \ beta) ∪ (delta \ B)) *
      OMA.S_arxiv_2310_17756.orderedInsertions (r - j) ((gamma \ beta) ∪ B)
        = (r - j)! * (r + s - j)! := by
    intro beta hb B hB
    rw [Finset.mem_powersetCard] at hb hB
    have c1 : (gamma \ beta).card = i - j := by
      rw [Finset.card_sdiff_of_subset hb.1]; omega
    have c2 : (delta \ B).card = r - i + s := by
      rw [Finset.card_sdiff_of_subset hB.1]; omega
    rw [OMA.oi_eq _ _ (by
          rw [Finset.card_union_of_disjoint
            (hd.mono Finset.sdiff_subset Finset.sdiff_subset)]; omega),
        OMA.oi_eq _ _ (by
          rw [Finset.card_union_of_disjoint
            (hd.mono Finset.sdiff_subset hB.1)]; omega)]
    ring
  rw [Finset.sum_congr rfl (fun beta hb => Finset.sum_congr rfl (key beta hb))]
  simp only [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, hg, hdl]
  ring
