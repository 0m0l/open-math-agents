import OMAStatements.S_arxiv_2310_17756
import Mathlib

theorem OMA.oi {A : Type*} (n : ℕ) (S : Finset A) (h : S.card = n) :
    OMA.S_arxiv_2310_17756.orderedInsertions n S = Nat.factorial n := by
  classical
  unfold OMA.S_arxiv_2310_17756.orderedInsertions
  rw [Nat.card_eq_fintype_card, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [h]))]
  simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_17756.main := by
  intro A _ r s j i hji hir gamma delta hd hg hdl
  unfold OMA.S_arxiv_2310_17756.insertionCoeff
  have key : ∀ beta ∈ gamma.powersetCard j, ∀ B ∈ delta.powersetCard (r - i),
      OMA.S_arxiv_2310_17756.orderedInsertions (r + s - j) ((gamma \ beta) ∪ (delta \ B)) *
      OMA.S_arxiv_2310_17756.orderedInsertions (r - j) ((gamma \ beta) ∪ B)
        = Nat.factorial (r + s - j) * Nat.factorial (r - j) := by
    intro beta hb B hB
    rw [Finset.mem_powersetCard] at hb hB
    have h1 : (gamma \ beta).card = i - j := by rw [Finset.card_sdiff_of_subset hb.1]; omega
    have h2 : (delta \ B).card = 2 * (r - i) + s - (r - i) := by
      rw [Finset.card_sdiff_of_subset hB.1]; omega
    have d1 : Disjoint (gamma \ beta) (delta \ B) :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset
        (Finset.disjoint_of_subset_right Finset.sdiff_subset hd)
    have d2 : Disjoint (gamma \ beta) B :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset
        (Finset.disjoint_of_subset_right hB.1 hd)
    rw [OMA.oi _ _ (by rw [Finset.card_union_of_disjoint d1, h1, h2]; omega),
      OMA.oi _ _ (by rw [Finset.card_union_of_disjoint d2, h1, hB.2]; omega)]
  rw [Finset.sum_congr rfl (fun b hb => Finset.sum_congr rfl (key b hb))]
  simp only [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, hg, hdl]
  ring
