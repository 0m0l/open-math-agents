import OMAStatements.S_mo_429002
import Mathlib

namespace OMA.P429002

lemma two_choose (n : ℕ) : 2 * n.choose 2 + n = n * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith [ih]

lemma ineq (j k : ℕ) (hk : 4 ≤ k) (hjk : j < k) (h : j + k.choose 2 ≤ k + j.choose 2) : False := by
  have h1 := two_choose j
  have h2 := two_choose k
  nlinarith

end OMA.P429002

open OMA.P429002 OMA.S_mo_429002 in
theorem OMA.solution : type_of% @OMA.S_mo_429002.main := by
  intro n k E hE hk hkE
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨X, hXk, hXE⟩
    refine ⟨X, Finset.subset_univ _, E.filter (fun e => ¬ e ⊆ X), Finset.filter_subset _ _,
      ?_, ?_, ?_⟩
    · intro x _ e he hxe
      by_cases hs : e ⊆ X
      · exact Or.inl (hs hxe)
      · exact Or.inr (Finset.mem_filter.mpr ⟨he, hs⟩)
    · simp [hXk]
    · have hsub : X.powersetCard 2 ⊆ E.filter (fun e => e ⊆ X) := by
        intro s hs
        exact Finset.mem_filter.mpr ⟨hXE hs, (Finset.mem_powersetCard.mp hs).1⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_powersetCard, hXk] at hc
      have hsplit := Finset.card_filter_add_card_filter_not (s := E) (fun e => e ⊆ X)
      omega
  · rintro ⟨X, _, Y, hYE, hcov, hbud, hcard⟩
    simp only [Finset.sum_const, smul_eq_mul, mul_one, mul_zero, add_zero] at hbud
    set A := E.filter (fun e => e ⊆ X) with hA
    have hA2 : A ⊆ X.powersetCard 2 := by
      intro e he
      rw [hA, Finset.mem_filter] at he
      exact Finset.mem_powersetCard.mpr ⟨he.2, hE e he.1⟩
    have hAc : A.card ≤ X.card.choose 2 := by
      have := Finset.card_le_card hA2
      rwa [Finset.card_powersetCard] at this
    have hEAY : E.card ≤ A.card + Y.card := by
      have hsub : E ⊆ A ∪ Y := by
        intro e he
        by_cases hs : e ⊆ X
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hs⟩)
        · obtain ⟨x, hxe, hxX⟩ := Finset.not_subset.mp hs
          rcases hcov x (Finset.mem_univ x) e he hxe with h | h
          · exact absurd h hxX
          · exact Finset.mem_union_right _ h
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hXk : X.card = k := by
      by_contra hne
      have hlt : X.card < k := lt_of_le_of_ne hbud hne
      exact ineq X.card k hk hlt (by omega)
    have hAeq : A = X.powersetCard 2 := by
      refine Finset.eq_of_subset_of_card_le hA2 ?_
      rw [Finset.card_powersetCard, hXk]
      omega
    refine ⟨X, hXk, ?_⟩
    rw [← hAeq]
    exact Finset.filter_subset _ _
  · rw [Finset.sum_congr rfl hE, Finset.sum_const, smul_eq_mul, mul_comm]
