import OMAStatements.S_mo_351421
import Mathlib

open Finset

theorem OMA.compl_count (m : ℕ) (hm : 2 ≤ m) :
    (univ.filter fun S : Finset (Fin (m+1)) => ¬ (2 ≤ S.card ∧ 2 ≤ Sᶜ.card)).card = 2 * (m+1) + 2 := by
  have h : (univ.filter fun S : Finset (Fin (m+1)) => ¬ (2 ≤ S.card ∧ 2 ≤ Sᶜ.card)) =
      ((powersetCard 0 univ ∪ powersetCard 1 univ) ∪ powersetCard m univ) ∪ powersetCard (m+1) univ := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_powersetCard, subset_univ, card_compl,
      Fintype.card_fin]
    have := S.card_le_univ
    simp only [Fintype.card_fin] at this
    omega
  rw [h, card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint]
  · simp [card_powersetCard]
    omega
  all_goals
    rw [disjoint_left]
    intro S h1 h2
    simp only [mem_union, mem_powersetCard, subset_univ, true_and] at h1 h2
    omega

theorem OMA.solution : type_of% @OMA.S_mo_351421.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  set T : Finset (Finset (Fin (m+1))) :=
    univ.filter fun S : Finset (Fin (m+1)) => 2 ≤ S.card ∧ 2 ≤ Sᶜ.card with hTdef
  set A : Finset (Finset (Fin (m+1))) := T.filter fun S => (0 : Fin (m+1)) ∉ S with hAdef
  have hI : OMA.S_mo_351421.I (m+1) = A.image fun S => ({S, Sᶜ} : Finset (Finset (Fin (m+1)))) := by
    ext X
    simp only [OMA.S_mo_351421.I, hAdef, hTdef, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨S, ⟨h1, h2⟩, rfl⟩
      by_cases h0 : (0 : Fin (m+1)) ∈ S
      · refine ⟨Sᶜ, ⟨⟨h2, by rwa [compl_compl]⟩, by simpa using h0⟩, ?_⟩
        rw [compl_compl, pair_comm]
      · exact ⟨S, ⟨⟨h1, h2⟩, h0⟩, rfl⟩
    · rintro ⟨S, ⟨h, _⟩, rfl⟩
      exact ⟨S, h, rfl⟩
  have hinj : Set.InjOn (fun S => ({S, Sᶜ} : Finset (Finset (Fin (m+1))))) A := by
    intro S hS S' hS' heq
    simp only [hAdef, coe_filter, Set.mem_ofPred_eq] at hS hS'
    have hmem : S ∈ ({S', S'ᶜ} : Finset (Finset (Fin (m+1)))) := by
      have : S ∈ ({S, Sᶜ} : Finset (Finset (Fin (m+1)))) := by simp
      simpa [heq] using this
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with h | h
    · exact h
    · exfalso
      have := hS.2
      rw [h, mem_compl] at this
      exact this hS'.2
  have hcardI : (OMA.S_mo_351421.I (m+1)).card = A.card := by
    rw [hI, card_image_of_injOn hinj]
  have hsplit : (T.filter fun S => (0 : Fin (m+1)) ∉ S).card
      + (T.filter fun S => ¬ ((0 : Fin (m+1)) ∉ S)).card = T.card :=
    card_filter_add_card_filter_not _
  have hB : (T.filter fun S => ¬ ((0 : Fin (m+1)) ∉ S)).card = A.card := by
    apply card_nbij' (fun S => Sᶜ) (fun S => Sᶜ)
    · intro S hS
      simp only [hAdef, hTdef, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq,
        not_not] at hS ⊢
      refine ⟨⟨hS.1.2, by rw [compl_compl]; exact hS.1.1⟩, by simpa using hS.2⟩
    · intro S hS
      simp only [hAdef, hTdef, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq,
        not_not] at hS ⊢
      refine ⟨⟨hS.1.2, by rw [compl_compl]; exact hS.1.1⟩, by simpa using hS.2⟩
    · intro S _; simp
    · intro S _; simp
  have hT : T.card + (2 * (m+1) + 2) = 2 ^ (m+1) := by
    rw [← OMA.compl_count m hm, hTdef, card_filter_add_card_filter_not]
    simp
  rw [hcardI]
  rw [hB] at hsplit
  have h2 : 2 ^ (m+1) = 2 * 2 ^ m := by ring
  simp only [Nat.add_sub_cancel]
  have hA2 : A.card + A.card = T.card := hsplit
  omega
