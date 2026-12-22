import OMAStatements.S_mo_319168
import Mathlib

open Nat Finset Fintype
/-!
Union bound. If some address `w` is shared by more than `k` items, pick a set `S` of exactly
`k + 1` of them: `a` lies in the set of maps that are constant equal to `w` on `S`. There are
`2 ^ d` choices of `w` and `n.choose (k + 1)` choices of `S`, and a map constant on `S` is
determined by its restriction to the complement of `S`, which leaves `(2 ^ d) ^ (n - (k + 1))`
possibilities.
-/

theorem OMA.solution : type_of% @OMA.S_mo_319168.main := by
  intro n k d _
  classical
  have key : ∀ (w : Fin d → Bool) (S : Finset (Fin n)), S.card = k + 1 →
      (univ.filter (fun a : Fin n → Fin d → Bool => ∀ i ∈ S, a i = w)).card ≤
        (2 ^ d) ^ (n - (k + 1)) := by
    intro w S hS
    calc _ ≤ (univ : Finset (↥(Sᶜ) → Fin d → Bool)).card :=
          card_le_card_of_injOn (fun a i => a i.1) (fun _ _ => mem_univ _) ?_
      _ = (2 ^ d) ^ (n - (k + 1)) := by
          simp only [Finset.card_univ, Fintype.card_fun, card_bool, Fintype.card_fin,
            card_coe, card_compl, hS]
    intro a ha b hb hab
    have ha' := (mem_filter.1 ha).2
    have hb' := (mem_filter.1 hb).2
    funext i
    by_cases hi : i ∈ S
    · rw [ha' i hi, hb' i hi]
    · exact congrFun hab ⟨i, mem_compl.2 hi⟩
  rw [card_eq_fintype_card, Fintype.card_subtype]
  calc _ ≤ ((univ ×ˢ powersetCard (k + 1) univ).biUnion
        fun p : (Fin d → Bool) × Finset (Fin n) =>
          univ.filter fun a : Fin n → Fin d → Bool => ∀ i ∈ p.2, a i = p.1).card := by
        apply card_le_card
        intro a ha
        obtain ⟨w, hw⟩ := (mem_filter.1 ha).2
        obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq (succ_le_of_lt hw)
        rw [mem_biUnion]
        exact ⟨(w, S), mem_product.2 ⟨mem_univ _,
          mem_powersetCard.2 ⟨subset_univ _, hSc⟩⟩,
          mem_filter.2 ⟨mem_univ _, fun i hi => (mem_filter.1 (hS hi)).2⟩⟩
    _ ≤ ∑ p ∈ univ ×ˢ powersetCard (k + 1) (univ : Finset (Fin n)),
          ((2 : ℕ) ^ d) ^ (n - (k + 1)) := by
        refine card_biUnion_le.trans (sum_le_sum fun p hp => key p.1 p.2 ?_)
        exact (mem_powersetCard.1 (mem_product.1 hp).2).2
    _ = _ := by
        simp only [sum_const, card_product, Finset.card_univ,
          card_powersetCard, Fintype.card_fun, card_bool, Fintype.card_fin,
          smul_eq_mul]
