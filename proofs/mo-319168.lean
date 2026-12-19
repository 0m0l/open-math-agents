import OMAStatements.S_mo_319168
import Mathlib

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
      (Finset.univ.filter (fun a : Fin n → Fin d → Bool => ∀ i ∈ S, a i = w)).card ≤
        (2 ^ d) ^ (n - (k + 1)) := by
    intro w S hS
    calc _ ≤ (Finset.univ : Finset (↥(Sᶜ) → Fin d → Bool)).card :=
          Finset.card_le_card_of_injOn (fun a i => a i.1) (fun _ _ => Finset.mem_univ _) ?_
      _ = (2 ^ d) ^ (n - (k + 1)) := by
          simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            Fintype.card_coe, Finset.card_compl, hS]
    intro a ha b hb hab
    have ha' := (Finset.mem_filter.1 ha).2
    have hb' := (Finset.mem_filter.1 hb).2
    funext i
    by_cases hi : i ∈ S
    · rw [ha' i hi, hb' i hi]
    · exact congrFun hab ⟨i, Finset.mem_compl.2 hi⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc _ ≤ ((Finset.univ ×ˢ Finset.powersetCard (k + 1) Finset.univ).biUnion
        fun p : (Fin d → Bool) × Finset (Fin n) =>
          Finset.univ.filter fun a : Fin n → Fin d → Bool => ∀ i ∈ p.2, a i = p.1).card := by
        apply Finset.card_le_card
        intro a ha
        obtain ⟨w, hw⟩ := (Finset.mem_filter.1 ha).2
        obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hw)
        rw [Finset.mem_biUnion]
        exact ⟨(w, S), Finset.mem_product.2 ⟨Finset.mem_univ _,
          Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hSc⟩⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i hi => (Finset.mem_filter.1 (hS hi)).2⟩⟩
    _ ≤ ∑ p ∈ Finset.univ ×ˢ Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin n)),
          ((2 : ℕ) ^ d) ^ (n - (k + 1)) := by
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p hp => key p.1 p.2 ?_)
        exact (Finset.mem_powersetCard.1 (Finset.mem_product.1 hp).2).2
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_product, Finset.card_univ,
          Finset.card_powersetCard, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          smul_eq_mul]
