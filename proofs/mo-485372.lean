import OMAStatements.S_mo_485372
import Mathlib

namespace OMA.H485372
open OMA.S_mo_485372

variable {n : ℕ}

lemma greedy_mem (used : Block n) : ∀ (L : List (Block n)) (A : Block n),
    A ∈ greedy n used L → A ∈ L ∧ Disjoint A used
  | [], A, h => by simp [greedy] at h
  | B :: rest, A, h => by
    unfold greedy at h
    split_ifs at h with hB
    · rcases Finset.mem_insert.1 h with h | h
      · subst h; exact ⟨List.mem_cons_self .., hB⟩
      · obtain ⟨h1, h2⟩ := greedy_mem (used ∪ B) rest A h
        exact ⟨List.mem_cons_of_mem _ h1, (Finset.disjoint_union_right.1 h2).1⟩
    · obtain ⟨h1, h2⟩ := greedy_mem used rest A h
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩

lemma greedy_disj (used : Block n) : ∀ (L : List (Block n)) (A B : Block n),
    A ∈ greedy n used L → B ∈ greedy n used L → A ≠ B → Disjoint A B
  | [], A, B, h, _, _ => by simp [greedy] at h
  | C :: rest, A, B, hA, hB, hne => by
    unfold greedy at hA hB
    split_ifs at hA hB with hC
    · rcases Finset.mem_insert.1 hA with hA | hA <;> rcases Finset.mem_insert.1 hB with hB | hB
      · exact absurd (hA.trans hB.symm) hne
      · subst hA; exact ((Finset.disjoint_union_right.1 (greedy_mem _ rest B hB).2).2).symm
      · subst hB; exact (Finset.disjoint_union_right.1 (greedy_mem _ rest A hA).2).2
      · exact greedy_disj _ rest A B hA hB hne
    · exact greedy_disj _ rest A B hA hB hne

lemma greedy_charge (f : Block n → ℝ) (used : Block n) : ∀ (L : List (Block n)),
    (∀ A ∈ L, A.Nonempty) → L.Pairwise (fun A B => f B ≤ f A) →
    ∀ B ∈ L, ¬ Disjoint B used ∨ ∃ A ∈ greedy n used L, ¬ Disjoint A B ∧ f B ≤ f A
  | [], _, _, B, hB => by simp at hB
  | C :: rest, hne, hpw, B, hB => by
    rw [List.pairwise_cons] at hpw
    have hne' : ∀ A ∈ rest, A.Nonempty := fun A h => hne A (List.mem_cons_of_mem _ h)
    unfold greedy
    split_ifs with hC
    · rcases List.mem_cons.1 hB with hBC | hB'
      · right
        refine ⟨C, Finset.mem_insert_self _ _, ?_, by rw [hBC]⟩
        rw [hBC, Finset.not_disjoint_iff_nonempty_inter, Finset.inter_self]
        exact hne C (List.mem_cons_self ..)
      · rcases greedy_charge f (used ∪ C) rest hne' hpw.2 B hB' with h | ⟨A, hA, h1, h2⟩
        · rw [Finset.disjoint_union_right, not_and_or] at h
          rcases h with h | h
          · left; exact h
          · right; exact ⟨C, Finset.mem_insert_self _ _, fun h' => h h'.symm, hpw.1 B hB'⟩
        · right; exact ⟨A, Finset.mem_insert_of_mem hA, h1, h2⟩
    · rcases List.mem_cons.1 hB with hBC | hB'
      · left; rw [hBC]; exact hC
      · exact greedy_charge f used rest hne' hpw.2 B hB'

theorem X : type_of% @OMA.S_mo_485372.main := by
  intro n k f L hk hf hL hpw P
  set G := greedy n ∅ L with hG
  have hPdef : P = complete n G := rfl
  have hGL : ∀ A ∈ G, A.Nonempty ∧ A.card ≤ k := fun A hA => (hL A).1 (greedy_mem ∅ L A hA).1
  have hPmem : ∀ A, A ∈ P ↔ A ∈ G ∨ ∃ i, i ∉ G.biUnion id ∧ {i} = A := by
    intro A; rw [hPdef, complete]; simp
  have hsub : G ⊆ P := fun A hA => (hPmem A).2 (Or.inl hA)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro A hA
    rcases (hPmem A).1 hA with h | ⟨i, _, rfl⟩
    · exact hGL A h
    · exact ⟨Finset.singleton_nonempty i, by rw [Finset.card_singleton]; omega⟩
  · intro A hA B hB hAB
    have notin : ∀ C ∈ G, ∀ i, i ∉ G.biUnion id → Disjoint C {i} := by
      intro C hC i hi
      rw [Finset.disjoint_singleton_right]
      intro hiC; exact hi (Finset.mem_biUnion.2 ⟨C, hC, hiC⟩)
    rcases (hPmem A).1 hA with h | ⟨i, hi, rfl⟩ <;> rcases (hPmem B).1 hB with h' | ⟨j, hj, rfl⟩
    · exact greedy_disj ∅ L A B h h' hAB
    · exact notin A h j hj
    · exact (notin B h' i hi).symm
    · rw [Finset.disjoint_singleton]; intro hij; exact hAB (by rw [hij])
  · rw [Finset.eq_univ_iff_forall]
    intro i
    by_cases hi : i ∈ G.biUnion id
    · obtain ⟨C, hC, hiC⟩ := Finset.mem_biUnion.1 hi
      exact Finset.mem_biUnion.2 ⟨C, hsub hC, hiC⟩
    · exact Finset.mem_biUnion.2 ⟨{i}, (hPmem _).2 (Or.inr ⟨i, hi, rfl⟩), Finset.mem_singleton_self i⟩
  · intro Q hQ
    have hQL : ∀ B ∈ Q, B ∈ L := fun B hB => (hL B).2 (hQ.1 B hB)
    have hLne : ∀ A ∈ L, A.Nonempty := fun A h => ((hL A).1 h).1
    have step1 : ∀ B ∈ Q, f B ≤ ∑ A ∈ G, if ¬Disjoint A B then f A else 0 := by
      intro B hB
      rcases greedy_charge f ∅ L hLne hpw B (hQL B hB) with h | ⟨A, hA, h1, h2⟩
      · exact absurd (Finset.disjoint_empty_right B) h
      · calc f B ≤ f A := h2
          _ = if ¬Disjoint A B then f A else 0 := by rw [if_pos h1]
          _ ≤ _ := Finset.single_le_sum (f := fun A => if ¬Disjoint A B then f A else 0)
              (fun A _ => by split_ifs <;> simp [hf]) hA
    have step2 : ∀ A ∈ G, (∑ B ∈ Q, if ¬Disjoint A B then f A else 0) ≤ k * f A := by
      intro A hA
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (hf A)
      have hcard : (Q.filter fun B => ¬Disjoint A B).card ≤ A.card := by
        calc (Q.filter fun B => ¬Disjoint A B).card
            = ∑ B ∈ Q.filter (fun B => ¬Disjoint A B), 1 := by simp
          _ ≤ ∑ B ∈ Q.filter (fun B => ¬Disjoint A B), (A ∩ B).card := by
            apply Finset.sum_le_sum
            intro B hB
            have := (Finset.mem_filter.1 hB).2
            rw [Finset.not_disjoint_iff_nonempty_inter] at this
            exact this.card_pos
          _ = ((Q.filter fun B => ¬Disjoint A B).biUnion (fun B => A ∩ B)).card := by
            rw [Finset.card_biUnion]
            intro B hB B' hB' hne
            simp only [Finset.coe_filter, Set.mem_setOf_eq] at hB hB'
            exact (hQ.2.1 B hB.1 B' hB'.1 hne).mono Finset.inter_subset_right Finset.inter_subset_right
          _ ≤ A.card := Finset.card_le_card (Finset.biUnion_subset.2 (fun B _ => Finset.inter_subset_left))
      exact_mod_cast hcard.trans (hGL A hA).2
    calc total n f Q = ∑ B ∈ Q, f B := rfl
      _ ≤ ∑ B ∈ Q, ∑ A ∈ G, (if ¬Disjoint A B then f A else 0) := Finset.sum_le_sum step1
      _ = ∑ A ∈ G, ∑ B ∈ Q, (if ¬Disjoint A B then f A else 0) := Finset.sum_comm
      _ ≤ ∑ A ∈ G, (k:ℝ) * f A := Finset.sum_le_sum step2
      _ = k * ∑ A ∈ G, f A := by rw [Finset.mul_sum]
      _ ≤ k * total n f P := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hf _)
end OMA.H485372

theorem OMA.solution : type_of% @OMA.S_mo_485372.main := OMA.H485372.X
