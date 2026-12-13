import OMAReductions.R_Erdos101_erdos_101_R6_H2_R3_H2_R2

-- Step Erdos101.erdos_101.R6.H2.R3.H2.R2.H1: greedy. Take any b ∈ B into M and discard every
-- element sharing its f1-value or its f2-value. The two fibres through b have at most three
-- elements each and share b, so at most five elements leave per chosen one, giving
-- |B| ≤ 5 |M|, and f1, f2 are injective on M by construction.
-- Credit: @58trgrgy2s-oss

namespace OMA.P_Erdos101_erdos_101_R6_H2_R3_H2_R2_H1

theorem greedy2 {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (f1 : α → β) (f2 : α → γ) : ∀ (n : ℕ) (B : Finset α), B.card = n →
    (∀ q, (B.filter (fun b => f1 b = q)).card ≤ 3) →
    (∀ q, (B.filter (fun b => f2 b = q)).card ≤ 3) →
    ∃ M ⊆ B, B.card ≤ 5 * M.card ∧ Set.InjOn f1 (M : Set α) ∧ Set.InjOn f2 (M : Set α) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B hBn h1 h2
  rcases B.eq_empty_or_nonempty with hB | ⟨b, hb⟩
  · exact ⟨∅, by simp, by simp [hB], by simp, by simp⟩
  set B' := B.filter (fun x => f1 x ≠ f1 b ∧ f2 x ≠ f2 b) with hB'
  have hB'B : B' ⊆ B := Finset.filter_subset _ _
  have hbB' : b ∉ B' := by simp [hB']
  have hlt : B'.card < B.card :=
    Finset.card_lt_card (Finset.ssubset_iff_of_subset hB'B |>.2 ⟨b, hb, hbB'⟩)
  have hcard : B.card ≤ B'.card + 5 := by
    rw [← Finset.card_filter_add_card_filter_not (s := B)
      (fun x => f1 x ≠ f1 b ∧ f2 x ≠ f2 b)]
    have hg : (B.filter (fun x => f1 x ≠ f1 b ∧ f2 x ≠ f2 b)).card = B'.card := rfl
    have hsub : B.filter (fun x => ¬ (f1 x ≠ f1 b ∧ f2 x ≠ f2 b)) ⊆
        B.filter (fun x => f1 x = f1 b) ∪ B.filter (fun x => f2 x = f2 b) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h : f1 x = f1 b
      · exact Or.inl ⟨hx.1, h⟩
      · exact Or.inr ⟨hx.1, by by_contra h'; exact hx.2 ⟨h, h'⟩⟩
    have hinter : 1 ≤ (B.filter (fun x => f1 x = f1 b) ∩ B.filter (fun x => f2 x = f2 b)).card :=
      Finset.card_pos.2 ⟨b, by simp [hb]⟩
    have hu := Finset.card_union_add_card_inter (B.filter (fun x => f1 x = f1 b))
      (B.filter (fun x => f2 x = f2 b))
    have := Finset.card_le_card hsub
    have a1 := h1 (f1 b)
    have a2 := h2 (f2 b)
    omega
  obtain ⟨M', hM'B', hM'card, hi1, hi2⟩ := ih B'.card (by omega) B' rfl
    (fun q => (Finset.card_le_card (Finset.filter_subset_filter _ hB'B)).trans (h1 q))
    (fun q => (Finset.card_le_card (Finset.filter_subset_filter _ hB'B)).trans (h2 q))
  have hbM' : b ∉ M' := fun h => hbB' (hM'B' h)
  have hmem : ∀ x ∈ M', f1 x ≠ f1 b ∧ f2 x ≠ f2 b := by
    intro x hx
    have := hM'B' hx
    rw [hB', Finset.mem_filter] at this
    exact this.2
  refine ⟨insert b M', Finset.insert_subset hb (hM'B'.trans hB'B), ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hbM']; omega
  · rw [Finset.coe_insert, Set.injOn_insert (by exact_mod_cast hbM')]
    refine ⟨hi1, ?_⟩
    rintro ⟨x, hx, hxb⟩
    exact (hmem x hx).1 hxb
  · rw [Finset.coe_insert, Set.injOn_insert (by exact_mod_cast hbM')]
    refine ⟨hi2, ?_⟩
    rintro ⟨x, hx, hxb⟩
    exact (hmem x hx).2 hxb

end OMA.P_Erdos101_erdos_101_R6_H2_R3_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R3_H2_R2.H1 := by
  intro B f1 f2 h1 h2
  classical
  obtain ⟨M, hM, h⟩ := OMA.P_Erdos101_erdos_101_R6_H2_R3_H2_R2_H1.greedy2 f1 f2 B.card B rfl
    (fun q => by convert h1 q) (fun q => by convert h2 q)
  exact ⟨M, hM, h⟩
