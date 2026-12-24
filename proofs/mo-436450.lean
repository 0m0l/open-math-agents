import OMAStatements.S_mo_436450
import Mathlib

namespace OMA.P_mo_436450

open OMA.S_mo_436450 Finset Classical

def NX (B C : Finset ℕ) : Prop :=
  ∀ a ∈ B, ∀ b ∈ C, ∀ c ∈ B, ∀ d ∈ C, ¬ (a < b ∧ b < c ∧ c < d)

def Perm (S : Finset ℕ) (P : Finset (Finset ℕ)) : Prop :=
  (∀ B ∈ P, B.Nonempty) ∧ (∀ B ∈ P, B ⊆ S) ∧ (∀ x ∈ S, ∃ B ∈ P, x ∈ B) ∧
  (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) ∧ (∀ B ∈ P, ∀ C ∈ P, B ≠ C → NX B C)

noncomputable def wt (m : ℕ → ℕ) (P : Finset (Finset ℕ)) : ℕ := ∏ B ∈ P, m B.card

noncomputable def W (m : ℕ → ℕ) (S : Finset ℕ) : ℕ :=
  ∑ P ∈ S.powerset.powerset.filter (Perm S), wt m P

def Good (N : ℕ) (B : Finset ℕ) (P : Finset (Finset ℕ)) : Prop :=
  B ⊆ range N ∧ (∀ x ∈ range N, ∃ b ∈ B, b ≤ x) ∧ Perm (range N \ B) P ∧
  (∀ C ∈ P, NX B C ∧ NX C B)

noncomputable def GS (k N : ℕ) : Finset (Finset ℕ × Finset (Finset ℕ)) :=
  ((range N).powerset ×ˢ (range N).powerset.powerset).filter
    (fun x => x.1.card = k ∧ Good N x.1 x.2)

noncomputable def G (m : ℕ → ℕ) (k N : ℕ) : ℕ := ∑ x ∈ GS k N, wt m x.2

theorem perm_mem {S : Finset ℕ} {P : Finset (Finset ℕ)} (h : Perm S P) :
    P ∈ S.powerset.powerset := by
  rw [mem_powerset]; intro B hB; rw [mem_powerset]; exact h.2.1 B hB

theorem good_mem {N : ℕ} {B : Finset ℕ} {P : Finset (Finset ℕ)} (h : Good N B P) :
    (B, P) ∈ (range N).powerset ×ˢ (range N).powerset.powerset := by
  rw [mem_product]
  refine ⟨mem_powerset.2 h.1, ?_⟩
  rw [mem_powerset]; intro C hC; rw [mem_powerset]
  exact (h.2.2.1.2.1 C hC).trans sdiff_subset

theorem straddle {N : ℕ} {B : Finset ℕ} {P : Finset (Finset ℕ)} (hG : Good N B P) {b : ℕ}
    (hb : b ∈ B) : ∀ C ∈ P, (∀ x ∈ C, x < b) ∨ (∀ x ∈ C, b < x) := by
  intro C hC
  have hsub : ∀ x ∈ C, x ∈ range N ∧ x ∉ B := fun x hx =>
    mem_sdiff.1 (hG.2.2.1.2.1 C hC hx)
  have hne : ∀ x ∈ C, x ≠ b := fun x hx h => (hsub x hx).2 (h ▸ hb)
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x, hx, hxb⟩, ⟨y, hy, hyb⟩⟩ := hcon
  have hxb' : b < x := lt_of_le_of_ne hxb (hne x hx).symm
  have hyb' : y < b := lt_of_le_of_ne hyb (hne y hy)
  obtain ⟨b0, hb0, hb0y⟩ := hG.2.1 y (hsub y hy).1
  have h0 : b0 ≠ y := fun h => (hsub y hy).2 (h ▸ hb0)
  exact (hG.2.2.2 C hC).1 b0 hb0 y hy b hb x hx ⟨lt_of_le_of_ne hb0y h0, hyb', hxb'⟩

theorem fwd_good {N k : ℕ} {B : Finset ℕ} {P : Finset (Finset ℕ)} (hc : B.card = k + 1)
    (hG : Good N B P) :
    B.sup id ∈ range N ∧ B.sup id ∈ B ∧ (B.erase (B.sup id)).card = k ∧
    Good (B.sup id) (B.erase (B.sup id)) (P.filter fun C => ∀ x ∈ C, x < B.sup id) ∧
    Perm (Ico (B.sup id + 1) N) (P.filter fun C => ∀ x ∈ C, B.sup id < x) ∧
    (P.filter fun C => ∀ x ∈ C, x < B.sup id) ∪ (P.filter fun C => ∀ x ∈ C, B.sup id < x) = P ∧
    Disjoint (P.filter fun C => ∀ x ∈ C, x < B.sup id) (P.filter fun C => ∀ x ∈ C, B.sup id < x) := by
  have hne : B.Nonempty := card_pos.1 (by omega)
  have hbB : B.sup id ∈ B := by
    obtain ⟨i, hi, h⟩ := exists_mem_eq_sup B hne id
    rw [h]; exact hi
  have hle : ∀ x ∈ B, x ≤ B.sup id := fun x hx => le_sup (f := id) hx
  generalize B.sup id = b at hbB hle ⊢
  have hbN : b < N := mem_range.1 (hG.1 hbB)
  have hsub : ∀ C ∈ P, ∀ x ∈ C, x < N ∧ x ∉ B := fun C hC x hx => by
    have := mem_sdiff.1 (hG.2.2.1.2.1 C hC hx)
    exact ⟨mem_range.1 this.1, this.2⟩
  have hst := straddle hG hbB
  have hP := hG.2.2.1
  refine ⟨mem_range.2 hbN, hbB, by rw [card_erase_of_mem hbB]; omega, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x hx
    have h1 := mem_erase.1 hx
    exact mem_range.2 (lt_of_le_of_ne (hle x h1.2) h1.1)
  · intro x hx
    have hx' := mem_range.1 hx
    obtain ⟨b0, hb0, h0⟩ := hG.2.1 x (mem_range.2 (by omega))
    exact ⟨b0, mem_erase.2 ⟨by omega, hb0⟩, h0⟩
  · refine ⟨fun C hC => hP.1 C (mem_filter.1 hC).1, ?_, ?_,
      fun C hC D hD => hP.2.2.2.1 C (mem_filter.1 hC).1 D (mem_filter.1 hD).1,
      fun C hC D hD => hP.2.2.2.2 C (mem_filter.1 hC).1 D (mem_filter.1 hD).1⟩
    · intro C hC x hx
      have hC' := mem_filter.1 hC
      exact mem_sdiff.2 ⟨mem_range.2 (hC'.2 x hx),
        fun h => (hsub C hC'.1 x hx).2 (mem_of_mem_erase h)⟩
    · intro x hx
      have hx' := mem_sdiff.1 hx
      have hxb := mem_range.1 hx'.1
      have hxB : x ∉ B := fun h => hx'.2 (mem_erase.2 ⟨by omega, h⟩)
      obtain ⟨C, hC, hxC⟩ := hP.2.2.1 x (mem_sdiff.2 ⟨mem_range.2 (by omega), hxB⟩)
      refine ⟨C, mem_filter.2 ⟨hC, ?_⟩, hxC⟩
      rcases hst C hC with h | h
      · exact h
      · have := h x hxC; omega
  · intro C hC
    have hC' := (mem_filter.1 hC).1
    exact ⟨fun a ha b' hb' c hc d hd => (hG.2.2.2 C hC').1 a (mem_of_mem_erase ha) b' hb' c
        (mem_of_mem_erase hc) d hd,
      fun a ha b' hb' c hc d hd => (hG.2.2.2 C hC').2 a ha b' (mem_of_mem_erase hb') c hc d
        (mem_of_mem_erase hd)⟩
  · refine ⟨fun C hC => hP.1 C (mem_filter.1 hC).1, ?_, ?_,
      fun C hC D hD => hP.2.2.2.1 C (mem_filter.1 hC).1 D (mem_filter.1 hD).1,
      fun C hC D hD => hP.2.2.2.2 C (mem_filter.1 hC).1 D (mem_filter.1 hD).1⟩
    · intro C hC x hx
      have hC' := mem_filter.1 hC
      have := hC'.2 x hx
      exact mem_Ico.2 ⟨by omega, (hsub C hC'.1 x hx).1⟩
    · intro x hx
      have hx' := mem_Ico.1 hx
      have hxB : x ∉ B := fun h => by have := hle x h; omega
      obtain ⟨C, hC, hxC⟩ := hP.2.2.1 x (mem_sdiff.2 ⟨mem_range.2 hx'.2, hxB⟩)
      refine ⟨C, mem_filter.2 ⟨hC, ?_⟩, hxC⟩
      rcases hst C hC with h | h
      · have := h x hxC; omega
      · exact h
  · ext C
    rw [mem_union, mem_filter, mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hC
      rcases hst C hC with h | h
      · exact Or.inl ⟨hC, h⟩
      · exact Or.inr ⟨hC, h⟩
  · rw [disjoint_left]
    intro C h1 h2
    obtain ⟨x, hx⟩ := hP.1 C (mem_filter.1 h1).1
    have := (mem_filter.1 h1).2 x hx
    have := (mem_filter.1 h2).2 x hx
    omega

theorem bwd_good {N k b : ℕ} {B' : Finset ℕ} {P' Q : Finset (Finset ℕ)} (hb : b ∈ range N)
    (hc : B'.card = k) (hG : Good b B' P') (hQ : Perm (Ico (b + 1) N) Q) :
    (insert b B').card = k + 1 ∧ Good N (insert b B') (P' ∪ Q) ∧ (insert b B').sup id = b ∧
    (insert b B').erase b = B' ∧ (P' ∪ Q).filter (fun C => ∀ x ∈ C, x < b) = P' ∧
    (P' ∪ Q).filter (fun C => ∀ x ∈ C, b < x) = Q ∧ Disjoint P' Q := by
  have hbN := mem_range.1 hb
  have hBlt : ∀ x ∈ B', x < b := fun x hx => mem_range.1 (hG.1 hx)
  have hbn : b ∉ B' := fun h => lt_irrefl _ (hBlt b h)
  have hP := hG.2.2.1
  have hPlt : ∀ C ∈ P', ∀ x ∈ C, x < b ∧ x ∉ B' := fun C hC x hx => by
    have := mem_sdiff.1 (hP.2.1 C hC hx)
    exact ⟨mem_range.1 this.1, this.2⟩
  have hQgt : ∀ C ∈ Q, ∀ x ∈ C, b < x ∧ x < N := fun C hC x hx => by
    have := mem_Ico.1 (hQ.2.1 C hC hx)
    exact ⟨by omega, this.2⟩
  have hBle : ∀ y ∈ insert b B', y ≤ b := fun y hy => by
    rcases mem_insert.1 hy with h | h
    · exact h.le
    · exact (hBlt y h).le
  have hdis : Disjoint P' Q := by
    rw [disjoint_left]
    intro C h1 h2
    obtain ⟨x, hx⟩ := hP.1 C h1
    have := (hPlt C h1 x hx).1
    have := (hQgt C h2 x hx).1
    omega
  refine ⟨by rw [card_insert_of_notMem hbn, hc], ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_,
    erase_insert hbn, ?_, ?_, hdis⟩
  · intro x hx
    rcases mem_insert.1 hx with h | h
    · rw [h]; exact hb
    · exact mem_range.2 (by have := hBlt x h; omega)
  · intro x hx
    by_cases h : x < b
    · obtain ⟨b0, hb0, h0⟩ := hG.2.1 x (mem_range.2 h)
      exact ⟨b0, mem_insert_of_mem hb0, h0⟩
    · exact ⟨b, mem_insert_self _ _, by omega⟩
  · intro C hC
    rcases mem_union.1 hC with h | h
    · exact hP.1 C h
    · exact hQ.1 C h
  · intro C hC x hx
    rw [mem_sdiff, mem_range, mem_insert]
    rcases mem_union.1 hC with h | h
    · have := hPlt C h x hx
      exact ⟨by omega, fun h' => h'.elim (fun e => by omega) this.2⟩
    · have := hQgt C h x hx
      exact ⟨this.2, fun h' => h'.elim (fun e => by omega) (fun e => by have := hBlt x e; omega)⟩
  · intro x hx
    have hx' := mem_sdiff.1 hx
    have hxN := mem_range.1 hx'.1
    have hxb : x ≠ b := fun h => hx'.2 (h ▸ mem_insert_self _ _)
    have hxB : x ∉ B' := fun h => hx'.2 (mem_insert_of_mem h)
    by_cases h : x < b
    · obtain ⟨C, hC, hxC⟩ := hP.2.2.1 x (mem_sdiff.2 ⟨mem_range.2 h, hxB⟩)
      exact ⟨C, mem_union_left _ hC, hxC⟩
    · obtain ⟨C, hC, hxC⟩ := hQ.2.2.1 x (mem_Ico.2 ⟨by omega, hxN⟩)
      exact ⟨C, mem_union_right _ hC, hxC⟩
  · intro C hC D hD hne
    rcases mem_union.1 hC with h | h <;> rcases mem_union.1 hD with h' | h'
    · exact hP.2.2.2.1 C h D h' hne
    · rw [disjoint_left]; intro x h1 h2
      have := (hPlt C h x h1).1; have := (hQgt D h' x h2).1; omega
    · rw [disjoint_left]; intro x h1 h2
      have := (hQgt C h x h1).1; have := (hPlt D h' x h2).1; omega
    · exact hQ.2.2.2.1 C h D h' hne
  · intro C hC D hD hne
    rcases mem_union.1 hC with h | h <;> rcases mem_union.1 hD with h' | h'
    · exact hP.2.2.2.2 C h D h' hne
    · intro a ha b' hb' c hc' d hd hh
      have := (hPlt C h c hc').1; have := (hQgt D h' b' hb').1; omega
    · intro a ha b' hb' c hc' d hd hh
      have := (hQgt C h a ha).1; have := (hPlt D h' b' hb').1; omega
    · exact hQ.2.2.2.2 C h D h' hne
  · intro C hC
    rcases mem_union.1 hC with h | h
    · constructor
      · intro a ha x hx c hc' d hd hh
        have hxl := (hPlt C h x hx).1
        have hdl := (hPlt C h d hd).1
        have hc1 : c ∈ B' := by
          rcases mem_insert.1 hc' with e | e
          · omega
          · exact e
        have ha1 : a ∈ B' := by
          rcases mem_insert.1 ha with e | e
          · omega
          · exact e
        exact (hG.2.2.2 C h).1 a ha1 x hx c hc1 d hd hh
      · intro a ha y hy c hc' d hd hh
        have hal := hPlt C h a ha
        have hcl := (hPlt C h c hc').1
        have hy1 : y ∈ B' := by
          rcases mem_insert.1 hy with e | e
          · omega
          · exact e
        rcases mem_insert.1 hd with e | e
        · obtain ⟨b0, hb0, h0⟩ := hG.2.1 a (mem_range.2 hal.1)
          have hne : b0 ≠ a := fun e' => hal.2 (e' ▸ hb0)
          exact (hG.2.2.2 C h).1 b0 hb0 a ha y hy1 c hc'
            ⟨lt_of_le_of_ne h0 hne, hh.1, hh.2.1⟩
        · exact (hG.2.2.2 C h).2 a ha y hy1 c hc' d e hh
    · constructor
      · intro a ha x hx c hc' d hd hh
        have := (hQgt C h x hx).1; have := hBle c hc'; omega
      · intro a ha y hy c hc' d hd hh
        have := (hQgt C h a ha).1; have := hBle y hy; omega
  · rw [sup_insert]
    exact sup_eq_left.2 (Finset.sup_le fun x hx => (hBlt x hx).le)
  · ext C
    rw [mem_filter, mem_union]
    constructor
    · rintro ⟨h | h, h2⟩
      · exact h
      · obtain ⟨x, hx⟩ := hQ.1 C h
        have := (hQgt C h x hx).1; have := h2 x hx; omega
    · intro h
      exact ⟨Or.inl h, fun x hx => (hPlt C h x hx).1⟩
  · ext C
    rw [mem_filter, mem_union]
    constructor
    · rintro ⟨h | h, h2⟩
      · obtain ⟨x, hx⟩ := hP.1 C h
        have := (hPlt C h x hx).1; have := h2 x hx; omega
      · exact h
    · intro h
      exact ⟨Or.inr h, fun x hx => (hQgt C h x hx).1⟩

theorem wt_union (m : ℕ → ℕ) {P Q : Finset (Finset ℕ)} (h : Disjoint P Q) :
    wt m (P ∪ Q) = wt m P * wt m Q := prod_union h

theorem G_succ (m : ℕ → ℕ) (k N : ℕ) :
    G m (k + 1) N = ∑ b ∈ range N, G m k b * W m (Ico (b + 1) N) := by
  have e1 : ∀ b ∈ range N, G m k b * W m (Ico (b + 1) N) =
      ∑ y ∈ GS k b ×ˢ (Ico (b + 1) N).powerset.powerset.filter (Perm (Ico (b + 1) N)),
        wt m y.1.2 * wt m y.2 := by
    intro b _
    unfold G W
    rw [sum_mul_sum, ← sum_product']
  rw [sum_congr rfl e1, sum_sigma']
  unfold G
  refine sum_nbij' (fun x => ⟨x.1.sup id, ((x.1.erase (x.1.sup id),
      x.2.filter fun C => ∀ y ∈ C, y < x.1.sup id), x.2.filter fun C => ∀ y ∈ C, x.1.sup id < y)⟩)
    (fun z => (insert z.1 z.2.1.1, z.2.1.2 ∪ z.2.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨B, P⟩ hx
    obtain ⟨-, hc, hG⟩ := mem_filter.1 hx
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := fwd_good hc hG
    rw [mem_sigma]
    refine ⟨h1, ?_⟩
    rw [mem_product]
    exact ⟨mem_filter.2 ⟨good_mem h4, h3, h4⟩, mem_filter.2 ⟨perm_mem h5, h5⟩⟩
  · rintro ⟨b, ⟨B', P'⟩, Q⟩ hz
    obtain ⟨hb, hz2⟩ := mem_sigma.1 hz
    obtain ⟨hz3, hz4⟩ := mem_product.1 hz2
    obtain ⟨-, hc, hG⟩ := mem_filter.1 hz3
    obtain ⟨h1, h2, -⟩ := bwd_good hb hc hG (mem_filter.1 hz4).2
    exact mem_filter.2 ⟨good_mem h2, h1, h2⟩
  · rintro ⟨B, P⟩ hx
    obtain ⟨-, hc, hG⟩ := mem_filter.1 hx
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := fwd_good hc hG
    simp only
    rw [insert_erase h2, h6]
  · rintro ⟨b, ⟨B', P'⟩, Q⟩ hz
    obtain ⟨hb, hz2⟩ := mem_sigma.1 hz
    obtain ⟨hz3, hz4⟩ := mem_product.1 hz2
    obtain ⟨-, hc, hG⟩ := mem_filter.1 hz3
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := bwd_good hb hc hG (mem_filter.1 hz4).2
    simp only
    rw [h3, h4, h5, h6]
  · rintro ⟨B, P⟩ hx
    obtain ⟨-, hc, hG⟩ := mem_filter.1 hx
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := fwd_good hc hG
    simp only
    rw [← wt_union m h7, h6]

theorem G_lt (m : ℕ → ℕ) {k N : ℕ} (h : N < k) : G m k N = 0 := by
  unfold G
  apply sum_eq_zero
  intro x hx
  exfalso
  obtain ⟨h1, hc, -⟩ := mem_filter.1 hx
  have := card_le_card (mem_powerset.1 (mem_product.1 h1).1)
  rw [card_range] at this
  omega

theorem perm_empty {P : Finset (Finset ℕ)} (h : Perm ∅ P) : P = ∅ := by
  apply eq_empty_of_forall_notMem
  intro B hB
  obtain ⟨x, hx⟩ := h.1 B hB
  exact absurd (h.2.1 B hB hx) (notMem_empty x)

theorem perm_empty' : Perm ∅ (∅ : Finset (Finset ℕ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp

theorem W_empty (m : ℕ → ℕ) : W m ∅ = 1 := by
  unfold W
  rw [sum_eq_single ∅]
  · simp [wt]
  · intro P hP hne
    exact absurd (perm_empty (mem_filter.1 hP).2) hne
  · intro h
    exact absurd (mem_filter.2 ⟨perm_mem perm_empty', perm_empty'⟩) h

theorem G_zero (m : ℕ → ℕ) (N : ℕ) : G m 0 N = if N = 0 then 1 else 0 := by
  unfold G
  split_ifs with h
  · subst h
    rw [sum_eq_single (∅, ∅)]
    · simp [wt]
    · rintro ⟨B, P⟩ hx hne
      exfalso
      obtain ⟨-, hc, hG⟩ := mem_filter.1 hx
      have hB : B = ∅ := card_eq_zero.1 hc
      subst hB
      have hP := hG.2.2.1
      rw [range_zero, sdiff_empty] at hP
      have hP' : P = ∅ := perm_empty hP
      exact hne (by rw [hP'])
    · intro h
      exfalso
      apply h
      refine mem_filter.2 ⟨by simp, by simp, ?_⟩
      refine ⟨by simp, by simp, ?_, by simp⟩
      rw [range_zero, sdiff_empty]
      exact perm_empty'
  · apply sum_eq_zero
    rintro ⟨B, P⟩ hx
    exfalso
    obtain ⟨-, hc, hG⟩ := mem_filter.1 hx
    have hB : B = ∅ := card_eq_zero.1 hc
    subst hB
    obtain ⟨b, hb, -⟩ := hG.2.1 0 (mem_range.2 (Nat.pos_of_ne_zero h))
    exact absurd hb (notMem_empty b)

noncomputable def F (w : ℕ → ℕ) (L k M : ℕ) : ℕ :=
  ∑ g ∈ univ.filter (fun g : Fin k → Fin L => ∑ j, (g j).val = M), ∏ j, w (g j).val

theorem F_zero (w : ℕ → ℕ) (L M : ℕ) : F w L 0 M = if M = 0 then 1 else 0 := by
  unfold F
  rw [sum_filter]
  simp [eq_comm]

theorem F_succ (w : ℕ → ℕ) (L k M : ℕ) :
    F w L (k + 1) M = ∑ a : Fin L, if a.val ≤ M then w a.val * F w L k (M - a.val) else 0 := by
  unfold F
  rw [sum_filter, ← (Fin.consEquiv (fun _ => Fin L)).sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ]
  split_ifs with h
  · rw [mul_sum, sum_filter]
    apply sum_congr rfl
    intro g _
    by_cases h2 : ∑ j, (g j).val = M - a.val
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]
  · apply sum_eq_zero
    intro g _
    rw [if_neg (by omega)]

def phi (c a : ℕ) (B : Finset (Fin a)) : Finset ℕ := B.image (fun x => c + x.val)

noncomputable def psi (c a : ℕ) (B : Finset ℕ) : Finset (Fin a) :=
  univ.filter (fun x => c + x.val ∈ B)

theorem mem_phi {c a : ℕ} {B : Finset (Fin a)} {y : ℕ} :
    y ∈ phi c a B ↔ ∃ x ∈ B, c + x.val = y := by
  simp [phi]

theorem mem_psi {c a : ℕ} {B : Finset ℕ} {x : Fin a} : x ∈ psi c a B ↔ c + x.val ∈ B := by
  simp [psi]

theorem psi_phi (c a : ℕ) (B : Finset (Fin a)) : psi c a (phi c a B) = B := by
  ext x
  rw [mem_psi, mem_phi]
  constructor
  · rintro ⟨x', hx', h⟩
    have : x' = x := Fin.ext (by omega)
    rw [← this]; exact hx'
  · intro h
    exact ⟨x, h, rfl⟩

theorem phi_psi {c a : ℕ} {B : Finset ℕ} (h : B ⊆ Ico c (c + a)) :
    phi c a (psi c a B) = B := by
  ext y
  rw [mem_phi]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact mem_psi.1 hx
  · intro hy
    have := mem_Ico.1 (h hy)
    refine ⟨⟨y - c, by omega⟩, mem_psi.2 ?_, ?_⟩
    · show c + (y - c) ∈ B
      rw [Nat.add_sub_cancel' this.1]; exact hy
    · show c + (y - c) = y
      omega

theorem T1 {c a : ℕ} {P : Finset (Finset (Fin a))} (h : permitted P) :
    Perm (Ico c (c + a)) (P.image (phi c a)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨B0, hB0, rfl⟩ := mem_image.1 hB
    obtain ⟨x, hx⟩ := h2 B0 hB0
    exact ⟨c + x.val, mem_phi.2 ⟨x, hx, rfl⟩⟩
  · intro B hB y hy
    obtain ⟨B0, hB0, rfl⟩ := mem_image.1 hB
    obtain ⟨x, hx, rfl⟩ := mem_phi.1 hy
    exact mem_Ico.2 ⟨by omega, by have := x.2; omega⟩
  · intro y hy
    have hy' := mem_Ico.1 hy
    obtain ⟨B, ⟨hB, hxB⟩, -⟩ := h1 ⟨y - c, by omega⟩
    refine ⟨phi c a B, mem_image_of_mem _ hB, mem_phi.2 ⟨_, hxB, ?_⟩⟩
    show c + (y - c) = y
    omega
  · intro B hB C hC hne
    obtain ⟨B0, hB0, rfl⟩ := mem_image.1 hB
    obtain ⟨C0, hC0, rfl⟩ := mem_image.1 hC
    rw [disjoint_left]
    intro y hy1 hy2
    obtain ⟨x, hx, rfl⟩ := mem_phi.1 hy1
    obtain ⟨x', hx', e⟩ := mem_phi.1 hy2
    have : x' = x := Fin.ext (by omega)
    subst this
    exact hne (by rw [(h1 x').unique ⟨hB0, hx⟩ ⟨hC0, hx'⟩])
  · intro B hB C hC hne
    obtain ⟨B0, hB0, rfl⟩ := mem_image.1 hB
    obtain ⟨C0, hC0, rfl⟩ := mem_image.1 hC
    have hne0 : B0 ≠ C0 := fun e => hne (by rw [e])
    intro p hp q hq r hr s hs hh
    obtain ⟨p', hp', rfl⟩ := mem_phi.1 hp
    obtain ⟨q', hq', rfl⟩ := mem_phi.1 hq
    obtain ⟨r', hr', rfl⟩ := mem_phi.1 hr
    obtain ⟨s', hs', rfl⟩ := mem_phi.1 hs
    exact h3 B0 hB0 C0 hC0 hne0 ⟨p', q', r', s', Fin.lt_def.2 (by omega), Fin.lt_def.2 (by omega),
      Fin.lt_def.2 (by omega), hp', hr', hq', hs'⟩

theorem T2 {c a : ℕ} {P' : Finset (Finset ℕ)} (h : Perm (Ico c (c + a)) P') :
    permitted (P'.image (psi c a)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro x
    obtain ⟨B, hB, hxB⟩ := h3 (c + x.val) (mem_Ico.2 ⟨by omega, by have := x.2; omega⟩)
    refine ⟨psi c a B, ⟨mem_image_of_mem _ hB, mem_psi.2 hxB⟩, ?_⟩
    rintro D ⟨hD, hxD⟩
    obtain ⟨D0, hD0, rfl⟩ := mem_image.1 hD
    have hx2 := mem_psi.1 hxD
    by_contra hne
    have hne' : D0 ≠ B := fun e => hne (by rw [e])
    exact (disjoint_left.1 (h4 D0 hD0 B hB hne')) hx2 hxB
  · intro B hB
    obtain ⟨B0, hB0, rfl⟩ := mem_image.1 hB
    obtain ⟨y, hy⟩ := h1 B0 hB0
    have := mem_Ico.1 (h2 B0 hB0 hy)
    refine ⟨⟨y - c, by omega⟩, mem_psi.2 ?_⟩
    show c + (y - c) ∈ B0
    rw [Nat.add_sub_cancel' this.1]; exact hy
  · intro B hB C hC hne
    obtain ⟨B0, hB0, rfl⟩ := mem_image.1 hB
    obtain ⟨C0, hC0, rfl⟩ := mem_image.1 hC
    have hne0 : B0 ≠ C0 := fun e => hne (by rw [e])
    rintro ⟨p, q, r, s, hpq, hqr, hrs, hp, hr, hq, hs⟩
    have := Fin.lt_def.1 hpq
    have := Fin.lt_def.1 hqr
    have := Fin.lt_def.1 hrs
    exact h5 B0 hB0 C0 hC0 hne0 _ (mem_psi.1 hp) _ (mem_psi.1 hq) _ (mem_psi.1 hr) _ (mem_psi.1 hs)
      ⟨by omega, by omega, by omega⟩

theorem T (m : ℕ → ℕ) (c a : ℕ) : W m (Ico c (c + a)) = weightCount m a := by
  unfold weightCount W
  symm
  refine sum_nbij' (fun P => P.image (phi c a)) (fun P' => P'.image (psi c a)) ?_ ?_ ?_ ?_ ?_
  · intro P hP
    have := T1 (c := c) (mem_filter.1 hP).2
    exact mem_filter.2 ⟨perm_mem this, this⟩
  · intro P' hP'
    exact mem_filter.2 ⟨mem_univ _, T2 (mem_filter.1 hP').2⟩
  · intro P _
    rw [image_image]
    have : (psi c a ∘ phi c a) = id := funext (psi_phi c a)
    rw [this, image_id]
  · intro P' hP'
    rw [image_image]
    have h2 := (mem_filter.1 hP').2.2.1
    exact (image_congr (fun B hB => phi_psi (h2 B (mem_coe.1 hB)))).trans image_id
  · intro P _
    unfold wt
    rw [prod_image]
    · apply prod_congr rfl
      intro B _
      rw [phi, card_image_of_injective]
      intro x y h
      exact Fin.ext (by simpa using h)
    · intro B _ C _ h
      have := congrArg (psi c a) h
      rwa [psi_phi, psi_phi] at this

theorem G_eq (m : ℕ → ℕ) (L : ℕ) :
    ∀ k M, M < L → G m k (k + M) = F (weightCount m) L k M := by
  intro k
  induction k with
  | zero =>
    intro M _
    rw [G_zero, F_zero]
    simp
  | succ k ih =>
    intro M hM
    rw [G_succ, F_succ, show k + 1 + M = k + (M + 1) by omega, sum_range_add,
      sum_eq_zero (fun b hb => by rw [G_lt m (mem_range.1 hb), zero_mul]), zero_add,
      Fin.sum_univ_eq_sum_range
        (fun a => if a ≤ M then weightCount m a * F (weightCount m) L k (M - a) else 0) L,
      ← sum_filter, show (range L).filter (fun a => a ≤ M) = range (M + 1) by
        ext a; simp; omega]
    conv_rhs => rw [← sum_range_reflect]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.1 hj
    have e1 : M + 1 - 1 - j = M - j := by omega
    have e2 : M - (M - j) = j := by omega
    rw [ih j (by omega), show Ico (k + j + 1) (k + (M + 1)) = Ico (k + j + 1) (k + j + 1 + (M - j)) by
      congr 1; omega, T, e1, e2, mul_comm]

noncomputable def B0 (P : Finset (Finset ℕ)) : Finset ℕ := (P.filter (fun C => 0 ∈ C)).sup id

theorem B0_eq {S : Finset ℕ} {P : Finset (Finset ℕ)} (h : Perm S P) {B : Finset ℕ} (hB : B ∈ P)
    (h0 : 0 ∈ B) : B0 P = B := by
  have : P.filter (fun C => 0 ∈ C) = {B} := by
    ext C
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hC, hC0⟩
      by_contra hne
      exact disjoint_left.1 (h.2.2.2.1 C hC B hB hne) hC0 h0
    · rintro rfl
      exact ⟨hB, h0⟩
  rw [B0, this, sup_singleton]; rfl

theorem fwdW {N : ℕ} (hN : 0 < N) {P : Finset (Finset ℕ)} (h : Perm (range N) P) :
    B0 P ∈ P ∧ (B0 P).card ∈ Icc 1 N ∧ Good N (B0 P) (P.erase (B0 P)) := by
  obtain ⟨B, hB, h0⟩ := h.2.2.1 0 (mem_range.2 hN)
  rw [B0_eq h hB h0]
  refine ⟨hB, ?_, h.2.1 B hB, fun x _ => ⟨0, h0, Nat.zero_le x⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have := card_le_card (h.2.1 B hB)
    rw [card_range] at this
    exact mem_Icc.2 ⟨card_pos.2 ⟨0, h0⟩, this⟩
  · intro C hC
    exact h.1 C (mem_of_mem_erase hC)
  · intro C hC x hx
    have hC' := mem_erase.1 hC
    exact mem_sdiff.2 ⟨h.2.1 C hC'.2 hx,
      fun hxB => disjoint_left.1 (h.2.2.2.1 C hC'.2 B hB hC'.1) hx hxB⟩
  · intro x hx
    have hx' := mem_sdiff.1 hx
    obtain ⟨C, hC, hxC⟩ := h.2.2.1 x hx'.1
    exact ⟨C, mem_erase.2 ⟨fun e => hx'.2 (e ▸ hxC), hC⟩, hxC⟩
  · intro C hC D hD
    exact h.2.2.2.1 C (mem_of_mem_erase hC) D (mem_of_mem_erase hD)
  · intro C hC D hD
    exact h.2.2.2.2 C (mem_of_mem_erase hC) D (mem_of_mem_erase hD)
  · intro C hC
    have hC' := mem_erase.1 hC
    exact ⟨h.2.2.2.2 B hB C hC'.2 (Ne.symm hC'.1), h.2.2.2.2 C hC'.2 B hB hC'.1⟩

theorem bwdW {N : ℕ} {B : Finset ℕ} {P' : Finset (Finset ℕ)} (hc : B.card ∈ Icc 1 N)
    (hG : Good N B P') :
    Perm (range N) (insert B P') ∧ B ∉ P' ∧ B0 (insert B P') = B := by
  obtain ⟨y, hy⟩ : B.Nonempty := card_pos.1 (mem_Icc.1 hc).1
  have hP := hG.2.2.1
  have hsub : ∀ C ∈ P', ∀ x ∈ C, x ∈ range N ∧ x ∉ B := fun C hC x hx =>
    mem_sdiff.1 (hP.2.1 C hC hx)
  have hBn : B ∉ P' := fun h => (hsub B h y hy).2 hy
  have h0 : 0 ∈ B := by
    obtain ⟨b, hb, hb0⟩ := hG.2.1 0 (mem_range.2 (by have := mem_range.1 (hG.1 hy); omega))
    have : b = 0 := by omega
    rw [← this]; exact hb
  have hPerm : Perm (range N) (insert B P') := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro C hC
      rcases mem_insert.1 hC with e | h
      · subst e; exact ⟨y, hy⟩
      · exact hP.1 C h
    · intro C hC
      rcases mem_insert.1 hC with e | h
      · subst e; exact hG.1
      · exact fun x hx => (hsub C h x hx).1
    · intro x hx
      by_cases hxB : x ∈ B
      · exact ⟨B, mem_insert_self _ _, hxB⟩
      · obtain ⟨C, hC, hxC⟩ := hP.2.2.1 x (mem_sdiff.2 ⟨hx, hxB⟩)
        exact ⟨C, mem_insert_of_mem hC, hxC⟩
    · intro C hC D hD hne
      rcases mem_insert.1 hC with e | h <;> rcases mem_insert.1 hD with e' | h'
      · exact absurd (e.trans e'.symm) hne
      · rw [e, disjoint_left]; intro x h1 h2; exact (hsub D h' x h2).2 h1
      · rw [e', disjoint_left]; intro x h1 h2; exact (hsub C h x h1).2 h2
      · exact hP.2.2.2.1 C h D h' hne
    · intro C hC D hD hne
      rcases mem_insert.1 hC with e | h <;> rcases mem_insert.1 hD with e' | h'
      · exact absurd (e.trans e'.symm) hne
      · rw [e]; exact (hG.2.2.2 D h').1
      · rw [e']; exact (hG.2.2.2 C h).2
      · exact hP.2.2.2.2 C h D h' hne
  exact ⟨hPerm, hBn, B0_eq hPerm (mem_insert_self _ _) h0⟩

theorem W_range (m : ℕ → ℕ) {N : ℕ} (hN : 0 < N) :
    W m (range N) = ∑ k ∈ Icc 1 N, m k * G m k N := by
  have e1 : ∀ k ∈ Icc 1 N, m k * G m k N = ∑ x ∈ GS k N, m k * wt m x.2 := by
    intro k _
    unfold G
    rw [mul_sum]
  rw [sum_congr rfl e1, sum_sigma']
  unfold W
  refine sum_nbij' (fun P => ⟨(B0 P).card, (B0 P, P.erase (B0 P))⟩)
    (fun z => insert z.2.1 z.2.2) ?_ ?_ ?_ ?_ ?_
  · intro P hP
    obtain ⟨h1, h2, h3⟩ := fwdW hN (mem_filter.1 hP).2
    exact mem_sigma.2 ⟨h2, mem_filter.2 ⟨good_mem h3, rfl, h3⟩⟩
  · rintro ⟨k, B, P'⟩ hz
    obtain ⟨hk, hz2⟩ := mem_sigma.1 hz
    obtain ⟨-, hc, hG⟩ := mem_filter.1 hz2
    simp only at hc hG hk ⊢
    subst hc
    obtain ⟨h1, -, -⟩ := bwdW hk hG
    exact mem_filter.2 ⟨perm_mem h1, h1⟩
  · intro P hP
    obtain ⟨h1, h2, h3⟩ := fwdW hN (mem_filter.1 hP).2
    exact insert_erase h1
  · rintro ⟨k, B, P'⟩ hz
    obtain ⟨hk, hz2⟩ := mem_sigma.1 hz
    obtain ⟨-, hc, hG⟩ := mem_filter.1 hz2
    simp only at hc hG hk ⊢
    subst hc
    obtain ⟨h1, h2, h3⟩ := bwdW hk hG
    rw [h3, erase_insert h2]
  · intro P hP
    obtain ⟨h1, h2, h3⟩ := fwdW hN (mem_filter.1 hP).2
    simp only
    unfold wt
    rw [mul_prod_erase P (fun B => m B.card) h1]

end OMA.P_mo_436450

open OMA.S_mo_436450 OMA.P_mo_436450 in
theorem OMA.solution : type_of% @OMA.S_mo_436450.main := by
  intro m
  constructor
  · rw [← T m 0 0]
    simpa using W_empty m
  · intro n
    rw [← T m 0 (n + 1), show Finset.Ico 0 (0 + (n + 1)) = Finset.range (n + 1) by
      rw [zero_add, Finset.range_eq_Ico], W_range m (Nat.succ_pos n)]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_Icc.1 hk
    have := G_eq m (n + 1) k (n + 1 - k) (by omega)
    rw [show k + (n + 1 - k) = n + 1 by omega] at this
    rw [this]
    rfl
