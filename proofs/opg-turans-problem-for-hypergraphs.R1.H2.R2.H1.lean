-- Credit: @longvvy
import OMAReductions.R_opg_turans_problem_for_hypergraphs_R1_H2_R2
import Mathlib

open Finset

namespace TuranAux

variable {α : Type*} [DecidableEq α]

lemma two_choose (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd

lemma six_choose_three (k : ℕ) : 6 * k.choose 3 = k * (k - 1) * (k - 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : (k + 1).choose 3 = k.choose 2 + k.choose 3 := Nat.choose_succ_succ' k 2
    have h2 := two_choose k
    rw [h, mul_add, ih]
    rcases k with _ | _ | j
    · simp
    · simp
    · have e1 : j + 1 + 1 + 1 - 2 = j + 1 := by omega
      have e2 : j + 1 + 1 - 1 = j + 1 := by omega
      have e3 : j + 1 + 1 + 1 - 1 = j + 1 + 1 := by omega
      have e4 : j + 1 + 1 - 2 = j := by omega
      try simp only [e1, e2, e3, e4] at h2
      try simp only [e1, e2, e3, e4] at ih
      try simp only [e1, e2, e3, e4]
      nlinarith [h2, ih]

lemma split_card (A B m : Finset α) (hdis : Disjoint A B) (hmAB : m ⊆ A ∪ B) :
    (m ∩ A).card + (m ∩ B).card = m.card := by
  rw [← card_union_of_disjoint (disjoint_of_subset_left inter_subset_right
    (disjoint_of_subset_right inter_subset_right hdis))]
  congr 1
  ext x
  simp only [mem_union, mem_inter]
  constructor
  · intro h
    tauto
  · intro hx
    have := hmAB hx
    rw [mem_union] at this
    tauto

lemma pairs_containing (B : Finset α) (b : α) (hb : b ∈ B) :
    ((B.powersetCard 2).filter (fun p => b ∈ p)).card ≤ B.card - 1 := by
  have hsub : (B.powersetCard 2).filter (fun p => b ∈ p) ⊆
      (B.erase b).image (fun x => ({b, x} : Finset α)) := by
    intro p hp
    rw [mem_filter, mem_powersetCard] at hp
    obtain ⟨⟨hpB, hp2⟩, hbp⟩ := hp
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hp2
    rw [mem_image]
    have hx : x ∈ B := hpB (by simp)
    have hy : y ∈ B := hpB (by simp)
    rcases (by simpa using hbp : b = x ∨ b = y) with h | h
    · exact ⟨y, mem_erase.mpr ⟨fun h' => hxy (h.symm.trans h'.symm), hy⟩, by rw [h]⟩
    · exact ⟨x, mem_erase.mpr ⟨fun h' => hxy (h'.trans h), hx⟩, by rw [h]; exact pair_comm _ _⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ (B.erase b).card := card_image_le
    _ = B.card - 1 := card_erase_of_mem hb

def covL (A B : Finset α) (F : Finset (Finset α)) (m : Finset α) : ℕ :=
  (((A.powersetCard 3 ∩ F) ×ˢ B.powersetCard 2).filter (fun s => m ⊆ s.1 ∪ s.2)).card

lemma deg_bound (A : Finset α) (F : Finset (Finset α)) (n c : ℕ) (hA : A.card = n)
    (hl : ∀ p ∈ A.powersetCard 2, ((A.powersetCard 3 ∩ F).filter (fun e => p ⊆ e)).card ≤ c)
    (a : α) (ha : a ∈ A) :
    2 * ((A.powersetCard 3 ∩ F).filter (fun e => a ∈ e)).card ≤ c * (n - 1) := by
  set D := (A.powersetCard 3 ∩ F).filter (fun e => a ∈ e) with hD
  have key := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := D) (t := A.erase a) (fun (e : Finset α) (x : α) => x ∈ e)
  have h1 : ∑ e ∈ D, (Finset.bipartiteAbove (fun (e : Finset α) (x : α) => x ∈ e)
      (A.erase a) e).card = ∑ e ∈ D, 2 := by
    apply sum_congr rfl
    intro e he
    rw [hD, mem_filter, mem_inter, mem_powersetCard] at he
    obtain ⟨⟨⟨heA, he3⟩, _⟩, hae⟩ := he
    have : Finset.bipartiteAbove (fun (e : Finset α) (x : α) => x ∈ e) (A.erase a) e
        = e.erase a := by
      ext x
      simp only [Finset.bipartiteAbove, mem_filter, mem_erase]
      constructor
      · rintro ⟨⟨hxa, _⟩, hx⟩
        exact ⟨hxa, hx⟩
      · rintro ⟨hxa, hx⟩
        exact ⟨⟨hxa, heA hx⟩, hx⟩
    rw [this, card_erase_of_mem hae, he3]
  have h2 : ∑ x ∈ A.erase a, (Finset.bipartiteBelow (fun (e : Finset α) (x : α) => x ∈ e)
      D x).card ≤ ∑ x ∈ A.erase a, c := by
    apply sum_le_sum
    intro x hx
    rw [mem_erase] at hx
    have hsub : Finset.bipartiteBelow (fun (e : Finset α) (x : α) => x ∈ e) D x ⊆
        (A.powersetCard 3 ∩ F).filter (fun e => ({a, x} : Finset α) ⊆ e) := by
      intro e he
      simp only [Finset.bipartiteBelow, hD, mem_filter] at he ⊢
      obtain ⟨⟨h1, hae⟩, hxe⟩ := he
      refine ⟨h1, ?_⟩
      intro y hy
      rw [mem_insert, mem_singleton] at hy
      rcases hy with hy | hy
      · rw [hy]; exact hae
      · rw [hy]; exact hxe
    refine (card_le_card hsub).trans (hl _ ?_)
    rw [mem_powersetCard]
    refine ⟨?_, card_pair (Ne.symm hx.1)⟩
    intro y hy
    rw [mem_insert, mem_singleton] at hy
    rcases hy with hy | hy
    · rw [hy]; exact ha
    · rw [hy]; exact hx.2
  calc 2 * D.card = ∑ e ∈ D, 2 := by simp [mul_comm]
    _ = _ := h1.symm
    _ = _ := key
    _ ≤ ∑ x ∈ A.erase a, c := h2
    _ = c * (n - 1) := by
      rw [sum_const, card_erase_of_mem ha, hA, smul_eq_mul, mul_comm]

lemma cover_two (A B : Finset α) (hdis : Disjoint A B) (F : Finset (Finset α)) (n c : ℕ)
    (hB : B.card = n)
    (hl : ∀ p ∈ A.powersetCard 2, ((A.powersetCard 3 ∩ F).filter (fun e => p ⊆ e)).card ≤ c)
    (m : Finset α) (hmAB : m ⊆ A ∪ B) (hm3 : m.card = 3) (hmA : (m ∩ A).card = 2) :
    covL A B F m ≤ c * (n - 1) := by
  have hsp := split_card A B m hdis hmAB
  have hmB : (m ∩ B).card = 1 := by omega
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hmB
  have hbm : b ∈ m ∩ B := by rw [hb]; exact mem_singleton_self b
  have hbB : b ∈ B := (mem_inter.mp hbm).2
  have hbm' : b ∈ m := (mem_inter.mp hbm).1
  unfold covL
  have hsub : (((A.powersetCard 3 ∩ F) ×ˢ B.powersetCard 2).filter
      (fun s => m ⊆ s.1 ∪ s.2)) ⊆
      ((A.powersetCard 3 ∩ F).filter (fun e => (m ∩ A) ⊆ e)) ×ˢ
        ((B.powersetCard 2).filter (fun p => b ∈ p)) := by
    intro s hs
    rw [mem_filter, mem_product] at hs
    obtain ⟨⟨he, hp⟩, hm⟩ := hs
    rw [mem_product, mem_filter, mem_filter]
    have heA : s.1 ⊆ A := (mem_powersetCard.mp (mem_inter.mp he).1).1
    have hpB : s.2 ⊆ B := (mem_powersetCard.mp hp).1
    refine ⟨⟨he, ?_⟩, hp, ?_⟩
    · intro x hx
      rw [mem_inter] at hx
      rcases mem_union.mp (hm hx.1) with h | h
      · exact h
      · exact absurd (hpB h) (disjoint_left.mp hdis hx.2)
    · rcases mem_union.mp (hm hbm') with h | h
      · exact absurd hbB (disjoint_left.mp hdis (heA h))
      · exact h
  calc _ ≤ _ := card_le_card hsub
    _ = _ := card_product _ _
    _ ≤ c * (n - 1) := by
      apply Nat.mul_le_mul
      · exact hl _ (mem_powersetCard.mpr ⟨inter_subset_right, hmA⟩)
      · have := pairs_containing B b hbB
        rw [hB] at this
        exact this

lemma cover_one (A B : Finset α) (hdis : Disjoint A B) (F : Finset (Finset α)) (n c : ℕ)
    (hA : A.card = n)
    (hl : ∀ p ∈ A.powersetCard 2, ((A.powersetCard 3 ∩ F).filter (fun e => p ⊆ e)).card ≤ c)
    (m : Finset α) (hmAB : m ⊆ A ∪ B) (hm3 : m.card = 3) (hmA : (m ∩ A).card = 1) :
    2 * covL A B F m ≤ c * (n - 1) := by
  have hsp := split_card A B m hdis hmAB
  have hmB : (m ∩ B).card = 2 := by omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hmA
  have ham : a ∈ m ∩ A := by rw [ha]; exact mem_singleton_self a
  have haA : a ∈ A := (mem_inter.mp ham).2
  have ham' : a ∈ m := (mem_inter.mp ham).1
  unfold covL
  have hsub : (((A.powersetCard 3 ∩ F) ×ˢ B.powersetCard 2).filter
      (fun s => m ⊆ s.1 ∪ s.2)) ⊆
      ((A.powersetCard 3 ∩ F).filter (fun e => a ∈ e)) ×ˢ ({m ∩ B} : Finset (Finset α)) := by
    intro s hs
    rw [mem_filter, mem_product] at hs
    obtain ⟨⟨he, hp⟩, hm⟩ := hs
    rw [mem_product, mem_filter, mem_singleton]
    have heA : s.1 ⊆ A := (mem_powersetCard.mp (mem_inter.mp he).1).1
    have hpB : s.2 ⊆ B := (mem_powersetCard.mp hp).1
    have hp2 : s.2.card = 2 := (mem_powersetCard.mp hp).2
    refine ⟨⟨he, ?_⟩, ?_⟩
    · rcases mem_union.mp (hm ham') with h | h
      · exact h
      · exact absurd (hpB h) (disjoint_left.mp hdis haA)
    · have hsb : m ∩ B ⊆ s.2 := by
        intro x hx
        rw [mem_inter] at hx
        rcases mem_union.mp (hm hx.1) with h | h
        · exact absurd hx.2 (disjoint_left.mp hdis (heA h)).elim
        · exact h
      exact (Finset.eq_of_subset_of_card_le hsb (by omega)).symm
  have h1 := card_le_card hsub
  rw [card_product, card_singleton, mul_one] at h1
  have h2 := deg_bound A F n c hA hl a haA
  omega

lemma count_le [Fintype α] (A B : Finset α) (hdis : Disjoint A B) (F : Finset (Finset α))
    (n : ℕ) (hB : B.card = n)
    (hfree : ∀ K : Finset α, K.card = 5 → ¬ K.powersetCard 3 ⊆ F)
    (M : Finset (Finset α))
    (hM : ∀ m, m ∈ M ↔ m.card = 3 ∧ ¬ m ⊆ A ∧ ¬ m ⊆ B ∧ m ∉ F) :
    (A.powersetCard 3 ∩ F).card * n.choose 2 ≤ ∑ m ∈ M, covL A B F m := by
  have hSc : ((A.powersetCard 3 ∩ F) ×ˢ B.powersetCard 2).card
      = (A.powersetCard 3 ∩ F).card * n.choose 2 := by
    rw [card_product, card_powersetCard, hB]
  rw [← hSc]
  have key := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (A.powersetCard 3 ∩ F) ×ˢ B.powersetCard 2) (t := M)
    (fun (s : Finset α × Finset α) (m : Finset α) => m ⊆ s.1 ∪ s.2)
  calc ((A.powersetCard 3 ∩ F) ×ˢ B.powersetCard 2).card
      = ∑ s ∈ (A.powersetCard 3 ∩ F) ×ˢ B.powersetCard 2, 1 := by simp
    _ ≤ ∑ s ∈ (A.powersetCard 3 ∩ F) ×ˢ B.powersetCard 2,
        (Finset.bipartiteAbove (fun (s : Finset α × Finset α) (m : Finset α) => m ⊆ s.1 ∪ s.2)
          M s).card := by
      apply sum_le_sum
      intro s hs
      rw [mem_product] at hs
      obtain ⟨he, hp⟩ := hs
      have heA : s.1 ⊆ A := (mem_powersetCard.mp (mem_inter.mp he).1).1
      have he3 : s.1.card = 3 := (mem_powersetCard.mp (mem_inter.mp he).1).2
      have heF : s.1 ∈ F := (mem_inter.mp he).2
      have hpB : s.2 ⊆ B := (mem_powersetCard.mp hp).1
      have hp2 : s.2.card = 2 := (mem_powersetCard.mp hp).2
      have hd : Disjoint s.1 s.2 :=
        disjoint_of_subset_left heA (disjoint_of_subset_right hpB hdis)
      have hK : (s.1 ∪ s.2).card = 5 := by
        rw [card_union_of_disjoint hd, he3, hp2]
      obtain ⟨m, hmK, hmF⟩ := Finset.not_subset.mp (hfree _ hK)
      rw [mem_powersetCard] at hmK
      obtain ⟨hmK, hm3⟩ := hmK
      apply Nat.succ_le_of_lt
      apply card_pos.mpr
      refine ⟨m, ?_⟩
      rw [Finset.mem_bipartiteAbove]
      refine ⟨?_, hmK⟩
      rw [hM]
      refine ⟨hm3, ?_, ?_, hmF⟩
      · intro hmA
        apply hmF
        have : m ⊆ s.1 := by
          intro x hx
          rcases mem_union.mp (hmK hx) with h | h
          · exact h
          · exact absurd (hpB h) (disjoint_left.mp hdis (hmA hx))
        have := Finset.eq_of_subset_of_card_le this (by omega)
        rw [this]
        exact heF
      · intro hmB
        have : m ⊆ s.2 := by
          intro x hx
          rcases mem_union.mp (hmK hx) with h | h
          · exact absurd (hmB hx) (disjoint_left.mp hdis (heA h)).elim
          · exact h
        have := card_le_card this
        omega
    _ = ∑ m ∈ M, (Finset.bipartiteBelow
        (fun (s : Finset α × Finset α) (m : Finset α) => m ⊆ s.1 ∪ s.2)
        ((A.powersetCard 3 ∩ F) ×ˢ B.powersetCard 2) m).card := key
    _ = ∑ m ∈ M, covL A B F m := rfl

lemma arith (n t : ℕ) (hn : 2 ≤ n) (h : t + 2 * n.choose 3 ≤ (2 * n).choose 3) :
    t ≤ n ^ 2 * (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h1 := six_choose_three (k + 2)
  have h2 := six_choose_three (2 * (k + 2))
  have e1 : k + 2 - 1 = k + 1 := by omega
  have e2 : k + 2 - 2 = k := by omega
  have e3 : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
  have e4 : 2 * (k + 2) - 2 = 2 * k + 2 := by omega
  rw [e1, e2] at h1
  rw [e3, e4] at h2
  rw [e1]
  nlinarith [h, h1, h2]

lemma main_bound [Fintype α] (A B : Finset α) (hdis : Disjoint A B) (hU : A ∪ B = univ)
    (n : ℕ) (hA : A.card = n) (hB : B.card = n) (hn : 2 ≤ n)
    (F : Finset (Finset α)) (hfree : ∀ K : Finset α, K.card = 5 → ¬ K.powersetCard 3 ⊆ F)
    (hF3 : ∀ e ∈ F, e.card = 3)
    (hlA : ∀ p ∈ A.powersetCard 2, ((A.powersetCard 3 ∩ F).filter (fun e => p ⊆ e)).card ≤ n / 3)
    (hlB : ∀ p ∈ B.powersetCard 2, ((B.powersetCard 3 ∩ F).filter (fun e => p ⊆ e)).card ≤ n / 3)
    (hcard : Fintype.card α = 2 * n) :
    F.card ≤ n ^ 2 * (n - 1) := by
  set c := n / 3 with hc
  set P : Finset (Finset α) := (univ : Finset α).powersetCard 3 with hP
  set T : Finset (Finset α) := P.filter (fun e => ¬ (e ⊆ A ∨ e ⊆ B)) with hT
  set M : Finset (Finset α) := T.filter (fun e => e ∉ F) with hMdef
  have hM : ∀ m, m ∈ M ↔ m.card = 3 ∧ ¬ m ⊆ A ∧ ¬ m ⊆ B ∧ m ∉ F := by
    intro m
    simp only [hMdef, hT, hP, mem_filter, mem_powersetCard, subset_univ, true_and, not_or]
    tauto
  have hM' : ∀ m, m ∈ M ↔ m.card = 3 ∧ ¬ m ⊆ B ∧ ¬ m ⊆ A ∧ m ∉ F := by
    intro m
    rw [hM]
    tauto
  have hcA := count_le A B hdis F n hB hfree M hM
  have hcB := count_le B A hdis.symm F n hA hfree M hM'
  have hU' : B ∪ A = univ := by rw [union_comm]; exact hU
  have hper : ∀ m ∈ M, 2 * covL A B F m + 2 * covL B A F m ≤ 3 * c * (n - 1) := by
    intro m hm
    rw [show 3 * c * (n - 1) = 3 * (c * (n - 1)) by ring]
    rw [hM] at hm
    obtain ⟨hm3, hmA, hmB, hmF⟩ := hm
    have hsub : m ⊆ A ∪ B := by rw [hU]; exact subset_univ m
    have hsub' : m ⊆ B ∪ A := by rw [hU']; exact subset_univ m
    have hsp := split_card A B m hdis hsub
    have h0A : (m ∩ A).card ≠ 0 := by
      intro h0
      apply hmB
      intro x hx
      rcases mem_union.mp (hsub hx) with h | h
      · have : x ∈ m ∩ A := mem_inter.mpr ⟨hx, h⟩
        rw [Finset.card_eq_zero.mp h0] at this
        simp at this
      · exact h
    have h0B : (m ∩ B).card ≠ 0 := by
      intro h0
      apply hmA
      intro x hx
      rcases mem_union.mp (hsub hx) with h | h
      · exact h
      · have : x ∈ m ∩ B := mem_inter.mpr ⟨hx, h⟩
        rw [Finset.card_eq_zero.mp h0] at this
        simp at this
    have hcases : (m ∩ A).card = 1 ∨ (m ∩ A).card = 2 := by omega
    rcases hcases with h1 | h2
    · have hB2 : (m ∩ B).card = 2 := by omega
      have e1 := cover_one A B hdis F n c hA hlA m hsub hm3 h1
      have e2 := cover_two B A hdis.symm F n c hA hlB m hsub' hm3 hB2
      omega
    · have hB1 : (m ∩ B).card = 1 := by omega
      have e1 := cover_two A B hdis F n c hB hlA m hsub hm3 h2
      have e2 := cover_one B A hdis.symm F n c hB hlB m hsub' hm3 hB1
      omega
  have hsum : 2 * ((A.powersetCard 3 ∩ F).card * n.choose 2) +
      2 * ((B.powersetCard 3 ∩ F).card * n.choose 2) ≤ M.card * (3 * c * (n - 1)) := by
    calc 2 * ((A.powersetCard 3 ∩ F).card * n.choose 2) +
          2 * ((B.powersetCard 3 ∩ F).card * n.choose 2)
        ≤ 2 * (∑ m ∈ M, covL A B F m) + 2 * (∑ m ∈ M, covL B A F m) := by
          have := hcA
          have := hcB
          omega
      _ = ∑ m ∈ M, (2 * covL A B F m + 2 * covL B A F m) := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
      _ ≤ ∑ m ∈ M, 3 * c * (n - 1) := sum_le_sum hper
      _ = M.card * (3 * c * (n - 1)) := by rw [sum_const, smul_eq_mul]
  have h3c : 3 * c ≤ n := by omega
  have hN2 : 0 < n.choose 2 := Nat.choose_pos (by omega)
  have hAB : (A.powersetCard 3 ∩ F).card + (B.powersetCard 3 ∩ F).card ≤ M.card := by
    have e1 : 3 * c * (n - 1) ≤ n * (n - 1) := Nat.mul_le_mul_right _ h3c
    have e2 : M.card * (3 * c * (n - 1)) ≤ M.card * (n * (n - 1)) := Nat.mul_le_mul_left _ e1
    rw [← two_choose n] at e2
    have h : ((A.powersetCard 3 ∩ F).card + (B.powersetCard 3 ∩ F).card) * (2 * n.choose 2)
        ≤ M.card * (2 * n.choose 2) := by
      nlinarith [hsum, e2]
    exact Nat.le_of_mul_le_mul_right h (by omega)
  -- the count of crossing triples
  have hTcard : T.card ≤ n ^ 2 * (n - 1) := by
    have hq := Finset.card_filter_add_card_filter_not
      (s := P) (fun e => e ⊆ A ∨ e ⊆ B)
    have hPc : P.card = (2 * n).choose 3 := by
      rw [hP, card_powersetCard, card_univ, hcard]
    have hdisj : Disjoint (A.powersetCard 3) (B.powersetCard 3) := by
      rw [disjoint_left]
      intro e heA heB
      rw [mem_powersetCard] at heA heB
      have : e ⊆ A ∩ B := subset_inter heA.1 heB.1
      rw [disjoint_iff_inter_eq_empty.mp hdis] at this
      have h0 : e = ∅ := Finset.subset_empty.mp this
      have h3 := heA.2
      rw [h0] at h3
      simp at h3
    have hQ : (A.powersetCard 3 ∪ B.powersetCard 3).card ≤
        (P.filter (fun e => e ⊆ A ∨ e ⊆ B)).card := by
      apply card_le_card
      intro e he
      rw [mem_union, mem_powersetCard, mem_powersetCard] at he
      rw [mem_filter, hP, mem_powersetCard]
      rcases he with h | h
      · exact ⟨⟨subset_univ _, h.2⟩, Or.inl h.1⟩
      · exact ⟨⟨subset_univ _, h.2⟩, Or.inr h.1⟩
    rw [card_union_of_disjoint hdisj, card_powersetCard, card_powersetCard, hA, hB] at hQ
    have hq' : (P.filter (fun e => e ⊆ A ∨ e ⊆ B)).card + T.card = P.card := hq
    apply arith n T.card hn
    omega
  have hFsub : F ⊆ (A.powersetCard 3 ∩ F) ∪ (B.powersetCard 3 ∩ F) ∪ T.filter (fun e => e ∈ F) := by
    intro e he
    have h3 := hF3 e he
    by_cases hA' : e ⊆ A
    · apply mem_union_left; apply mem_union_left
      exact mem_inter.mpr ⟨mem_powersetCard.mpr ⟨hA', h3⟩, he⟩
    · by_cases hB' : e ⊆ B
      · apply mem_union_left; apply mem_union_right
        exact mem_inter.mpr ⟨mem_powersetCard.mpr ⟨hB', h3⟩, he⟩
      · apply mem_union_right
        rw [mem_filter, hT, mem_filter, hP, mem_powersetCard]
        exact ⟨⟨⟨subset_univ _, h3⟩, by tauto⟩, he⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := T) (fun e => e ∈ F)
  have h1 := card_le_card hFsub
  have h2 := card_union_le ((A.powersetCard 3 ∩ F) ∪ (B.powersetCard 3 ∩ F))
    (T.filter (fun e => e ∈ F))
  have h3 := card_union_le (A.powersetCard 3 ∩ F) (B.powersetCard 3 ∩ F)
  have hsplit' : (T.filter (fun e => e ∈ F)).card + M.card = T.card := hsplit
  omega

end TuranAux

theorem OMA.solution : OMA.R_opg_turans_problem_for_hypergraphs_R1_H2_R2.H1 := by
  intro n F h3 hfree hex
  obtain ⟨A, B, hA, hB, hU, hdis, hlA, hlB⟩ := hex
  by_cases hn : 2 ≤ n
  · exact TuranAux.main_bound A B hdis hU n hA hB hn F hfree h3 hlA hlB (by simp)
  · have hF : F = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro e he
      have := Finset.card_le_univ e
      rw [h3 e he] at this
      simp at this
      omega
    rw [hF]
    simp
