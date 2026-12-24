import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1

/-! The three-secant through points 1 and 12 has third point 11, 18. -/

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2
-- Credit: @denstu473

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1

open Finset
open scoped Classical

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private def A (M : Model) (p : Points) : Finset (Fin 6) :=
  univ.filter fun a => M (.inl a) p = true

private abbrev L (M : Model) (c : Fin 68) : Points → Bool := M (.inr (.inr c))
private abbrev T (M : Model) (b : Fin 37) : Points → Bool := M (.inr (.inl b))

private def Triple (M : Model) (p q r : Fin 19) : Prop :=
  ∃ b : Fin 37, T M b (.inl p) = true ∧ T M b (.inl q) = true ∧ T M b (.inl r) = true

private def D (p : Fin 19) : Finset (Fin 6) :=
  univ.filter fun a => (([7, 25, 42, 33, 18, 12, 36, 48, 1, 1, 2, 2, 4, 4, 8, 8, 16, 16, 32] : List Nat)[p.val]!).testBit a.val

private lemma mem_A {M : Model} {p : Points} {a : Fin 6} :
    a ∈ A M p ↔ M (.inl a) p = true := by simp [A]

private lemma triple_symm23 {M : Model} {p q r : Fin 19} (h : Triple M p q r) :
    Triple M p r q := by
  rcases h with ⟨b, hp, hq, hr⟩
  exact ⟨b, hp, hr, hq⟩

private lemma triple_unique {M : Model} (pairs : ∀ p q : Points, p ≠ q → ∃! l : Rows, M l p = true ∧ M l q = true)
    (three : ∀ b : Fin 37, (univ.filter fun p : Fin 19 => T M b (.inl p) = true).card = 3) {p q r s : Fin 19}
    (pq : p ≠ q) (rp : r ≠ p) (rq : r ≠ q) (sp : s ≠ p) (sq : s ≠ q)
    (h1 : Triple M p q r) (h2 : Triple M p q s) : r = s := by
  obtain ⟨b1, h1p, h1q, h1r⟩ := h1
  obtain ⟨b2, h2p, h2q, h2s⟩ := h2
  obtain ⟨_, _, only⟩ := pairs (.inl p) (.inl q) (fun eq => pq (Sum.inl.inj eq))
  have hb : b1 = b2 :=
    Sum.inl.inj (Sum.inr.inj ((only (.inr (.inl b1)) ⟨h1p, h1q⟩).trans
      (only (.inr (.inl b2)) ⟨h2p, h2q⟩).symm))
  subst hb
  by_contra rs
  let S := univ.filter fun t : Fin 19 => T M b1 (.inl t) = true
  have hsub : ({p, q, r, s} : Finset (Fin 19)) ⊆ S := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›⟩
  have hcard : ({p, q, r, s} : Finset (Fin 19)).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [rs]
    · simp [rq.symm, sq.symm]
    · simp [pq, rp.symm, sp.symm]
  have hle := card_le_card hsub
  have hS : S.card = 3 := three b1
  omega

private lemma triangle {D : Fin 19 → Finset (Fin 6)} (M : Model)
    (pairs : ∀ p q : Points, p ≠ q → ∃! l : Rows, M l p = true ∧ M l q = true)
    (three : ∀ b : Fin 37, (univ.filter fun p : Fin 19 => T M b (.inl p) = true).card = 3)
    (one : ∀ c : Fin 68, (univ.filter fun p : Fin 19 => L M c (.inl p) = true).card = 1)
    (fixed : ∀ p, A M (.inl p) = D p) (p q : Fin 19)
    (neq : p ≠ q) (apart : Disjoint (D p) (D q)) :
    ∃ r : Fin 19, r ≠ p ∧ r ≠ q ∧ Disjoint (D r) (D p) ∧
      Disjoint (D r) (D q) ∧ Triple M p q r := by
  obtain ⟨l, hits, _⟩ := pairs (.inl p) (.inl q) (fun eq => neq (Sum.inl.inj eq))
  rcases l with a | (b | c)
  · exact (disjoint_left.mp apart (fixed p ▸ mem_A.mpr hits.1)
      (fixed q ▸ mem_A.mpr hits.2)).elim
  · let S := univ.filter fun s : Fin 19 => T M b (.inl s) = true
    have size : S.card = 3 := three b
    have sub : ∃ s ∈ S, s ≠ p ∧ s ≠ q := by
      by_contra! no
      have incl : S ⊆ {p, q} := by
        intro s hs
        by_cases sp : s = p
        · simp [sp]
        · simp [no s hs sp]
      have le := card_le_card incl
      simp [neq, size] at le
    obtain ⟨s, hs, sp, sq⟩ := sub
    have sh := (mem_filter.mp hs).2
    have sep (t : Fin 19) (ne : s ≠ t) (ht : T M b (.inl t) = true) :
        Disjoint (D s) (D t) := by
      apply disjoint_left.mpr
      intro d hds hdt
      obtain ⟨_, _, only⟩ := pairs (.inl s) (.inl t) (fun eq => ne (Sum.inl.inj eq))
      have eq := (only (.inl d) ⟨mem_A.mp ((fixed s).symm ▸ hds), mem_A.mp ((fixed t).symm ▸ hdt)⟩).trans
        (only (.inr (.inl b)) ⟨sh, ht⟩).symm
      cases eq
    exact ⟨s, sp, sq, sep p sp hits.1, sep q sq hits.2, b, hits.1, hits.2, sh⟩
  · let S := univ.filter fun s : Fin 19 => L M c (.inl s) = true
    have size : S.card = 1 := one c
    have hp : p ∈ S := mem_filter.mpr ⟨mem_univ _, hits.1⟩
    have hq : q ∈ S := mem_filter.mpr ⟨mem_univ _, hits.2⟩
    exact (neq (card_le_one.mp (by omega : S.card ≤ 1) p hp q hq)).elim


private lemma triple_rotate {M : Model} {p q r : Fin 19} (h : Triple M p q r) :
    Triple M q r p := by
  obtain ⟨b, hp, hq, hr⟩ := h
  exact ⟨b, hq, hr, hp⟩

private lemma pinned {M : Model} {b : Fin 37} {p q r : Fin 19}
    (h : ∀ s, T M b (.inl s) = decide (s = p ∨ s = q ∨ s = r)) :
    Triple M p q r :=
  ⟨b, by simp [h], by simp [h], by simp [h]⟩

private lemma incompatible {M : Model} (pairs : ∀ p q : Points, p ≠ q → ∃! l : Rows, M l p = true ∧ M l q = true)
    (three : ∀ b : Fin 37, (univ.filter fun p : Fin 19 => T M b (.inl p) = true).card = 3) (o a b c : Fin 19)
    (distinct : o ≠ a ∧ b ≠ o ∧ b ≠ a ∧ c ≠ o ∧ c ≠ a ∧ b ≠ c)
    (left : Triple M o a b) (right : Triple M o a c) : False := by
  obtain ⟨oa, bo, ba, co, ca, bc⟩ := distinct
  exact bc (triple_unique pairs three oa bo ba co ca left right)


def H1 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let S (M : R → P → Bool) (p : P) := univ.filter fun a : Fin 6 => M (.inl a) p = true
  let B (M : R → P → Bool) (p : P) := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  ¬ ∃ M : R → P → Bool,
    let D (p : Fin 19) := univ.filter fun a : Fin 6 =>
      ((([[7,25,42,33,18,20,36,48,1,1,2,2,4,4,8,8,8,16,32],[7,25,42,33,18,12,36,48,1,1,2,2,4,4,8,8,16,16,32]] : List (List Nat))[1]!)[p.val]!).testBit a.val
    let d : List (Fin 6) := [2,4]
    let E (q : Fin 92) := (([d] ++ (List.finRange 6).flatMap fun a => List.replicate (if d.contains a then 5 else 6) [a])[q.val]!).toFinset
    let g (c : Fin 68) := ((List.finRange 19).flatMap fun p => List.replicate ((D p).card + 2) p)[c.val]!
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B M (.inl p) + 2*(S M (.inl p)).card = 9) ∧
    (∀ q : Fin 92, B M (.inr q) + 2*(S M (.inr q)).card = 4) ∧
    (∀ p, S M (.inl p) = D p) ∧ (∀ q, S M (.inr q) = E q) ∧
    (∀ c p, M (.inr (.inr c)) (.inl p) = decide (g c = p)) ∧
    (∀ p : Fin 19, M (.inr (.inl 0)) (.inl p) = decide (p = 1 ∨ p = 6 ∨ p = 10)) ∧
    Triple M 1 12 11

def H2 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let S (M : R → P → Bool) (p : P) := univ.filter fun a : Fin 6 => M (.inl a) p = true
  let B (M : R → P → Bool) (p : P) := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  ¬ ∃ M : R → P → Bool,
    let D (p : Fin 19) := univ.filter fun a : Fin 6 =>
      ((([[7,25,42,33,18,20,36,48,1,1,2,2,4,4,8,8,8,16,32],[7,25,42,33,18,12,36,48,1,1,2,2,4,4,8,8,16,16,32]] : List (List Nat))[1]!)[p.val]!).testBit a.val
    let d : List (Fin 6) := [2,4]
    let E (q : Fin 92) := (([d] ++ (List.finRange 6).flatMap fun a => List.replicate (if d.contains a then 5 else 6) [a])[q.val]!).toFinset
    let g (c : Fin 68) := ((List.finRange 19).flatMap fun p => List.replicate ((D p).card + 2) p)[c.val]!
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B M (.inl p) + 2*(S M (.inl p)).card = 9) ∧
    (∀ q : Fin 92, B M (.inr q) + 2*(S M (.inr q)).card = 4) ∧
    (∀ p, S M (.inl p) = D p) ∧ (∀ q, S M (.inr q) = E q) ∧
    (∀ c p, M (.inr (.inr c)) (.inl p) = decide (g c = p)) ∧
    (∀ p : Fin 19, M (.inr (.inl 0)) (.inl p) = decide (p = 1 ∨ p = 6 ∨ p = 10)) ∧
    Triple M 1 12 18

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2
  dsimp only
  rintro ⟨M, rows, cols, rowPairs, pairs, five, three, one,
    inside, outside, supD, supE, shortG, first⟩
  have fixD : ∀ p : Fin 19, (univ.filter fun a : Fin 6 =>
      ((([[7,25,42,33,18,20,36,48,1,1,2,2,4,4,8,8,8,16,32],[7,25,42,33,18,12,36,48,1,1,2,2,4,4,8,8,16,16,32]] : List (List Nat))[1]!)[p.val]!).testBit a.val) = D p := by decide
  have support (p : Fin 19) : A M (.inl p) = D p := (supD p).trans (fixD p)
  have firstHit := pinned first
  obtain ⟨r, hrp, hrq, hdp, hdq, hit⟩ :=
    triangle M pairs three one support 1 12 (by decide) (by decide)
  have hcase : r = 10 ∨ r = 11 ∨ r = 18 :=
    (by decide : ∀ r : Fin 19, r ≠ 1 → r ≠ 12 → Disjoint (D r) (D 1) →
      Disjoint (D r) (D 12) → r = 10 ∨ r = 11 ∨ r = 18) r hrp hrq hdp hdq
  rcases hcase with rfl | rfl | rfl
  · exact incompatible pairs three 1 10 6 12 (by decide)
      (triple_symm23 (firstHit)) (triple_symm23 (hit))
  · exact h1 ⟨M, rows, cols, rowPairs, pairs, five, three, one, inside, outside,
      supD, supE, shortG, first, hit⟩
  · exact h2 ⟨M, rows, cols, rowPairs, pairs, five, three, one, inside, outside,
      supD, supE, shortG, first, hit⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1
