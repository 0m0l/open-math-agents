import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
import Mathlib.Data.Fintype.Fin

/-! Classify the 3-secant through (2, 17): point 10 is excluded by uniqueness against (2, 9, 10),
and the remaining 6 candidates {3, 5, 13, 14, 15, 16} quotient under the exact outer involution
swapping y and z into 3 canonical orbits. -/

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3.R1.H3.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3.R1.H3

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1

open Finset
open scoped Classical

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [1, 5], [2, 5],
    [3, 4, 5], [0], [1], [2], [3], [3], [4], [4], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset

private def A (M : Model) (p : Points) : Finset (Fin 6) :=
  univ.filter fun a => M (.inl a) p = true

private def B (M : Model) (p : Points) : Finset (Fin 37) :=
  univ.filter fun b => M (.inr (.inl b)) p = true

private def Valid (M : Model) : Prop :=
  (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
  (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
  (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
  (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
  (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
  (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
  (∀ p : Fin 19, (B M (.inl p)).card + 2 * (A M (.inl p)).card = 9) ∧
  (∀ p : Fin 92, (B M (.inr p)).card + 2 * (A M (.inr p)).card = 4)

private abbrev L (M : Model) (c : Fin 68) : Points → Bool := M (.inr (.inr c))
private abbrev T (M : Model) (b : Fin 37) : Points → Bool := M (.inr (.inl b))

private def Join (M : Model) (x y : Fin 92) (p : Fin 19) : Prop :=
  ∃ c : Fin 68, L M c (.inr x) = true ∧ L M c (.inr y) = true ∧ L M c (.inl p) = true

private def Triple (M : Model) (p q r : Fin 19) : Prop :=
  ∃ b : Fin 37, T M b (.inl p) = true ∧ T M b (.inl q) = true ∧ T M b (.inl r) = true

private def Base (M : Model) : Prop :=
  Valid M ∧ ∀ p, A M (.inl p) = D p

private def Canonical (M : Model) : Prop :=
  Triple M 0 9 12 ∧ Triple M 1 9 11 ∧ Triple M 2 9 10

private def Exterior (M : Model) (x y z : Fin 92) : Prop :=
  A M (.inr x) = {0, 5} ∧ A M (.inr y) = {1, 4} ∧ A M (.inr z) = {2, 3}

private def Anchored (M : Model) (x y z : Fin 92) : Prop :=
  Join M x y 13 ∧ Join M y z 17 ∧ Join M z x 15

private lemma mem_A {M : Model} {p : Points} {a : Fin 6} :
    a ∈ A M p ↔ M (.inl a) p = true := by simp [A]

private lemma triple_unique {M : Model} (valid : Valid M) {p q r s : Fin 19}
    (pq : p ≠ q) (rp : r ≠ p) (rq : r ≠ q) (sp : s ≠ p) (sq : s ≠ q)
    (h1 : Triple M p q r) (h2 : Triple M p q s) : r = s := by
  obtain ⟨b1, h1p, h1q, h1r⟩ := h1
  obtain ⟨b2, h2p, h2q, h2s⟩ := h2
  obtain ⟨_, _, only⟩ := valid.2.2.2.1 (.inl p) (.inl q) (fun eq => pq (Sum.inl.inj eq))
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
  have hS : S.card = 3 := valid.2.2.2.2.2.1 b1
  omega

private lemma triangle (M : Model) (valid : Valid M)
    (fixed : ∀ p, A M (.inl p) = D p) (p q : Fin 19)
    (neq : p ≠ q) (apart : Disjoint (D p) (D q)) :
    ∃ r : Fin 19, r ≠ p ∧ r ≠ q ∧ Disjoint (D r) (D p) ∧
      Disjoint (D r) (D q) ∧ Triple M p q r := by
  obtain ⟨l, hits, _⟩ := valid.2.2.2.1 (.inl p) (.inl q) (fun eq => neq (Sum.inl.inj eq))
  rcases l with a | (b | c)
  · exact (disjoint_left.mp apart (fixed p ▸ mem_A.mpr hits.1)
      (fixed q ▸ mem_A.mpr hits.2)).elim
  · let S := univ.filter fun s : Fin 19 => T M b (.inl s) = true
    have size : S.card = 3 := valid.2.2.2.2.2.1 b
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
      obtain ⟨_, _, only⟩ := valid.2.2.2.1 (.inl s) (.inl t) (fun eq => ne (Sum.inl.inj eq))
      have eq := (only (.inl d) ⟨mem_A.mp (fixed s ▸ hds), mem_A.mp (fixed t ▸ hdt)⟩).trans
        (only (.inr (.inl b)) ⟨sh, ht⟩).symm
      cases eq
    exact ⟨s, sp, sq, sep p sp hits.1, sep q sq hits.2, b, hits.1, hits.2, sh⟩
  · let S := univ.filter fun s : Fin 19 => L M c (.inl s) = true
    have size : S.card = 1 := valid.2.2.2.2.2.2.1 c
    have hp : p ∈ S := mem_filter.mpr ⟨mem_univ _, hits.1⟩
    have hq : q ∈ S := mem_filter.mpr ⟨mem_univ _, hits.2⟩
    exact (neq (card_le_one.mp (by omega : S.card ≤ 1) p hp q hq)).elim

private lemma classify2_17 (M : Model) (base : Base M) (canon : Canonical M) :
    Triple M 2 17 3 ∨ Triple M 2 17 5 ∨ Triple M 2 17 13 ∨
      Triple M 2 17 14 ∨ Triple M 2 17 15 ∨ Triple M 2 17 16 := by
  obtain ⟨r, hn, hp, disjP, disjQ, triple⟩ :=
    triangle M base.1 base.2 2 17 (by decide) (by decide)
  have candidates : ∀ r : Fin 19, r ≠ 2 → r ≠ 17 →
      Disjoint (D r) (D 2) → Disjoint (D r) (D 17) →
      r ∈ ({3, 5, 10, 13, 14, 15, 16} : Finset (Fin 19)) := by decide
  have hmem := candidates r hn hp disjP disjQ
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl triple
  · exact Or.inr (Or.inl triple)
  · rcases triple with ⟨b1, h2, h17, h10⟩
    rcases canon.2.2 with ⟨b2, k2, k9, k10⟩
    have hEq := triple_unique base.1 (by decide : (2 : Fin 19) ≠ 10)
      (by decide) (by decide) (by decide) (by decide)
      ⟨b1, h2, h10, h17⟩ ⟨b2, k2, k10, k9⟩
    exact absurd hEq (by decide)
  · exact Or.inr (Or.inr (Or.inl triple))
  · exact Or.inr (Or.inr (Or.inr (Or.inl triple)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl triple))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr triple))))

private lemma count_equiv {α : Type} [Fintype α] (e : α ≃ α)
    (P : α → Prop) [DecidablePred P] :
    (univ.filter fun a => P (e a)).card = (univ.filter P).card := by
  simpa only [Fintype.card_subtype] using
    Fintype.card_congr (e.subtypeEquivOfSubtype (p := P))

private def reindex (r : Equiv.Perm (Fin 6)) (c : Equiv.Perm (Fin 19)) (M : Model) : Model :=
  fun l p => M ((Equiv.sumCongr r (Equiv.refl _)) l) ((Equiv.sumCongr c (Equiv.refl _)) p)

private lemma valid_reindex (r : Equiv.Perm (Fin 6)) (c : Equiv.Perm (Fin 19))
    (M : Model) (hv : Valid M) : Valid (reindex r c M) := by
  let er : Rows ≃ Rows := Equiv.sumCongr r (Equiv.refl _)
  let ec : Points ≃ Points := Equiv.sumCongr c (Equiv.refl _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    change (univ.filter fun p => M (er l) (ec p) = true).card = 11
    rw [count_equiv ec (fun p => M (er l) p = true)]
    exact hv.1 (er l)
  · intro p
    change (univ.filter fun l => M (er l) (ec p) = true).card = 11
    rw [count_equiv er (fun l => M l (ec p) = true)]
    exact hv.2.1 (ec p)
  · intro l m hlm
    obtain ⟨p, hp, hu⟩ := hv.2.2.1 (er l) (er m) (fun h => hlm (er.injective h))
    refine ⟨ec.symm p, ?_, ?_⟩
    · change M (er l) (ec (ec.symm p)) = true ∧ M (er m) (ec (ec.symm p)) = true
      simpa only [Equiv.apply_symm_apply] using hp
    · intro q hq
      apply ec.injective
      rw [Equiv.apply_symm_apply]
      exact hu (ec q) hq
  · intro p q hpq
    obtain ⟨l, hl, hu⟩ := hv.2.2.2.1 (ec p) (ec q) (fun h => hpq (ec.injective h))
    refine ⟨er.symm l, ?_, ?_⟩
    · change M (er (er.symm l)) (ec p) = true ∧ M (er (er.symm l)) (ec q) = true
      simpa only [Equiv.apply_symm_apply] using hl
    · intro m hm
      apply er.injective
      rw [Equiv.apply_symm_apply]
      exact hu (er m) hm
  · intro a
    change (univ.filter fun p : Fin 19 => M (.inl (r a)) (.inl (c p)) = true).card = 5
    rw [count_equiv c (fun p => M (.inl (r a)) (.inl p) = true)]
    exact hv.2.2.2.2.1 (r a)
  · intro b
    change (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl (c p)) = true).card = 3
    rw [count_equiv c (fun p => M (.inr (.inl b)) (.inl p) = true)]
    exact hv.2.2.2.2.2.1 b
  · intro k
    change (univ.filter fun p : Fin 19 => M (.inr (.inr k)) (.inl (c p)) = true).card = 1
    rw [count_equiv c (fun p => M (.inr (.inr k)) (.inl p) = true)]
    exact hv.2.2.2.2.2.2.1 k
  · intro p
    change (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl (c p)) = true).card +
        2 * (univ.filter fun a : Fin 6 => M (.inl (r a)) (.inl (c p)) = true).card = 9
    rw [count_equiv r (fun a => M (.inl a) (.inl (c p)) = true)]
    exact hv.2.2.2.2.2.2.2.1 (c p)
  · intro p
    change (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr p) = true).card +
        2 * (univ.filter fun a : Fin 6 => M (.inl (r a)) (.inr p) = true).card = 4
    rw [count_equiv r (fun a => M (.inl a) (.inr p) = true)]
    exact hv.2.2.2.2.2.2.2.2 p

private def rOuter : Equiv.Perm (Fin 6) :=
  { toFun := fun a => ([0, 2, 1, 4, 3, 5] : List (Fin 6))[a.val]!
    invFun := fun a => ([0, 2, 1, 4, 3, 5] : List (Fin 6))[a.val]!
    left_inv := by decide
    right_inv := by decide }

private def cOuter : Equiv.Perm (Fin 19) :=
  { toFun := fun p =>
      ([1, 0, 2, 5, 6, 3, 4, 8, 7, 9, 10, 12, 11, 15, 16, 13, 14, 17, 18] : List (Fin 19))[p.val]!
    invFun := fun p =>
      ([1, 0, 2, 5, 6, 3, 4, 8, 7, 9, 10, 12, 11, 15, 16, 13, 14, 17, 18] : List (Fin 19))[p.val]!
    left_inv := by decide
    right_inv := by decide }

private lemma outer_preserves {M : Model} {x y z : Fin 92}
    (base : Base M) (canon : Canonical M) (ext : Exterior M x y z)
    (anc : Anchored M x y z) (t46 : Triple M 4 6 18) :
    let N := reindex rOuter cOuter M
    Base N ∧ Canonical N ∧ Exterior N x z y ∧ Anchored N x z y ∧ Triple N 4 6 18 := by
  have hsym : ∀ p a, rOuter a ∈ D (cOuter p) ↔ a ∈ D p := by decide
  have hxMap : ∀ a : Fin 6, rOuter a ∈ ({0, 5} : Finset (Fin 6)) ↔ a ∈ ({0, 5} : Finset (Fin 6)) := by decide
  have hyMap : ∀ a : Fin 6, rOuter a ∈ ({2, 3} : Finset (Fin 6)) ↔ a ∈ ({1, 4} : Finset (Fin 6)) := by decide
  have hzMap : ∀ a : Fin 6, rOuter a ∈ ({1, 4} : Finset (Fin 6)) ↔ a ∈ ({2, 3} : Finset (Fin 6)) := by decide
  refine ⟨⟨valid_reindex rOuter cOuter M base.1, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p
    ext a
    simp only [A, reindex, Equiv.sumCongr_apply, Sum.map_inl, mem_filter, mem_univ, true_and]
    have hm : M (.inl (rOuter a)) (.inl (cOuter p)) = true ↔ rOuter a ∈ D (cOuter p) := by
      have hh := congrArg (fun s : Finset (Fin 6) => rOuter a ∈ s) (base.2 (cOuter p))
      simpa only [A, mem_filter, mem_univ, true_and] using Iff.of_eq hh
    exact hm.trans (hsym p a)
  · rcases canon with ⟨⟨b0, h0⟩, ⟨b1, h1⟩, ⟨b2, h2⟩⟩
    exact ⟨⟨b1, h1⟩, ⟨b0, h0⟩, ⟨b2, h2⟩⟩
  · ext a
    simp only [A, reindex, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
      mem_filter, mem_univ, true_and]
    have hm : M (.inl (rOuter a)) (.inr x) = true ↔ rOuter a ∈ ({0, 5} : Finset (Fin 6)) := by
      have hh := congrArg (fun s : Finset (Fin 6) => rOuter a ∈ s) ext.1
      simpa only [A, mem_filter, mem_univ, true_and] using Iff.of_eq hh
    exact hm.trans (hxMap a)
  · ext a
    simp only [A, reindex, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
      mem_filter, mem_univ, true_and]
    have hm : M (.inl (rOuter a)) (.inr z) = true ↔ rOuter a ∈ ({2, 3} : Finset (Fin 6)) := by
      have hh := congrArg (fun s : Finset (Fin 6) => rOuter a ∈ s) ext.2.2
      simpa only [A, mem_filter, mem_univ, true_and] using Iff.of_eq hh
    exact hm.trans (hyMap a)
  · ext a
    simp only [A, reindex, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
      mem_filter, mem_univ, true_and]
    have hm : M (.inl (rOuter a)) (.inr y) = true ↔ rOuter a ∈ ({1, 4} : Finset (Fin 6)) := by
      have hh := congrArg (fun s : Finset (Fin 6) => rOuter a ∈ s) ext.2.1
      simpa only [A, mem_filter, mem_univ, true_and] using Iff.of_eq hh
    exact hm.trans (hzMap a)
  · rcases anc with ⟨⟨c0, h0x, h0y, h0p⟩, ⟨c1, h1y, h1z, h1p⟩, ⟨c2, h2z, h2x, h2p⟩⟩
    exact ⟨⟨c2, h2x, h2z, h2p⟩, ⟨c1, h1z, h1y, h1p⟩, ⟨c0, h0y, h0x, h0p⟩⟩
  · rcases t46 with ⟨b, h4, h6, h18⟩
    exact ⟨b, h6, h4, h18⟩

def H1 : Prop :=
  ∀ (M : Model) (x y z : Fin 92), Base M → Canonical M →
    Exterior M x y z → Anchored M x y z → Triple M 4 6 18 → Triple M 2 17 3 → False

def H2 : Prop :=
  ∀ (M : Model) (x y z : Fin 92), Base M → Canonical M →
    Exterior M x y z → Anchored M x y z → Triple M 4 6 18 → Triple M 2 17 13 → False

def H3 : Prop :=
  ∀ (M : Model) (x y z : Fin 92), Base M → Canonical M →
    Exterior M x y z → Anchored M x y z → Triple M 4 6 18 → Triple M 2 17 14 → False

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 M x y z base canon ext anc t46
  rcases classify2_17 M base canon with t3 | t5 | t13 | t14 | t15 | t16
  · exact h1 M x y z base canon ext anc t46 t3
  · obtain ⟨bN, cN, eN, aN, tN⟩ := outer_preserves base canon ext anc t46
    rcases t5 with ⟨b, hb⟩
    exact h1 _ x z y bN cN eN aN tN ⟨b, hb⟩
  · exact h2 M x y z base canon ext anc t46 t13
  · exact h3 M x y z base canon ext anc t46 t14
  · obtain ⟨bN, cN, eN, aN, tN⟩ := outer_preserves base canon ext anc t46
    rcases t15 with ⟨b, hb⟩
    exact h2 _ x z y bN cN eN aN tN ⟨b, hb⟩
  · obtain ⟨bN, cN, eN, aN, tN⟩ := outer_preserves base canon ext anc t46
    rcases t16 with ⟨b, hb⟩
    exact h3 _ x z y bN cN eN aN tN ⟨b, hb⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1
