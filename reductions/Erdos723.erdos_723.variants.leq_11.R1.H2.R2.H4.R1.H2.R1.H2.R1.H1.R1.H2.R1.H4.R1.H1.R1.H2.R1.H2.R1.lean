import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
import Mathlib.Data.Fintype.Fin

/-! Force (0, 11, 12), close point 11's star, and split the tightest remaining pair in each branch. -/

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2
-- Credit: @Biodecoder

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1

open Finset
open scoped Classical

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [2, 3], [0, 4], [1, 4], [2, 4], [0, 5],
    [1, 5], [3, 4, 5], [2], [3], [4], [5], [5], [], []] : List (List (Fin 6)))[p.val]!).toFinset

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

private def Triple (M : Model) (p q r : Fin 19) : Prop :=
  ∃ b : Fin 37, T M b (.inl p) = true ∧ T M b (.inl q) = true ∧ T M b (.inl r) = true

private def Base (M : Model) : Prop :=
  Valid M ∧ ∀ p, A M (.inl p) = D p

private lemma mem_A {M : Model} {p : Points} {a : Fin 6} :
    a ∈ A M p ↔ M (.inl a) p = true := by simp [A]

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

private lemma third_unique {M : Model} (base : Base M) {p q r s : Fin 19}
    (pq : p ≠ q) (rp : r ≠ p) (rq : r ≠ q) (sp : s ≠ p) (sq : s ≠ q)
    (h : Triple M p q r) (k : Triple M p q s) : r = s := by
  obtain ⟨b, bp, bq, br⟩ := h
  obtain ⟨c, cp, cq, cs⟩ := k
  obtain ⟨_, _, only⟩ := base.1.2.2.2.1 (.inl p) (.inl q) (fun eq => pq (Sum.inl.inj eq))
  have eq := (only (.inr (.inl b)) ⟨bp, bq⟩).trans
    (only (.inr (.inl c)) ⟨cp, cq⟩).symm
  have bc : b = c := Sum.inl.inj (Sum.inr.inj eq)
  subst c
  let S := univ.filter fun t : Fin 19 => T M b (.inl t) = true
  have size : S.card = 3 := base.1.2.2.2.2.2.1 b
  by_contra rs
  have incl : ({p, q, r, s} : Finset (Fin 19)) ⊆ S := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›⟩
  have bound := card_le_card incl
  simp [pq, rp.symm, rq.symm, sp.symm, sq.symm, rs, size] at bound

private lemma t_flip {M : Model} {p q r : Fin 19} (h : Triple M p q r) : Triple M p r q :=
  let ⟨b, hp, hq, hr⟩ := h; ⟨b, hp, hr, hq⟩
private lemma t_swap {M : Model} {p q r : Fin 19} (h : Triple M p q r) : Triple M q p r :=
  let ⟨b, hp, hq, hr⟩ := h; ⟨b, hq, hp, hr⟩
private lemma t_rot {M : Model} {p q r : Fin 19} (h : Triple M p q r) : Triple M q r p :=
  let ⟨b, hp, hq, hr⟩ := h; ⟨b, hq, hr, hp⟩

private lemma choices_0_11 : ∀ r : Fin 19, r ≠ 0 → r ≠ 11 →
    Disjoint (D r) (D 0) → Disjoint (D r) (D 11) → r = 12 ∨ r = 17 ∨ r = 18 := by decide
private lemma choices_1_11 : ∀ r : Fin 19, r ≠ 1 → r ≠ 11 →
    Disjoint (D r) (D 1) → Disjoint (D r) (D 11) → r = 17 ∨ r = 18 := by decide
private lemma choices_2_11 : ∀ r : Fin 19, r ≠ 2 → r ≠ 11 →
    Disjoint (D r) (D 2) → Disjoint (D r) (D 11) → r = 17 ∨ r = 18 := by decide
private lemma choices_1_10 : ∀ r : Fin 19, r ≠ 1 → r ≠ 10 →
    Disjoint (D r) (D 1) → Disjoint (D r) (D 10) →
    r = 13 ∨ r = 14 ∨ r = 17 ∨ r = 18 := by decide
private lemma choices_2_9 : ∀ r : Fin 19, r ≠ 2 → r ≠ 9 →
    Disjoint (D r) (D 2) → Disjoint (D r) (D 9) →
    r = 13 ∨ r = 14 ∨ r = 17 ∨ r = 18 := by decide

private def NoForb (M : Model) : Prop :=
  ¬ Triple M 3 8 10 ∧ ¬ Triple M 4 8 9 ∧ ¬ Triple M 5 6 10 ∧ ¬ Triple M 5 7 9

private def Seed (M : Model) : Prop :=
  Triple M 0 5 15 ∧ Triple M 5 6 16 ∧ Triple M 5 7 17 ∧ Triple M 5 9 14 ∧ Triple M 5 10 18

def H1 : Prop :=
  ∀ M : Model, Base M → Seed M → NoForb M →
    Triple M 0 11 12 → Triple M 1 11 17 → Triple M 2 11 18 → Triple M 1 10 13 → False
def H2 : Prop :=
  ∀ M : Model, Base M → Seed M → NoForb M →
    Triple M 0 11 12 → Triple M 1 11 17 → Triple M 2 11 18 → Triple M 1 10 14 → False
def H3 : Prop :=
  ∀ M : Model, Base M → Seed M → NoForb M →
    Triple M 0 11 12 → Triple M 1 11 18 → Triple M 2 11 17 → Triple M 2 9 13 → False
def H4 : Prop :=
  ∀ M : Model, Base M → Seed M → NoForb M →
    Triple M 0 11 12 → Triple M 1 11 18 → Triple M 2 11 17 → Triple M 2 9 18 → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 M base t0515 t5616 t5717 t5914 t51018 n3810 n489 n5610 n579
  have seed : Seed M := ⟨t0515, t5616, t5717, t5914, t51018⟩
  have nf : NoForb M := ⟨n3810, n489, n5610, n579⟩
  obtain ⟨r1, hr1a, hr1b, hd1a, hd1b, hit1⟩ := triangle M base.1 base.2 1 11 (by decide) (by decide)
  obtain ⟨r2, hr2a, hr2b, hd2a, hd2b, hit2⟩ := triangle M base.1 base.2 2 11 (by decide) (by decide)
  obtain ⟨r0, hr0a, hr0b, hd0a, hd0b, hit0⟩ := triangle M base.1 base.2 0 11 (by decide) (by decide)
  rcases choices_1_11 r1 hr1a hr1b hd1a hd1b with rfl | rfl
  · have t2 : Triple M 2 11 18 := by
      rcases choices_2_11 r2 hr2a hr2b hd2a hd2b with rfl | rfl
      · exact absurd (third_unique base (by decide) (by decide) (by decide) (by decide) (by decide)
          (t_rot hit1) (t_rot hit2)) (by decide : (1 : Fin 19) ≠ 2)
      · exact hit2
    have t0 : Triple M 0 11 12 := by
      rcases choices_0_11 r0 hr0a hr0b hd0a hd0b with rfl | rfl | rfl
      · exact hit0
      · exact absurd (third_unique base (by decide) (by decide) (by decide) (by decide) (by decide)
          (t_rot hit1) (t_rot hit0)) (by decide : (1 : Fin 19) ≠ 0)
      · exact absurd (third_unique base (by decide) (by decide) (by decide) (by decide) (by decide)
          (t_rot t2) (t_rot hit0)) (by decide : (2 : Fin 19) ≠ 0)
    obtain ⟨ra, hra, hrb, hda, hdb, hita⟩ := triangle M base.1 base.2 1 10 (by decide) (by decide)
    rcases choices_1_10 ra hra hrb hda hdb with rfl | rfl | rfl | rfl
    · exact h1 M base seed nf t0 hit1 t2 hita
    · exact h2 M base seed nf t0 hit1 t2 hita
    · exact absurd (third_unique base (by decide) (by decide) (by decide) (by decide) (by decide)
        (t_flip hit1) (t_flip hita)) (by decide : (11 : Fin 19) ≠ 10)
    · exact absurd (third_unique base (by decide) (by decide) (by decide) (by decide) (by decide)
        (t_rot t51018) (t_rot hita)) (by decide : (5 : Fin 19) ≠ 1)
  · have t2 : Triple M 2 11 17 := by
      rcases choices_2_11 r2 hr2a hr2b hd2a hd2b with rfl | rfl
      · exact hit2
      · exact absurd (third_unique base (by decide) (by decide) (by decide) (by decide) (by decide)
          (t_rot hit1) (t_rot hit2)) (by decide : (1 : Fin 19) ≠ 2)
    have t0 : Triple M 0 11 12 := by
      rcases choices_0_11 r0 hr0a hr0b hd0a hd0b with rfl | rfl | rfl
      · exact hit0
      · exact absurd (third_unique base (by decide) (by decide) (by decide) (by decide) (by decide)
          (t_rot t2) (t_rot hit0)) (by decide : (2 : Fin 19) ≠ 0)
      · exact absurd (third_unique base (by decide) (by decide) (by decide) (by decide) (by decide)
          (t_rot hit1) (t_rot hit0)) (by decide : (1 : Fin 19) ≠ 0)
    obtain ⟨rb, hra, hrb, hda, hdb, hitb⟩ := triangle M base.1 base.2 2 9 (by decide) (by decide)
    rcases choices_2_9 rb hra hrb hda hdb with rfl | rfl | rfl | rfl
    · exact h3 M base seed nf t0 hit1 t2 hitb
    · exact absurd (third_unique base (by decide) (by decide) (by decide) (by decide) (by decide)
        (t_rot t5914) (t_rot hitb)) (by decide : (5 : Fin 19) ≠ 2)
    · exact absurd (third_unique base (by decide) (by decide) (by decide) (by decide) (by decide)
        (t_flip t2) (t_flip hitb)) (by decide : (11 : Fin 19) ≠ 9)
    · exact h4 M base seed nf t0 hit1 t2 hitb

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
