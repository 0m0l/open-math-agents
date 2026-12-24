import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H2_R1

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R2.H2.R1.H2.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R2.H2.R1.H2

/-! Classify the triple points by whether there is only one, all triples are on disjoint heavy line sets, or a pair shares a heavy line. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H2_R1_H2_R1

open Finset
open scoped Classical

private abbrev Incidence := Fin 111 → Fin 111 → Bool

private def Plane (M : Incidence) : Prop :=
  (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
  (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
  (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true)

private def secant (M : Incidence) (S : Finset (Fin 111)) (l : Fin 111) : ℕ :=
  (S.filter fun p => M l p = true).card

private def degree (M : Incidence) (S : Finset (Fin 111)) (p : Fin 111) (j : ℕ) : ℕ :=
  (univ.filter fun l => secant M S l = j ∧ M l p = true).card

private def Orthogonal (M : Incidence) (S : Finset (Fin 111)) : Prop :=
  ∀ z : Fin 111 → ZMod 2,
    (∀ l, (∑ p, (if M l p = true then (1 : ZMod 2) else 0) * z p) = 0) →
    (∑ p ∈ S, z p) = 0

private abbrev support : Finset (Fin 111) := Iio 19
private abbrev heavyRows : Finset (Fin 111) := Iio 6

private def Normalized (M : Incidence) : Prop :=
  Plane M ∧
  (∀ l, secant M support l = 5 ↔ l ∈ heavyRows) ∧
  (∀ l, secant M support l = 1 ∨ secant M support l = 3 ∨ secant M support l = 5) ∧
  (univ.filter fun l => secant M support l = 1).card = 68 ∧
  (univ.filter fun l => secant M support l = 3).card = 37 ∧
  (∀ p, degree M support p 3 + 2 * degree M support p 5 = if p ∈ support then 9 else 4) ∧
  Orthogonal M support

private def heavyAt (M : Incidence) (p : Fin 111) : Finset (Fin 111) :=
  heavyRows.filter fun l => M l p = true

private def Triples (M : Incidence) (p : Fin 111) : Prop :=
  p ∈ support ∧ (heavyAt M p).card = 3

private def Bounded (M : Incidence) : Prop :=
  (∀ p, (heavyAt M p).card ≤ 3) ∧ (∀ p ∉ support, (heavyAt M p).card ≤ 2)

def H1 : Prop :=
  ∀ M, Normalized M → Bounded M → (∃! p, Triples M p) → False

def H2 : Prop :=
  ∀ M, Normalized M → Bounded M →
    (∃ p q, p ≠ q ∧ Triples M p ∧ Triples M q ∧
      Disjoint (heavyAt M p) (heavyAt M q) ∧
      heavyAt M p ∪ heavyAt M q = heavyRows ∧
      ∀ r, Triples M r → r = p ∨ r = q) → False

def H3 : Prop :=
  ∀ M, Normalized M → Bounded M →
    (∃ p q, p ≠ q ∧ Triples M p ∧ Triples M q ∧
      (heavyAt M p ∩ heavyAt M q).card = 1) → False

theorem main : H1 → H2 → H3 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H2_R1.H2 := by
  intro h₁ h₂ h₃ M h hb ho ⟨p, hp, hpd⟩
  have hp' : Triples M p := ⟨hp, hpd⟩
  by_cases hu : ∀ q, Triples M q → q = p
  · exact h₁ M h ⟨hb, ho⟩ ⟨p, hp', hu⟩
  push Not at hu
  obtain ⟨q, hq, hqp⟩ := hu
  by_cases hd : ∀ p q, p ≠ q → Triples M p → Triples M q →
      Disjoint (heavyAt M p) (heavyAt M q)
  · have hdis := hd q p hqp hq hp'
    have hcover : heavyAt M p ∪ heavyAt M q = heavyRows := by
      apply eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
      change heavyRows.card ≤ (heavyAt M p ∪ heavyAt M q).card
      rw [card_union_of_disjoint hdis.symm, hp'.2, hq.2]
      simp [Fin.card_Iio]
    refine h₂ M h ⟨hb, ho⟩ ⟨p, q, hqp.symm, hp', hq, hdis.symm, hcover, ?_⟩
    intro r hr
    by_contra hn
    push Not at hn
    obtain ⟨l, hl⟩ := card_pos.mp (show 0 < (heavyAt M r).card by rw [hr.2]; decide)
    have hw : l ∈ heavyRows := (mem_filter.mp hl).1
    rw [← hcover] at hw
    rcases mem_union.mp hw with hp | hq'
    · exact (disjoint_left.mp (hd r p hn.1 hr hp')) hl hp
    · exact (disjoint_left.mp (hd r q hn.2 hr hq)) hl hq'
  push Not at hd
  obtain ⟨x, y, hxy, hx, hy, hmeet⟩ := hd
  obtain ⟨l, hl, huniq⟩ := h.1.2.2.2 x y hxy
  have hs : heavyAt M x ∩ heavyAt M y ⊆ {l} := by
    intro m hm
    obtain ⟨hmx, hmy⟩ := mem_inter.mp hm
    exact mem_singleton.mpr (huniq m ⟨(mem_filter.mp hmx).2, (mem_filter.mp hmy).2⟩)
  have hl' : 0 < (heavyAt M x ∩ heavyAt M y).card :=
    card_pos.mpr (nonempty_iff_ne_empty.mpr (by simpa only [disjoint_iff_inter_eq_empty] using hmeet))
  have hc := card_le_card hs
  rw [card_singleton] at hc
  exact h₃ M h ⟨hb, ho⟩ ⟨x, y, hxy, hx, hy, by omega⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H2_R1_H2_R1
