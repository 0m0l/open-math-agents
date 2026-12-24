import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H2_R1

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R2.H2.R1.H3.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R2.H2.R1.H3

/-! Separate the case with no additional triple point from the case where both heavy lines outside the pencil meet at a triple point. Such an additional triple point is unique. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H2_R1_H3_R1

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

private def Pencil (M : Incidence) (p : Fin 111) : Prop :=
  p ∈ support ∧ (heavyAt M p).card = 4 ∧
    ∀ q, q ≠ p → (heavyAt M q).card ≤ 3

private lemma complement_eq (M : Incidence) (h : Normalized M)
    {p q : Fin 111} (hp : (heavyAt M p).card = 4) (hq : (heavyAt M q).card = 3)
    (hne : q ≠ p) : heavyAt M q \ heavyAt M p = heavyRows \ heavyAt M p := by
  obtain ⟨l, _, hl⟩ := h.1.2.2.2 q p hne
  have hi : (heavyAt M q ∩ heavyAt M p).card ≤ 1 := by
    rw [← card_singleton l]
    apply card_le_card
    intro m hm
    obtain ⟨hmq, hmp⟩ := mem_inter.mp hm
    exact mem_singleton.mpr (hl m ⟨(mem_filter.mp hmq).2, (mem_filter.mp hmp).2⟩)
  have ha (x) : heavyAt M x ⊆ heavyRows := filter_subset _ _
  have hd : heavyAt M q \ heavyAt M p ⊆ heavyRows \ heavyAt M p := by
    intro m hm
    obtain ⟨hmq, hmp⟩ := mem_sdiff.mp hm
    exact mem_sdiff.mpr ⟨ha q hmq, hmp⟩
  apply eq_of_subset_of_card_le hd
  have hw : heavyRows.card = 6 := by simp [Fin.card_Iio]
  rw [card_sdiff_of_subset (ha p), hw, hp]
  have hc := card_sdiff_add_card_inter (heavyAt M q) (heavyAt M p)
  omega

def H1 : Prop :=
  ∀ M, Normalized M → (∀ q ∉ support, (heavyAt M q).card ≤ 2) →
    (∃ p, Pencil M p ∧ ∀ q, q ≠ p → (heavyAt M q).card ≤ 2) → False

def H2 : Prop :=
  ∀ M, Normalized M → (∀ q ∉ support, (heavyAt M q).card ≤ 2) →
    (∃ p, Pencil M p ∧ ∃ q ∈ support, q ≠ p ∧ (heavyAt M q).card = 3 ∧
      heavyRows \ heavyAt M p ⊆ heavyAt M q ∧
      ∀ r, r ≠ p → r ≠ q → (heavyAt M r).card ≤ 2) → False

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H2_R1.H3 := by
  intro h₁ h₂ M h ho ⟨p, hpS, hp, hmax⟩
  change (heavyAt M p).card = 4 at hp
  change ∀ q, q ≠ p → (heavyAt M q).card ≤ 3 at hmax
  change ∀ q ∉ support, (heavyAt M q).card ≤ 2 at ho
  have hp' : Pencil M p := ⟨hpS, hp, hmax⟩
  by_cases ht : ∃ q, q ≠ p ∧ (heavyAt M q).card = 3
  · obtain ⟨q, hqp, hq⟩ := ht
    have hqS : q ∈ support := by
      by_contra hn
      have := ho q hn
      omega
    have contains {r} (hrp : r ≠ p) (hr : (heavyAt M r).card = 3) :
        heavyRows \ heavyAt M p ⊆ heavyAt M r := by
      rw [← complement_eq M h hp hr hrp]
      exact sdiff_subset
    refine h₂ M h ho ⟨p, hp', q, hqS, hqp, hq, contains hqp hq, ?_⟩
    intro r hrp hrq
    have hr := hmax r hrp
    by_contra hn
    have hr3 : (heavyAt M r).card = 3 := by omega
    obtain ⟨l, _, hl⟩ := h.1.2.2.2 r q hrq
    have hsub : heavyRows \ heavyAt M p ⊆ {l} := by
      intro m hm
      exact mem_singleton.mpr (hl m
        ⟨(mem_filter.mp (contains hrp hr3 hm)).2, (mem_filter.mp (contains hqp hq hm)).2⟩)
    have hc := card_le_card hsub
    have hw : heavyRows.card = 6 := by simp [Fin.card_Iio]
    have hps : heavyAt M p ⊆ heavyRows := filter_subset _ _
    rw [card_sdiff_of_subset hps, hw, hp, card_singleton] at hc
    omega
  · refine h₁ M h ho ⟨p, hp', ?_⟩
    intro q hqp
    have hq := hmax q hqp
    have hn : (heavyAt M q).card ≠ 3 := fun he => ht ⟨q, hqp, he⟩
    omega

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H2_R1_H3_R1
