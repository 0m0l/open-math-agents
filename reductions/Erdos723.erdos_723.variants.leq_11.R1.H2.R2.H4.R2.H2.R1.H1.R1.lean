import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H2_R1

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R2.H2.R1.H1.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R2.H2.R1.H1

/-! Double-count heavy incidences on the support. Split by the number of supported heavy-line intersections. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H2_R1_H1_R1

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

private def doubled (M : Incidence) := support.filter fun p => (heavyAt M p).card = 2

private lemma doubleBounds (M : Incidence) (h : Normalized M)
    (hmax : ∀ p, (heavyAt M p).card ≤ 2) :
    11 ≤ (doubled M).card ∧ (doubled M).card ≤ 15 := by
  have six : heavyRows.card = 6 := by simp [Fin.card_Iio]
  have nineteen : support.card = 19 := by simp [Fin.card_Iio]
  have degreeSum : (∑ p ∈ support, (heavyAt M p).card) = 30 := by
    simp only [heavyAt, card_filter]
    rw [sum_comm]
    simp only [← card_filter]
    calc
      _ = ∑ _l ∈ heavyRows, (5 : ℕ) :=
        sum_congr rfl fun l hl => (h.2.1 l).2 hl
      _ = 30 := by simp [six]
  have upper : (∑ p ∈ support, (heavyAt M p).card) ≤
      ∑ p ∈ support, (1 + if (heavyAt M p).card = 2 then 1 else 0) := by
    apply sum_le_sum
    intro p _
    have hp := hmax p
    split <;> omega
  have lower : (∑ p ∈ support, (if (heavyAt M p).card = 2 then 1 else 0)) +
      (∑ p ∈ support, (if (heavyAt M p).card = 2 then 1 else 0)) ≤
      ∑ p ∈ support, (heavyAt M p).card := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro p _
    split <;> omega
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, nineteen, ← card_filter,
    degreeSum] at upper
  rw [← card_filter, degreeSum] at lower
  change 30 ≤ 19 + (doubled M).card at upper
  change (doubled M).card + (doubled M).card ≤ 30 at lower
  omega

def H1 : Prop :=
  ∀ M, Normalized M → (∀ p, (heavyAt M p).card ≤ 2) →
    (doubled M).card = 11 → False

def H2 : Prop :=
  ∀ M, Normalized M → (∀ p, (heavyAt M p).card ≤ 2) →
    12 ≤ (doubled M).card → (doubled M).card ≤ 13 → False

def H3 : Prop :=
  ∀ M, Normalized M → (∀ p, (heavyAt M p).card ≤ 2) →
    14 ≤ (doubled M).card → (doubled M).card ≤ 15 → False

theorem main : H1 → H2 → H3 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H2_R1.H1 := by
  intro h₁ h₂ h₃ M h hmax
  obtain ⟨hl, hu⟩ := doubleBounds M h hmax
  by_cases he : (doubled M).card = 11
  · exact h₁ M h hmax he
  by_cases hm : (doubled M).card ≤ 13
  · exact h₂ M h hmax (by omega) hm
  · exact h₃ M h hmax (by omega) hu

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H2_R1_H1_R1
