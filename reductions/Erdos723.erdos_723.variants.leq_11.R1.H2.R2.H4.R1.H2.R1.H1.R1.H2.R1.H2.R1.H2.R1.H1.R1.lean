import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Reduction `Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1` of step `Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1`.
The eight four-secants form a simple 4-regular graph by intersection on the
support. Split according to whether three four-secants meet pairwise on the support.
-/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset
open scoped Classical

private def four (M : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111)) : Finset (Fin 111) :=
  univ.filter fun l => (S.filter fun p => M l p = true).card = 4

private def triangle (M : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111)) : Prop :=
  ∃ a b c, a ∈ four M S ∧ b ∈ four M S ∧ c ∈ four M S ∧
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ∃ x y z, x ∈ S ∧ y ∈ S ∧ z ∈ S ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      M a x = true ∧ M b x = true ∧ M a y = true ∧ M c y = true ∧
      M b z = true ∧ M c z = true

private def profile (M : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111)) : Prop :=
  (four M S).card = 8 ∧
    ∀ p ∈ S, ((four M S).filter fun l => M l p = true).card = 2

def H1 : Prop :=
  ¬ ∃ (incidence : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111)),
    (∀ l, (univ.filter fun p => incidence l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => incidence l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) ∧
    S.card = 16 ∧
    (∀ l, (S.filter fun p => incidence l p = true).card ∈ ({0, 2, 4} : Finset ℕ)) ∧
    profile incidence S ∧ triangle incidence S

def H2 : Prop :=
  ¬ ∃ (incidence : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111)),
    (∀ l, (univ.filter fun p => incidence l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => incidence l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) ∧
    S.card = 16 ∧
    (∀ l, (S.filter fun p => incidence l p = true).card ∈ ({0, 2, 4} : Finset ℕ)) ∧
    profile incidence S ∧ ¬ triangle incidence S

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro withTriangle triangleFree
  rintro ⟨M, S, rows, cols, meet, join, size, shape⟩
  have hshape (l : Fin 111) :
      2 ∣ (S.filter fun p => M l p = true).card ∧ (S.filter fun p => M l p = true).card ≤ 6 := by
    have h := shape l
    simp only [mem_insert, mem_singleton] at h
    rcases h with h | h | h <;> simp [h]
  have noSix (l : Fin 111) : (S.filter fun p => M l p = true).card ≠ 6 := by
    have h := shape l
    simp only [mem_insert, mem_singleton] at h
    omega
  have noSixGlobal : (univ.filter fun l => (S.filter fun p => M l p = true).card = 6) =
      (∅ : Finset (Fin 111)) := by
    simp [noSix]
  have h4 := OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.OrderTenCaseShapes.sixteen_even_line_counts M cols join S size hshape
  have hsum : (four M S).card +
      3 * (univ.filter fun l => (S.filter fun p => M l p = true).card = 6).card = 8 := h4.1
  have props : profile M S := by
    refine ⟨by simpa [noSixGlobal] using hsum, ?_⟩
    intro p hp
    have hd := OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.OrderTenCaseShapes.sixteen_even_point_degrees M cols join S size hshape p hp
    change ((four M S).filter fun l => M l p = true).card +
      2 * ((univ.filter fun l => (S.filter fun q => M l q = true).card = 6).filter
        fun l => M l p = true).card = 2 at hd
    simpa [noSixGlobal] using hd
  by_cases h : triangle M S
  · exact withTriangle ⟨M, S, rows, cols, meet, join, size, shape, props, h⟩
  · exact triangleFree ⟨M, S, rows, cols, meet, join, size, shape, props, h⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
