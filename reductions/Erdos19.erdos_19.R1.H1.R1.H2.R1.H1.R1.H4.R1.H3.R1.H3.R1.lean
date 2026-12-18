import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1

/-!
# Reduction of Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3.R1.H3 (12 points, one 6-point
line `b`, all other lines of at most 3 points, s = 2 and exactly one 3-point line missing `b`)

Split of the case s = 2 and exactly one 3-point line missing `b` by t, the number of points of `b` on two 3-point lines
(t only grows when lines are added): H1: t ≤ 1; H2: t = 2; H3: t ≥ 3.
Each part is one bounded catalog (isomorphism classes counted with nauty).
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1

open scoped Classical

/-- Every point of `b` on at most two 3-point lines, one on exactly two; exactly one 3-point line missing `b`; at most
one point of `b` on two 3-point lines. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 12))) (b : Finset (Fin 12)),
    b ∈ L → b.card = 6 → (∀ a ∈ L, a ≠ b → a.card ≤ 3) →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card ≤ 2) →
    (∃ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card = 2) →
    (L.filter fun a => Disjoint a b ∧ a.card = 3).card = 1 →
    (b.filter fun x => 2 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card).card ≤ 1 →
    ∃ col : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B

/-- As H1, but exactly two points of `b` on two 3-point lines. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 12))) (b : Finset (Fin 12)),
    b ∈ L → b.card = 6 → (∀ a ∈ L, a ≠ b → a.card ≤ 3) →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card ≤ 2) →
    (∃ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card = 2) →
    (L.filter fun a => Disjoint a b ∧ a.card = 3).card = 1 →
    (b.filter fun x => 2 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card).card = 2 →
    ∃ col : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B

/-- As H1, but at least three points of `b` on two 3-point lines. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 12))) (b : Finset (Fin 12)),
    b ∈ L → b.card = 6 → (∀ a ∈ L, a ≠ b → a.card ≤ 3) →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card ≤ 2) →
    (∃ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card = 2) →
    (L.filter fun a => Disjoint a b ∧ a.card = 3).card = 1 →
    3 ≤ (b.filter fun x => 2 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card).card →
    ∃ col : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
  intro g1 g2 g3 L b hb hcard hle hsize hlin hcov hA hB hf
  rcases Nat.lt_or_ge (b.filter fun x => 2 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card).card 2 with ht | ht
  · exact g1 L b hb hcard hle hsize hlin hcov hA hB hf (by omega)
  · rcases Nat.lt_or_ge (b.filter fun x => 2 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card).card 3 with ht' | ht'
    · exact g2 L b hb hcard hle hsize hlin hcov hA hB hf (by omega)
    · exact g3 L b hb hcard hle hsize hlin hcov hA hB hf ht'

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
