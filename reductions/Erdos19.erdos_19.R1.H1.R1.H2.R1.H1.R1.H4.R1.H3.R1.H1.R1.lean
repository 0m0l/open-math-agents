import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1

/-!
# Reduction of Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3.R1.H1 (12 points, one 6-point
line `b`, all other lines of at most 3 points, some point of `b` on at most one or at least three 3-point lines)

Split of the case s ≤ 1 or s ≥ 3 (s the largest number of 3-point lines through one point of
`b`), using f, the number of 3-point lines disjoint from `b`, and t, the number of points of `b`
on at least two 3-point lines (both only grow when lines are added):
- H1: s ≤ 1;
- H2: s ≥ 3 and f ≥ 1;
- H3: s ≥ 3, f = 0 and t ≤ 3;
- H4: s ≥ 3, f = 0 and t ≥ 4.
Each part is one bounded catalog (isomorphism classes counted with nauty).
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1

open scoped Classical

/-- Every point of `b` on at most one 3-point line. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 12))) (b : Finset (Fin 12)),
    b ∈ L → b.card = 6 → (∀ a ∈ L, a ≠ b → a.card ≤ 3) →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card ≤ 1) →
    ∃ col : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B

/-- A point of `b` on at least three 3-point lines, and a 3-point line missing `b`. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 12))) (b : Finset (Fin 12)),
    b ∈ L → b.card = 6 → (∀ a ∈ L, a ≠ b → a.card ≤ 3) →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ x ∈ b, 3 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card) →
    1 ≤ (L.filter fun a => Disjoint a b ∧ a.card = 3).card →
    ∃ col : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B

/-- A point of `b` on at least three 3-point lines, no 3-point line missing `b`, at most three points
of `b` on two or more 3-point lines. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 12))) (b : Finset (Fin 12)),
    b ∈ L → b.card = 6 → (∀ a ∈ L, a ≠ b → a.card ≤ 3) →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ x ∈ b, 3 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card) →
    (L.filter fun a => Disjoint a b ∧ a.card = 3).card = 0 →
    (b.filter fun x => 2 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card).card ≤ 3 →
    ∃ col : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B

/-- As H3, but at least four points of `b` on two or more 3-point lines. -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 12))) (b : Finset (Fin 12)),
    b ∈ L → b.card = 6 → (∀ a ∈ L, a ≠ b → a.card ≤ 3) →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ x ∈ b, 3 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card) →
    (L.filter fun a => Disjoint a b ∧ a.card = 3).card = 0 →
    4 ≤ (b.filter fun x => 2 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card).card →
    ∃ col : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro g1 g2 g3 g4 L b hb hcard hle hsize hlin hcov hcase
  rcases hcase with hs | hA
  · exact g1 L b hb hcard hle hsize hlin hcov hs
  · rcases Nat.lt_or_ge (L.filter fun a => Disjoint a b ∧ a.card = 3).card 1 with hf | hf
    · rcases Nat.lt_or_ge (b.filter fun x => 2 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card).card 4 with ht | ht
      · exact g3 L b hb hcard hle hsize hlin hcov hA (by omega) (by omega)
      · exact g4 L b hb hcard hle hsize hlin hcov hA (by omega) ht
    · exact g2 L b hb hcard hle hsize hlin hcov hA hf

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
