import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1

/-!
# Reduction of Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H4.R1.H4 (other lines of at most 4 points, s = 2, a 3-point line missing `b`)

Split of the case s = 2 and f ≥ 1 by f and t (points of `b` on two 3-point lines), which only
grow when lines are added: H1: f = 1, t ≤ 1; H2: f = 1, t = 2; H3: f = 1, t ≥ 3; H4: f ≥ 2.
Each part is one bounded catalog (isomorphism classes counted with nauty).
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1

open scoped Classical

/-- s = 2, exactly one 3-point line misses `b`, at most one point of `b` on two 3-point lines. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 12))) (b : Finset (Fin 12)),
    b ∈ L → b.card = 6 → (∀ a ∈ L, a ≠ b → a.card ≤ 4) → (∃ a ∈ L, a ≠ b ∧ 4 ≤ a.card) →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card ≤ 2) →
    (∃ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card = 2) →
    (L.filter fun a => Disjoint a b ∧ a.card = 3).card = 1 →
    (b.filter fun x => 2 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card).card ≤ 1 →
    ∃ col : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B

/-- s = 2, exactly one 3-point line misses `b`, exactly two points of `b` on two 3-point lines. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 12))) (b : Finset (Fin 12)),
    b ∈ L → b.card = 6 → (∀ a ∈ L, a ≠ b → a.card ≤ 4) → (∃ a ∈ L, a ≠ b ∧ 4 ≤ a.card) →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card ≤ 2) →
    (∃ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card = 2) →
    (L.filter fun a => Disjoint a b ∧ a.card = 3).card = 1 →
    (b.filter fun x => 2 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card).card = 2 →
    ∃ col : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B

/-- s = 2, exactly one 3-point line misses `b`, at least three points of `b` on two 3-point lines. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 12))) (b : Finset (Fin 12)),
    b ∈ L → b.card = 6 → (∀ a ∈ L, a ≠ b → a.card ≤ 4) → (∃ a ∈ L, a ≠ b ∧ 4 ≤ a.card) →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card ≤ 2) →
    (∃ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card = 2) →
    (L.filter fun a => Disjoint a b ∧ a.card = 3).card = 1 →
    3 ≤ (b.filter fun x => 2 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card).card →
    ∃ col : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B

/-- s = 2 and at least two 3-point lines miss `b`. -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 12))) (b : Finset (Fin 12)),
    b ∈ L → b.card = 6 → (∀ a ∈ L, a ≠ b → a.card ≤ 4) → (∃ a ∈ L, a ≠ b ∧ 4 ≤ a.card) →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card ≤ 2) →
    (∃ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card = 2) →
    2 ≤ (L.filter fun a => Disjoint a b ∧ a.card = 3).card →
    ∃ col : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H4 := by
  intro g1 g2 g3 g4 L b hb hcard hle hbig hsize hlin hcov hs hB hf
  rcases Nat.lt_or_ge (L.filter fun a => Disjoint a b ∧ a.card = 3).card 2 with hf2 | hf2
  · have hf1 : (L.filter fun a => Disjoint a b ∧ a.card = 3).card = 1 := by omega
    rcases Nat.lt_or_ge (b.filter fun x => 2 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card).card 2 with ht | ht
    · exact g1 L b hb hcard hle hbig hsize hlin hcov hs hB hf1 (by omega)
    · rcases Nat.lt_or_ge (b.filter fun x => 2 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card).card 3 with ht' | ht'
      · exact g2 L b hb hcard hle hbig hsize hlin hcov hs hB hf1 (by omega)
      · exact g3 L b hb hcard hle hbig hsize hlin hcov hs hB hf1 ht'
  · exact g4 L b hb hcard hle hbig hsize hlin hcov hs hB hf2

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1
