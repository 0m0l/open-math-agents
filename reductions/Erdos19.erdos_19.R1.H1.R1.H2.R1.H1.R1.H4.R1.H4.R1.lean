import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1

/-!
# Reduction of Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H4 (12 points, a 6-point line `b`, another line of at least 4 points)

Split by a second line of at least five points and, when all other lines have at most four
points, by s (the largest number of 3-point lines through one point of `b`) and f (the number of
3-point lines disjoint from `b`), which only grow when lines are added:
- H1: a second line of at least 5 points;
- H2: s ≤ 1 or s ≥ 3;
- H3: s = 2 and f = 0;
- H4: s = 2 and f ≥ 1.
H1 is a bounded catalog of 265 isomorphism classes (measured with nauty); H2, H3 and H4 are split
again before the bounded catalogs are checked.
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1

open scoped Classical

/-- A second line of at least five points. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 12))) (b : Finset (Fin 12)),
    b ∈ L → b.card = 6 → (∀ a ∈ L, a.card ≤ 6) → (∃ a ∈ L, a ≠ b ∧ 4 ≤ a.card) →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ a ∈ L, a ≠ b ∧ 5 ≤ a.card) →
    ∃ col : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B

/-- Other lines of at most 4 points; every point of `b` on at most one 3-point line, or one on at
least three. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 12))) (b : Finset (Fin 12)),
    b ∈ L → b.card = 6 → (∀ a ∈ L, a ≠ b → a.card ≤ 4) → (∃ a ∈ L, a ≠ b ∧ 4 ≤ a.card) →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    ((∀ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card ≤ 1) ∨ ∃ x ∈ b, 3 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card) →
    ∃ col : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B

/-- Other lines of at most 4 points; s = 2 and no 3-point line misses `b`. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 12))) (b : Finset (Fin 12)),
    b ∈ L → b.card = 6 → (∀ a ∈ L, a ≠ b → a.card ≤ 4) → (∃ a ∈ L, a ≠ b ∧ 4 ≤ a.card) →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card ≤ 2) →
    (∃ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card = 2) →
    (L.filter fun a => Disjoint a b ∧ a.card = 3).card = 0 →
    ∃ col : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B

/-- Other lines of at most 4 points; s = 2 and some 3-point line misses `b`. -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 12))) (b : Finset (Fin 12)),
    b ∈ L → b.card = 6 → (∀ a ∈ L, a ≠ b → a.card ≤ 4) → (∃ a ∈ L, a ≠ b ∧ 4 ≤ a.card) →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card ≤ 2) →
    (∃ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card = 2) →
    1 ≤ (L.filter fun a => Disjoint a b ∧ a.card = 3).card →
    ∃ col : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1.H4 := by
  intro g1 g2 g3 g4 L b hb hcard hmax hbig hsize hlin hcov
  by_cases h5 : ∃ a ∈ L, a ≠ b ∧ 5 ≤ a.card
  · exact g1 L b hb hcard hmax hbig hsize hlin hcov h5
  have hle : ∀ a ∈ L, a ≠ b → a.card ≤ 4 := by
    intro a ha hne
    by_contra h
    exact h5 ⟨a, ha, hne, by omega⟩
  by_cases hA : ∃ x ∈ b, 3 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card
  · exact g2 L b hb hcard hle hbig hsize hlin hcov (Or.inr hA)
  have hA' : ∀ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card ≤ 2 := by
    intro x hx
    by_contra h
    exact hA ⟨x, hx, by omega⟩
  by_cases hB : ∃ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card = 2
  · rcases Nat.lt_or_ge (L.filter fun a => Disjoint a b ∧ a.card = 3).card 1 with hf | hf
    · exact g3 L b hb hcard hle hbig hsize hlin hcov hA' hB (by omega)
    · exact g4 L b hb hcard hle hbig hsize hlin hcov hA' hB hf
  · refine g2 L b hb hcard hle hbig hsize hlin hcov (Or.inl fun x hx => ?_)
    have h2 := hA' x hx
    by_contra h
    exact hB ⟨x, hx, by omega⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
