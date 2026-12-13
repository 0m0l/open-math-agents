import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1

/-!
# Reduction of Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3 (12 points, one 6-point line `b`,
all other lines of at most 3 points)

Split by two quantities that can only grow when lines are added: s, the largest number of
3-point lines through one point of `b`, and f, the number of 3-point lines disjoint from `b`:
- H1: s ≤ 1 or s ≥ 3;
- H2: s = 2 and f = 0;
- H3: s = 2 and f = 1;
- H4: s = 2 and f ≥ 2.
Each part has at most about 3,900 isomorphism classes and 34,000 relabeling transitions (measured
with nauty); H1, H2 and H3 are split again before the bounded catalogs are checked.
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1

open scoped Classical

/-- Some point of `b` lies on at least three 3-point lines, or every point of `b` on at most one. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 12))) (b : Finset (Fin 12)),
    b ∈ L → b.card = 6 → (∀ a ∈ L, a ≠ b → a.card ≤ 3) →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    ((∀ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card ≤ 1) ∨
      ∃ x ∈ b, 3 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card) →
    ∃ col : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B

/-- Every point of `b` on at most two 3-point lines, one on exactly two; no 3-point line misses `b`. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 12))) (b : Finset (Fin 12)),
    b ∈ L → b.card = 6 → (∀ a ∈ L, a ≠ b → a.card ≤ 3) →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card ≤ 2) →
    (∃ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card = 2) →
    (L.filter fun a => Disjoint a b ∧ a.card = 3).card = 0 →
    ∃ col : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B

/-- As H2, but exactly one 3-point line misses `b`. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 12))) (b : Finset (Fin 12)),
    b ∈ L → b.card = 6 → (∀ a ∈ L, a ≠ b → a.card ≤ 3) →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card ≤ 2) →
    (∃ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card = 2) →
    (L.filter fun a => Disjoint a b ∧ a.card = 3).card = 1 →
    ∃ col : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B

/-- As H2, but at least two 3-point lines miss `b`. -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 12))) (b : Finset (Fin 12)),
    b ∈ L → b.card = 6 → (∀ a ∈ L, a ≠ b → a.card ≤ 3) →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card ≤ 2) →
    (∃ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card = 2) →
    2 ≤ (L.filter fun a => Disjoint a b ∧ a.card = 3).card →
    ∃ col : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro g1 g2 g3 g4 L b hb hcard hle hsize hlin hcov
  by_cases hA : ∃ x ∈ b, 3 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card
  · exact g1 L b hb hcard hle hsize hlin hcov (Or.inr hA)
  · have hA' : ∀ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card ≤ 2 := by
      intro x hx
      by_contra h
      exact hA ⟨x, hx, by omega⟩
    by_cases hB : ∃ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card = 2
    · rcases Nat.lt_or_ge (L.filter fun a => Disjoint a b ∧ a.card = 3).card 2 with hf | hf
      · rcases Nat.lt_or_ge (L.filter fun a => Disjoint a b ∧ a.card = 3).card 1 with hf0 | hf1
        · exact g2 L b hb hcard hle hsize hlin hcov hA' hB (by omega)
        · exact g3 L b hb hcard hle hsize hlin hcov hA' hB (by omega)
      · exact g4 L b hb hcard hle hsize hlin hcov hA' hB hf
    · refine g1 L b hb hcard hle hsize hlin hcov (Or.inl fun x hx => ?_)
      have h2 := hA' x hx
      by_contra h
      exact hB ⟨x, hx, by omega⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
