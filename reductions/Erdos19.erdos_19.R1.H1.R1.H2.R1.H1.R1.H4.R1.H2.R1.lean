import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1

/-!
# Reduction of Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H2 (11 points, a 5-point line `b`, all
lines of at most 5 points, another line of at least 4 points)

Split by three quantities that can only grow when lines are added, once at most two 3-point lines
pass through each point of `b`: s, the largest number of 3-point lines through one point of `b`;
f, the number of 3-point lines disjoint from `b`; t, the number of points of `b` on at least two
3-point lines:
- H1: a second 5-point line, or s ≤ 1, or s ≥ 3;
- H2: all other lines of at most 4 points, s = 2, f = 0 and t ≤ 2;
- H3: all other lines of at most 4 points, s = 2, f = 0 and t ≥ 3;
- H4: all other lines of at most 4 points, s = 2 and f ≥ 1.
Each part is a bounded catalog of at most about 2,000 isomorphism classes and 12,000 relabeling
transitions (measured with nauty), small enough for one checked proof file.
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1

open scoped Classical

/-- A second 5-point line, or every point of `b` on at most one 3-point line, or one on at least three. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 11))) (b : Finset (Fin 11)),
    b ∈ L → b.card = 5 → (∀ a ∈ L, a.card ≤ 5) → (∃ a ∈ L, a ≠ b ∧ 4 ≤ a.card) →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
    (∀ i j : Fin 11, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    ((∃ a ∈ L, a ≠ b ∧ a.card = 5) ∨
      (∀ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card ≤ 1) ∨
      ∃ x ∈ b, 3 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card) →
    ∃ col : L → Fin 11, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B

/-- Other lines of at most 4 points; s = 2, no 3-point line misses `b`, at most two points of `b`
on two 3-point lines. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 11))) (b : Finset (Fin 11)),
    b ∈ L → b.card = 5 → (∀ a ∈ L, a ≠ b → a.card ≤ 4) → (∃ a ∈ L, a ≠ b ∧ 4 ≤ a.card) →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
    (∀ i j : Fin 11, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card ≤ 2) →
    (∃ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card = 2) →
    (L.filter fun a => Disjoint a b ∧ a.card = 3).card = 0 →
    (b.filter fun x => 2 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card).card ≤ 2 →
    ∃ col : L → Fin 11, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B

/-- As H2, but at least three points of `b` on two 3-point lines. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 11))) (b : Finset (Fin 11)),
    b ∈ L → b.card = 5 → (∀ a ∈ L, a ≠ b → a.card ≤ 4) → (∃ a ∈ L, a ≠ b ∧ 4 ≤ a.card) →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
    (∀ i j : Fin 11, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card ≤ 2) →
    (L.filter fun a => Disjoint a b ∧ a.card = 3).card = 0 →
    3 ≤ (b.filter fun x => 2 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card).card →
    ∃ col : L → Fin 11, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B

/-- Other lines of at most 4 points; s = 2 and some 3-point line misses `b`. -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 11))) (b : Finset (Fin 11)),
    b ∈ L → b.card = 5 → (∀ a ∈ L, a ≠ b → a.card ≤ 4) → (∃ a ∈ L, a ≠ b ∧ 4 ≤ a.card) →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
    (∀ i j : Fin 11, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card ≤ 2) →
    (∃ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card = 2) →
    1 ≤ (L.filter fun a => Disjoint a b ∧ a.card = 3).card →
    ∃ col : L → Fin 11, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro g1 g2 g3 g4 L b hb hcard hmax hbig hsize hlin hcov
  by_cases h5 : ∃ a ∈ L, a ≠ b ∧ a.card = 5
  · exact g1 L b hb hcard hmax hbig hsize hlin hcov (Or.inl h5)
  have hle : ∀ a ∈ L, a ≠ b → a.card ≤ 4 := by
    intro a ha hne
    have := hmax a ha
    by_contra h
    exact h5 ⟨a, ha, hne, by omega⟩
  by_cases hA : ∃ x ∈ b, 3 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card
  · exact g1 L b hb hcard hmax hbig hsize hlin hcov (Or.inr (Or.inr hA))
  have hA' : ∀ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card ≤ 2 := by
    intro x hx
    by_contra h
    exact hA ⟨x, hx, by omega⟩
  by_cases hB : ∃ x ∈ b, (L.filter fun a => x ∈ a ∧ a.card = 3).card = 2
  · rcases Nat.lt_or_ge (L.filter fun a => Disjoint a b ∧ a.card = 3).card 1 with hf | hf
    · rcases Nat.lt_or_ge
        (b.filter fun x => 2 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card).card 3 with ht | ht
      · exact g2 L b hb hcard hle hbig hsize hlin hcov hA' hB (by omega) (by omega)
      · exact g3 L b hb hcard hle hbig hsize hlin hcov hA' (by omega) ht
    · exact g4 L b hb hcard hle hbig hsize hlin hcov hA' hB hf
  · refine g1 L b hb hcard hmax hbig hsize hlin hcov (Or.inr (Or.inl fun x hx => ?_))
    have h2 := hA' x hx
    by_contra h
    exact hB ⟨x, hx, by omega⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
