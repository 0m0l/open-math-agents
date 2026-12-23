import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1

/-- The case with one block of size five. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 5) →
    (L.filter fun b => b.card = 5).card = 1 →
    L.card ≤ 35 →
    (L.filter fun b => 3 ≤ b.card).card ≤ 15 →
    (¬ ∃ c5 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c5 A ≠ c5 B) →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12 →
    (∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

/-- The case with two blocks of size five. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 5) →
    (L.filter fun b => b.card = 5).card = 2 →
    L.card ≤ 35 →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12 →
    (∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 L hsize hlin hcov hle5 hn5ge hn5le _hL28 hL35 _hL3ge hL3le hsupp hnocol5 hcol6 _hM
  have hc : (L.filter fun b => b.card = 5).card = 1 ∨ (L.filter fun b => b.card = 5).card = 2 := by
    omega
  rcases hc with h | h
  · exact h1 L hsize hlin hcov hle5 h hL35 hL3le hnocol5 hsupp hcol6
  · exact h2 L hsize hlin hcov hle5 h hL35 hsupp hcol6

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1
