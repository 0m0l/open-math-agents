import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1

open scoped Classical
open E19H21Shared_H2

def H1 : Prop :=
  ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 5) →
    36 ≤ L.card →
    4 ≤ (L.filter fun b => 3 ≤ b.card).card →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 10 →
    (L.filter fun b => b.card = 5).card = 0 →
    (L.filter fun b => b.card = 4).card = 0 →
    (∃ v : Fin 12, (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card = 4) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

def H2 : Prop :=
  ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 5) →
    36 ≤ L.card →
    4 ≤ (L.filter fun b => 3 ≤ b.card).card →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 10 →
    (L.filter fun b => b.card = 5).card = 0 →
    (L.filter fun b => b.card = 4).card = 0 →
    (∀ v : Fin 12, (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 3) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro h1 h2 L hsize hlin hcov hle5 hLcard hm4 hw10 hm5_0 hm4_0
  by_cases hdeg4 : ∃ v : Fin 12, (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card = 4
  · exact h1 L hsize hlin hcov hle5 hLcard hm4 hw10 hm5_0 hm4_0 hdeg4
  · refine h2 L hsize hlin hcov hle5 hLcard hm4 hw10 hm5_0 hm4_0 ?_
    intro v
    have hle := deg3_le_4 L hlin hw10 v
    have hne : (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≠ 4 := fun h => hdeg4 ⟨v, h⟩
    omega

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1
