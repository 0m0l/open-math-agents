import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
#L3 ≤ 13 → (∀ b ∈ L, #b ≤ 4) → #(L.filter fun b => #b = 4) ≤ 4 →
(∃ C ⊆ L3, #C = 7 ∧ ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) →
∃ c3 : ↑L3 → Fin 7, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B

def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
#L3 ≤ 13 → (∀ b ∈ L, #b ≤ 4) → #(L.filter fun b => #b = 4) ≤ 4 →
(∃ (c : Fin 5 → Finset (Fin 13)) (K : Finset (Finset (Fin 13))), (∀ i, c i ∈ L3) ∧ Function.Injective c ∧ (∀ i, Disjoint (c i) (c (i + 1))) ∧ (∀ i, (c i ∩ c (i + 2)).Nonempty) ∧ K ⊆ L3 ∧ #K = 4 ∧ (∀ k ∈ K, ∀ i, k ≠ c i) ∧ (∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty) ∧ (∀ k ∈ K, ∀ i, (k ∩ c i).Nonempty)) →
∃ c3 : ↑L3 → Fin 7, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B

def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
#L3 ≤ 13 → (∀ b ∈ L, #b ≤ 4) → #(L.filter fun b => #b = 4) ≤ 4 →
(∃ C K : Finset (Finset (Fin 13)), C ⊆ L3 ∧ #C = 7 ∧ (∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a ≠ b → a ≠ c → b ≠ c → Disjoint a b → Disjoint a c → Disjoint b c → False) ∧ (¬ ∃ Q ⊆ C, #Q = 4 ∧ ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → (a ∩ b).Nonempty) ∧ K ⊆ L3 ∧ #K = 3 ∧ Disjoint K C ∧ (∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty) ∧ (∀ k ∈ K, ∀ b ∈ C, (k ∩ b).Nonempty)) →
∃ c3 : ↑L3 → Fin 7, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro h1 h2 h3 L L3 hsize hlin hcov hle13 hb4 hn4 hor
  rcases hor with hk7 | hc5 | h7c
  · exact h1 L hsize hlin hcov hle13 hb4 hn4 hk7
  · exact h2 L hsize hlin hcov hle13 hb4 hn4 hc5
  · exact h3 L hsize hlin hcov hle13 hb4 hn4 h7c

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1
