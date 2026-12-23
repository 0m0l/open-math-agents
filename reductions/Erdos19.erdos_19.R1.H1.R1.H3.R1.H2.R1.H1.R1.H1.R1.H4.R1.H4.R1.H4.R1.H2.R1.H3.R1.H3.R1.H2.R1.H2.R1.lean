import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

open Finset

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
(#L3 = 13 ∨ #L3 = 12 ∨ #L3 = 9) → 12 ≤ #(L3.biUnion id) → (∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ #b₁ = 4 ∧ #b₂ = 4 ∧ ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
(∀ v : Fin 13, #(L3.filter fun b => v ∈ b) ≤ 5) →
(¬ ∃ c6 : ↑L3 → Fin 6, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B) →
(∃ c3 : ↑L3 → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
(¬ ∃ K ⊆ L3, #K = 7 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty) →
(¬ ∃ A ∈ L3, ∃ B ∈ L3, ∃ C ∈ L3, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C) → False

def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
#L3 = 11 → 12 ≤ #(L3.biUnion id) → (∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ #b₁ = 4 ∧ #b₂ = 4 ∧ ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
(∀ v : Fin 13, #(L3.filter fun b => v ∈ b) ≤ 5) →
(¬ ∃ c6 : ↑L3 → Fin 6, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B) →
(∃ c3 : ↑L3 → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
(¬ ∃ K ⊆ L3, #K = 7 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty) →
(¬ ∃ A ∈ L3, ∃ B ∈ L3, ∃ C ∈ L3, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C) → False

def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
#L3 = 10 → 12 ≤ #(L3.biUnion id) → (∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ #b₁ = 4 ∧ #b₂ = 4 ∧ ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
(∀ v : Fin 13, #(L3.filter fun b => v ∈ b) ≤ 5) →
(¬ ∃ c6 : ↑L3 → Fin 6, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B) →
(∃ c3 : ↑L3 → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
(¬ ∃ K ⊆ L3, #K = 7 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty) →
(¬ ∃ A ∈ L3, ∃ B ∈ L3, ∃ C ∈ L3, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C) → False

def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
9 ≤ #L3 → #L3 ≤ 13 → 33 ≤ #L → #L ≤ 54 → 12 ≤ #(L3.biUnion id) →
(∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ #b₁ = 4 ∧ #b₂ = 4 ∧ ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
(∃ v : Fin 13, #(L3.filter fun b => v ∈ b) = 4) → (∀ v : Fin 13, #(L3.filter fun b => v ∈ b) ≤ 4) →
(¬ ∃ c6 : ↑L3 → Fin 6, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B) →
(∃ c3 : ↑L3 → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
(¬ ∃ K ⊆ L3, #K = 7 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty) →
(∃ A ∈ L3, ∃ B ∈ L3, ∃ C ∈ L3, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C) →
∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 L L3 hsize hlin hcov hMcore hge9 hle13 hLlo hLhi hW12 hex4 hexD hleD hno6 hc7 hnoK7
  by_cases hInd : ∃ A ∈ L3, ∃ B ∈ L3, ∃ C ∈ L3, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C
  · exact h4 L hsize hlin hcov hMcore hge9 hle13 hLlo hLhi hW12 hex4 hexD hleD hno6 hc7 hnoK7 hInd
  · exfalso
    have hcard : #L3 = 13 ∨ #L3 = 12 ∨ #L3 = 11 ∨ #L3 = 10 ∨ #L3 = 9 := by omega
    rcases hcard with hc | hc | hc | hc | hc
    · exact h1 L hsize hlin hcov hMcore (Or.inl hc) hW12 hex4 (fun v => (hleD v).trans (by decide)) hno6 hc7 hnoK7 hInd
    · exact h1 L hsize hlin hcov hMcore (Or.inr (Or.inl hc)) hW12 hex4 (fun v => (hleD v).trans (by decide)) hno6 hc7 hnoK7 hInd
    · exact h2 L hsize hlin hcov hMcore hc hW12 hex4 (fun v => (hleD v).trans (by decide)) hno6 hc7 hnoK7 hInd
    · exact h3 L hsize hlin hcov hMcore hc hW12 hex4 (fun v => (hleD v).trans (by decide)) hno6 hc7 hnoK7 hInd
    · exact h1 L hsize hlin hcov hMcore (Or.inr (Or.inr hc)) hW12 hex4 (fun v => (hleD v).trans (by decide)) hno6 hc7 hnoK7 hInd

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
