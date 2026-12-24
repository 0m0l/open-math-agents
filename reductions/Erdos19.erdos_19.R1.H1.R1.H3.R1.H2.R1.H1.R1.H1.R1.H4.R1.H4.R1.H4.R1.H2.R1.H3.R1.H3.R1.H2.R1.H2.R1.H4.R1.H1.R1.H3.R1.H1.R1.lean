import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

section

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1

def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
#L3 ≤ 11 →
(∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ #b₁ = 4 ∧ #b₂ = 4 ∧ ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
(∀ v : Fin 13, #(L3.filter fun b => v ∈ b) ≤ 5) →
(¬ ∃ c6 : ↑L3 → Fin 6, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B) →
(∃ c3 : ↑L3 → Fin 7,
  let sz (c : Fin 7) := #(univ.filter fun B : ↑L3 => c3 B = c);
  let wc (c : Fin 7) := #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c).biUnion id);
  (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
  (∀ c₁ c₂, c₁ ≠ c₂ → ∀ A : ↑L3, c3 A = c₁ → wc c₁ ≤ wc c₂ + #A.1 - 1 → ∃ B : ↑L3, c3 B = c₂ ∧ (A.1 ∩ B.1).Nonempty) ∧
  (∃! c, sz c = 4) ∧ (∀ c, sz c = 4 → wc c = 12) ∧ (∀ c, sz c = 2 → 8 ≤ wc c)) → False

def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
#L3 ≤ 11 →
(∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ #b₁ = 4 ∧ #b₂ = 4 ∧ ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
(∀ v : Fin 13, #(L3.filter fun b => v ∈ b) ≤ 5) →
(¬ ∃ c6 : ↑L3 → Fin 6, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B) →
(∃ c3 : ↑L3 → Fin 7,
  let sz (c : Fin 7) := #(univ.filter fun B : ↑L3 => c3 B = c);
  let wc (c : Fin 7) := #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c).biUnion id);
  (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
  (∀ c₁ c₂, c₁ ≠ c₂ → ∀ A : ↑L3, c3 A = c₁ → wc c₁ ≤ wc c₂ + #A.1 - 1 → ∃ B : ↑L3, c3 B = c₂ ∧ (A.1 ∩ B.1).Nonempty) ∧
  (∃! c, sz c = 4) ∧ (∀ c, sz c = 4 → wc c = 12) ∧ (∃ c, sz c = 2 ∧ wc c ≤ 7)) → False

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 L L3 hsize hlin hcov hMcore h11 hex4 hle5 hno6 ⟨c3, hc3, hwsq, huniq, hw12⟩
  by_cases hex27 : ∃ c : Fin 7, #(univ.filter fun B : ↑L3 => c3 B = c) = 2 ∧ #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c).biUnion id) ≤ 7
  · exact h2 L hsize hlin hcov hMcore h11 hex4 hle5 hno6 ⟨c3, hc3, hwsq, huniq, hw12, hex27⟩
  · push Not at hex27
    exact h1 L hsize hlin hcov hMcore h11 hex4 hle5 hno6 ⟨c3, hc3, hwsq, huniq, hw12, fun c hc => by have h := hex27 c hc; dsimp only [L3] at h ⊢; omega⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1

end
