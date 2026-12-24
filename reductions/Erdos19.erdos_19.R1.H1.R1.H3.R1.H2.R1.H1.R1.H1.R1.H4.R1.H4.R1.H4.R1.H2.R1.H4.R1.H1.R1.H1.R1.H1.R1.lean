import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
8 ≤ #L3 → #L3 ≤ 13 → 12 ≤ #(L3.biUnion id) → (∀ b ∈ L, #b ≤ 4) → #(L.filter fun b => #b = 4) = 3 →
(¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L, #b₁ = 4 ∧ #b₂ = 4 ∧ #b₃ = 4 ∧ Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
∀ (f : ↑L3 → Fin 6), let wc := ∑ i : Fin 6, (∑ X ∈ univ.filter (fun X : ↑L3 => f X = i), #X.1) * 16 ^ i.1;
(∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → f A ≠ f B) →
(∀ c : Fin 6, 1 ≤ #(univ.filter fun X : ↑L3 => f X = c)) →
(∀ g : ↑L3 → Fin 6, (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → g A ≠ g B) → (∀ c : Fin 6, 1 ≤ #(univ.filter fun X : ↑L3 => g X = c)) →
  ∑ c : Fin 6, (∑ X ∈ univ.filter (fun X : ↑L3 => g X = c), #X.1) ^ 2 ≤ ∑ c : Fin 6, (∑ X ∈ univ.filter (fun X : ↑L3 => f X = c), #X.1) ^ 2) →
(∀ i j : Fin 6, i.1 < j.1 → ∑ X ∈ univ.filter (fun X : ↑L3 => f X = j), #X.1 ≤ ∑ X ∈ univ.filter (fun X : ↑L3 => f X = i), #X.1) →
(wc ∈ ([3360972, 3425484, 3426252, 4474572] : List ℕ) ∧ ∃ v : Fin 13, #(L3.filter fun b => v ∈ b) = 0) → False

def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
8 ≤ #L3 → #L3 ≤ 13 → 12 ≤ #(L3.biUnion id) → (∀ b ∈ L, #b ≤ 4) → #(L.filter fun b => #b = 4) = 3 →
(¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L, #b₁ = 4 ∧ #b₂ = 4 ∧ #b₃ = 4 ∧ Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
∀ (f : ↑L3 → Fin 6), let wc := ∑ i : Fin 6, (∑ X ∈ univ.filter (fun X : ↑L3 => f X = i), #X.1) * 16 ^ i.1;
(∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → f A ≠ f B) →
(∀ c : Fin 6, 1 ≤ #(univ.filter fun X : ↑L3 => f X = c)) →
(∀ g : ↑L3 → Fin 6, (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → g A ≠ g B) → (∀ c : Fin 6, 1 ≤ #(univ.filter fun X : ↑L3 => g X = c)) →
  ∑ c : Fin 6, (∑ X ∈ univ.filter (fun X : ↑L3 => g X = c), #X.1) ^ 2 ≤ ∑ c : Fin 6, (∑ X ∈ univ.filter (fun X : ↑L3 => f X = c), #X.1) ^ 2) →
(∀ i j : Fin 6, i.1 < j.1 → ∑ X ∈ univ.filter (fun X : ↑L3 => f X = j), #X.1 ≤ ∑ X ∈ univ.filter (fun X : ↑L3 => f X = i), #X.1) →
(wc ∈ ([3360972, 3425484, 3426252, 4474572] : List ℕ) ∧ ∀ v : Fin 13, 1 ≤ #(L3.filter fun b => v ∈ b)) → False

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 L L3 hsize hlin hcov hMcore hgeLo hle13 hW12 hb4 hn4 hno34 f wc hf hsurj hwsq hsort hmem
  by_cases hv0 : ∃ v : Fin 13, #(L3.filter fun b => v ∈ b) = 0
  · exact h1 L hsize hlin hcov hMcore hgeLo hle13 hW12 hb4 hn4 hno34 f hf hsurj hwsq hsort ⟨hmem, hv0⟩
  · push Not at hv0
    exact h2 L hsize hlin hcov hMcore hgeLo hle13 hW12 hb4 hn4 hno34 f hf hsurj hwsq hsort
      ⟨hmem, fun v => Nat.pos_of_ne_zero (hv0 v)⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
