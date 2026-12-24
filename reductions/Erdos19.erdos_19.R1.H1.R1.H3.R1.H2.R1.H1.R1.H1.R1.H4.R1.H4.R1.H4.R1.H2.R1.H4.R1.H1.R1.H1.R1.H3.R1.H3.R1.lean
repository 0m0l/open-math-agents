import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
import Mathlib.Tactic

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
(3425385 ≤ wc ∧ wc < 3425898 ∧ wc ≠ 3425484) → False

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
(3425898 ≤ wc ∧ wc < 3425964) → False

def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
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
(3425964 ≤ wc ∧ wc < 3434088 ∧ wc ≠ 3426252) → False

def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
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
(3434088 ≤ wc ∧ wc < 3434121) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 L L3 hsize hlin hcov hMcore hgeLo hle13 hW12 hb4 hn4 hno34 f wc hf hsurj hwsq hsort ⟨hlo, hhi, he0, he1⟩
  by_cases hr0 : wc < 3425898
  · exact h1 L hsize hlin hcov hMcore hgeLo hle13 hW12 hb4 hn4 hno34 f hf hsurj hwsq hsort (show 3425385 ≤ wc ∧ wc < 3425898 ∧ wc ≠ 3425484 from ⟨by omega, by omega, he0⟩)
  ·
    by_cases hr1 : wc < 3425964
    · exact h2 L hsize hlin hcov hMcore hgeLo hle13 hW12 hb4 hn4 hno34 f hf hsurj hwsq hsort (show 3425898 ≤ wc ∧ wc < 3425964 from ⟨by omega, by omega⟩)
    ·
      by_cases hr2 : wc < 3434088
      · exact h3 L hsize hlin hcov hMcore hgeLo hle13 hW12 hb4 hn4 hno34 f hf hsurj hwsq hsort (show 3425964 ≤ wc ∧ wc < 3434088 ∧ wc ≠ 3426252 from ⟨by omega, by omega, he1⟩)
      ·
        exact h4 L hsize hlin hcov hMcore hgeLo hle13 hW12 hb4 hn4 hno34 f hf hsurj hwsq hsort (show 3434088 ≤ wc ∧ wc < 3434121 from ⟨by omega, by omega⟩)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
