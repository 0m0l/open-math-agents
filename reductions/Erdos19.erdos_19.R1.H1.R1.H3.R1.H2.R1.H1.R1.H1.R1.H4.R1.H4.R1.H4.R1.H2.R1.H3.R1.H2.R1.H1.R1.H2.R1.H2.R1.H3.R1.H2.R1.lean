import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
12 ≤ #(L3.biUnion id) → (∀ v : Fin 13, #(L3.filter fun b => v ∈ b) ≤ 5) →
∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁ ≠ b₂ → #b₁ = 4 → #b₂ = 4 → (∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
∀ (c3 : ↑L3 → Fin 6) (c6 : Fin 6 → Fin 6), Function.Injective c6 →
(∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) → (∀ c : Fin 6, ∃ B : ↑L3, c3 B = c) →
(∀ f : ↑L3 → Fin 6, (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → f A ≠ f B) → (∀ c, ∃ B, f B = c) →
  ∑ c : Fin 6, (∑ B ∈ univ.filter fun B => f B = c, #B.1) ^ 2 ≤
  ∑ c : Fin 6, (∑ B ∈ univ.filter fun B => c3 B = c, #B.1) ^ 2) →
∀ (cb1 cb2 : Fin 6), (∀ h : b₁ ∈ L3, c3 ⟨b₁, h⟩ = c6 cb1) → (∀ h : b₂ ∈ L3, c3 ⟨b₂, h⟩ = c6 cb2) →
let sc (i : Fin 6) := #(univ.filter fun B : ↑L3 => c3 B = c6 i);
(sc 0, sc 1, sc 2, sc 3, sc 4, sc 5, cb1.1, cb2.1) = (3,3,3,1,1,1,3,4) ∧ ((∃ w : Fin 13, #(L3.filter fun b => w ∈ b) = 0) ∨ ((∃ w : Fin 13, #(L3.filter fun b => w ∈ b) = 1 ∧ ∃ B : ↑L3, c3 B = c6 5 ∧ w ∈ B.1) ∧ ∀ v : Fin 13, #(L3.filter fun b => v ∈ b) = 1 → v ∉ b₁ → v ∉ b₂ → ∃ B : ↑L3, c3 B = c6 5 ∧ v ∈ B.1)) → False

def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
12 ≤ #(L3.biUnion id) → (∀ v : Fin 13, #(L3.filter fun b => v ∈ b) ≤ 5) →
∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁ ≠ b₂ → #b₁ = 4 → #b₂ = 4 → (∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
∀ (c3 : ↑L3 → Fin 6) (c6 : Fin 6 → Fin 6), Function.Injective c6 →
(∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) → (∀ c : Fin 6, ∃ B : ↑L3, c3 B = c) →
(∀ f : ↑L3 → Fin 6, (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → f A ≠ f B) → (∀ c, ∃ B, f B = c) →
  ∑ c : Fin 6, (∑ B ∈ univ.filter fun B => f B = c, #B.1) ^ 2 ≤
  ∑ c : Fin 6, (∑ B ∈ univ.filter fun B => c3 B = c, #B.1) ^ 2) →
∀ (cb1 cb2 : Fin 6), (∀ h : b₁ ∈ L3, c3 ⟨b₁, h⟩ = c6 cb1) → (∀ h : b₂ ∈ L3, c3 ⟨b₂, h⟩ = c6 cb2) →
let sc (i : Fin 6) := #(univ.filter fun B : ↑L3 => c3 B = c6 i);
(sc 0, sc 1, sc 2, sc 3, sc 4, sc 5, cb1.1, cb2.1) = (3,3,3,1,1,1,3,4) ∧ (¬ ((∃ w : Fin 13, #(L3.filter fun b => w ∈ b) = 0) ∨ ((∃ w : Fin 13, #(L3.filter fun b => w ∈ b) = 1 ∧ ∃ B : ↑L3, c3 B = c6 5 ∧ w ∈ B.1) ∧ ∀ v : Fin 13, #(L3.filter fun b => v ∈ b) = 1 → v ∉ b₁ → v ∉ b₂ → ∃ B : ↑L3, c3 B = c6 5 ∧ v ∈ B.1))) → False

def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
12 ≤ #(L3.biUnion id) → (∀ v : Fin 13, #(L3.filter fun b => v ∈ b) ≤ 5) →
∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁ ≠ b₂ → #b₁ = 4 → #b₂ = 4 → (∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
∀ (c3 : ↑L3 → Fin 6) (c6 : Fin 6 → Fin 6), Function.Injective c6 →
(∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) → (∀ c : Fin 6, ∃ B : ↑L3, c3 B = c) →
(∀ f : ↑L3 → Fin 6, (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → f A ≠ f B) → (∀ c, ∃ B, f B = c) →
  ∑ c : Fin 6, (∑ B ∈ univ.filter fun B => f B = c, #B.1) ^ 2 ≤
  ∑ c : Fin 6, (∑ B ∈ univ.filter fun B => c3 B = c, #B.1) ^ 2) →
∀ (cb1 cb2 : Fin 6), (∀ h : b₁ ∈ L3, c3 ⟨b₁, h⟩ = c6 cb1) → (∀ h : b₂ ∈ L3, c3 ⟨b₂, h⟩ = c6 cb2) →
let sc (i : Fin 6) := #(univ.filter fun B : ↑L3 => c3 B = c6 i);
(sc 0, sc 1, sc 2, sc 3, sc 4, sc 5, cb1.1, cb2.1) = (3,3,3,1,1,1,0,3) → False

def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
12 ≤ #(L3.biUnion id) → (∀ v : Fin 13, #(L3.filter fun b => v ∈ b) ≤ 5) →
∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁ ≠ b₂ → #b₁ = 4 → #b₂ = 4 → (∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
∀ (c3 : ↑L3 → Fin 6) (c6 : Fin 6 → Fin 6), Function.Injective c6 →
(∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) → (∀ c : Fin 6, ∃ B : ↑L3, c3 B = c) →
(∀ f : ↑L3 → Fin 6, (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → f A ≠ f B) → (∀ c, ∃ B, f B = c) →
  ∑ c : Fin 6, (∑ B ∈ univ.filter fun B => f B = c, #B.1) ^ 2 ≤
  ∑ c : Fin 6, (∑ B ∈ univ.filter fun B => c3 B = c, #B.1) ^ 2) →
∀ (cb1 cb2 : Fin 6), (∀ h : b₁ ∈ L3, c3 ⟨b₁, h⟩ = c6 cb1) → (∀ h : b₂ ∈ L3, c3 ⟨b₂, h⟩ = c6 cb2) →
let sc (i : Fin 6) := #(univ.filter fun B : ↑L3 => c3 B = c6 i);
(sc 0, sc 1, sc 2, sc 3, sc 4, sc 5, cb1.1, cb2.1) ∈ [(3,3,3,1,1,1,0,0),(3,3,3,1,1,1,0,1),(3,3,2,2,1,1,0,0),(3,3,2,2,1,1,0,1),(3,3,2,2,1,1,0,2),(3,3,2,2,1,1,0,4),(3,3,2,2,1,1,2,2),(3,3,2,2,1,1,2,3),(3,3,2,2,1,1,2,4),(3,3,2,2,1,1,4,5),(3,2,2,2,2,1,0,0),(3,2,2,2,2,1,0,1),(3,2,2,2,2,1,0,5),(3,2,2,2,2,1,1,1),(3,2,2,2,2,1,1,2),(3,2,2,2,2,1,1,5)] → False

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 L L3 hsize hlin hcov hMcore hW12 hd3 b₁ hb₁L b₂ hb₂L hne12 hb₁4 hb₂4 hrest3 c3 c6 hc6_inj hc3 hsurj hwsq cb1 cb2 hcb1c hcb2c sc hmem
  by_cases h73 : (sc 0, sc 1, sc 2, sc 3, sc 4, sc 5, cb1.1, cb2.1) = (3,3,3,1,1,1,3,4)
  · by_cases hsp : ((∃ w : Fin 13, #(L3.filter fun b => w ∈ b) = 0) ∨ ((∃ w : Fin 13, #(L3.filter fun b => w ∈ b) = 1 ∧ ∃ B : ↑L3, c3 B = c6 5 ∧ w ∈ B.1) ∧ ∀ v : Fin 13, #(L3.filter fun b => v ∈ b) = 1 → v ∉ b₁ → v ∉ b₂ → ∃ B : ↑L3, c3 B = c6 5 ∧ v ∈ B.1))
    · exact h1 L hsize hlin hcov hMcore hW12 hd3 b₁ hb₁L b₂ hb₂L hne12 hb₁4 hb₂4 hrest3 c3 c6 hc6_inj hc3 hsurj hwsq cb1 cb2 hcb1c hcb2c ⟨h73, hsp⟩
    · exact h2 L hsize hlin hcov hMcore hW12 hd3 b₁ hb₁L b₂ hb₂L hne12 hb₁4 hb₂4 hrest3 c3 c6 hc6_inj hc3 hsurj hwsq cb1 cb2 hcb1c hcb2c ⟨h73, hsp⟩
  · by_cases h72 : (sc 0, sc 1, sc 2, sc 3, sc 4, sc 5, cb1.1, cb2.1) = (3,3,3,1,1,1,0,3)
    · exact h3 L hsize hlin hcov hMcore hW12 hd3 b₁ hb₁L b₂ hb₂L hne12 hb₁4 hb₂4 hrest3 c3 c6 hc6_inj hc3 hsurj hwsq cb1 cb2 hcb1c hcb2c h72
    · have hrest : (sc 0, sc 1, sc 2, sc 3, sc 4, sc 5, cb1.1, cb2.1) ∈ [(3,3,3,1,1,1,0,0),(3,3,3,1,1,1,0,1),(3,3,2,2,1,1,0,0),(3,3,2,2,1,1,0,1),(3,3,2,2,1,1,0,2),(3,3,2,2,1,1,0,4),(3,3,2,2,1,1,2,2),(3,3,2,2,1,1,2,3),(3,3,2,2,1,1,2,4),(3,3,2,2,1,1,4,5),(3,2,2,2,2,1,0,0),(3,2,2,2,2,1,0,1),(3,2,2,2,2,1,0,5),(3,2,2,2,2,1,1,1),(3,2,2,2,2,1,1,2),(3,2,2,2,2,1,1,5)] := by simp only [List.mem_cons, List.not_mem_nil, or_false] at *; tauto
      exact h4 L hsize hlin hcov hMcore hW12 hd3 b₁ hb₁L b₂ hb₂L hne12 hb₁4 hb₂4 hrest3 c3 c6 hc6_inj hc3 hsurj hwsq cb1 cb2 hcb1c hcb2c hrest

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
