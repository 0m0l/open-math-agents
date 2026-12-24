import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
(sc 0, sc 1, sc 2, sc 3, sc 4, sc 5, cb1.1, cb2.1) ∈ [(4,1,1,1,1,1,0,1),(4,1,1,1,1,1,1,2),(3,2,1,1,1,1,0,0),(3,2,1,1,1,1,0,1),(3,2,1,1,1,1,0,2),(3,2,1,1,1,1,1,1),(3,2,1,1,1,1,1,2),(3,2,1,1,1,1,2,3)] → False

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
(sc 0, sc 1, sc 2, sc 3, sc 4, sc 5, cb1.1, cb2.1) ∈ [(4,2,1,1,1,1,0,1),(4,2,1,1,1,1,0,2),(4,2,1,1,1,1,1,1),(4,2,1,1,1,1,1,2),(4,2,1,1,1,1,2,3),(3,3,1,1,1,1,0,0),(3,3,1,1,1,1,0,1),(3,3,1,1,1,1,0,2),(3,3,1,1,1,1,2,3),(3,2,2,1,1,1,0,0),(3,2,2,1,1,1,0,1),(3,2,2,1,1,1,0,3),(3,2,2,1,1,1,1,1),(3,2,2,1,1,1,1,2),(3,2,2,1,1,1,1,3),(3,2,2,1,1,1,3,4)] → False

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
(sc 0, sc 1, sc 2, sc 3, sc 4, sc 5, cb1.1, cb2.1) ∈ [(4,3,1,1,1,1,0,1),(4,3,1,1,1,1,0,2),(4,3,1,1,1,1,1,1),(4,3,1,1,1,1,1,2),(4,3,1,1,1,1,2,3),(4,2,2,1,1,1,0,1),(4,2,2,1,1,1,0,3),(4,2,2,1,1,1,1,1),(4,2,2,1,1,1,1,2),(4,2,2,1,1,1,1,3),(4,2,2,1,1,1,3,4)] → False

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
(sc 0, sc 1, sc 2, sc 3, sc 4, sc 5, cb1.1, cb2.1) ∈ [(3,3,2,1,1,1,0,0),(3,3,2,1,1,1,0,1),(3,3,2,1,1,1,0,2),(3,3,2,1,1,1,0,3),(3,3,2,1,1,1,2,2),(3,3,2,1,1,1,2,3),(3,3,2,1,1,1,3,4),(3,2,2,2,1,1,0,0),(3,2,2,2,1,1,0,1),(3,2,2,2,1,1,0,4),(3,2,2,2,1,1,1,1),(3,2,2,2,1,1,1,2),(3,2,2,2,1,1,1,4),(3,2,2,2,1,1,4,5)] → False

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 L L3 hsize hlin hcov hMcore hW12 hd3 b₁ hb₁L b₂ hb₂L hne12 hb₁4 hb₂4 hrest3 c3 c6 hc6_inj hc3 hsurj hwsq cb1 cb2 hcb1c hcb2c sc wc hpred
  obtain ⟨hge9, hle11, hsc0_ge3, hsc_desc, hwc_desc, hcb1_lt5, hcb1_le_cb2, hcb_eq, hwc0⟩ := hpred
  have hL3sum : sc 0 + sc 1 + sc 2 + sc 3 + sc 4 + sc 5 = L3.card := by
    have hbij := Finite.injective_iff_bijective.mp hc6_inj
    have h1 : L3.card = ∑ c : Fin 6, #(univ.filter fun B : ↑L3 => c3 B = c) := by
      simpa using Finset.card_eq_sum_card_fiberwise (f := c3) (s := (univ : Finset (↑L3))) (t := univ) (fun _ _ => mem_univ _)
    have h2 : ∑ c : Fin 6, #(univ.filter fun B : ↑L3 => c3 B = c) = ∑ i : Fin 6, sc i :=
      (Fintype.sum_bijective c6 hbij _ _ (fun _ => rfl)).symm
    rw [h1, h2, Fin.sum_univ_six]
  have hpos5 : 1 ≤ sc 5 := by obtain ⟨B, hB⟩ := hsurj (c6 5); exact card_pos.mpr ⟨B, mem_filter.mpr ⟨mem_univ _, hB⟩⟩
  have hd0 : sc 1 ≤ sc 0 := hsc_desc 0; have hd1 : sc 2 ≤ sc 1 := hsc_desc 1
  have hd2 : sc 3 ≤ sc 2 := hsc_desc 2; have hd3' : sc 4 ≤ sc 3 := hsc_desc 3
  have hd4 : sc 5 ≤ sc 4 := hsc_desc 4
  have hw0 : wc 1 ≤ wc 0 := hwc_desc 0; have hw1 : wc 2 ≤ wc 1 := hwc_desc 1
  have hw2 : wc 3 ≤ wc 2 := hwc_desc 2; have hw3 : wc 4 ≤ wc 3 := hwc_desc 3
  have hw4 : wc 5 ≤ wc 4 := hwc_desc 4
  dsimp only [wc] at hw0 hw1 hw2 hw3 hw4 hwc0
  have hsc0_le4 : sc 0 ≤ 4 := by omega
  have hget : [sc 0, sc 1, sc 2, sc 3, sc 4, sc 5].getD cb1.1 0 = sc cb1 := by fin_cases cb1 <;> rfl
  have hcb_eq' : cb1.1 = cb2.1 → 2 ≤ [sc 0, sc 1, sc 2, sc 3, sc 4, sc 5].getD cb1.1 0 := fun h => hget.symm ▸ hcb_eq (Fin.ext h)
  have h01 : ((0 : Fin 6) = cb1) ↔ 0 = cb1.1 := by simp [Fin.ext_iff]
  have h02 : ((0 : Fin 6) = cb2) ↔ 0 = cb2.1 := by simp [Fin.ext_iff]
  have h11 : ((1 : Fin 6) = cb1) ↔ 1 = cb1.1 := by simp [Fin.ext_iff]
  have h12 : ((1 : Fin 6) = cb2) ↔ 1 = cb2.1 := by simp [Fin.ext_iff]
  have h21 : ((2 : Fin 6) = cb1) ↔ 2 = cb1.1 := by simp [Fin.ext_iff]
  have h22 : ((2 : Fin 6) = cb2) ↔ 2 = cb2.1 := by simp [Fin.ext_iff]
  have h31 : ((3 : Fin 6) = cb1) ↔ 3 = cb1.1 := by simp [Fin.ext_iff]
  have h32 : ((3 : Fin 6) = cb2) ↔ 3 = cb2.1 := by simp [Fin.ext_iff]
  have h41 : ((4 : Fin 6) = cb1) ↔ 4 = cb1.1 := by simp [Fin.ext_iff]
  have h42 : ((4 : Fin 6) = cb2) ↔ 4 = cb2.1 := by simp [Fin.ext_iff]
  have h51 : ((5 : Fin 6) = cb1) ↔ 5 = cb1.1 := by simp [Fin.ext_iff]
  have h52 : ((5 : Fin 6) = cb2) ↔ 5 = cb2.1 := by simp [Fin.ext_iff]
  simp only [h01, h02, h11, h12, h21, h22, h31, h32, h41, h42, h51, h52] at hw0 hw1 hw2 hw3 hw4 hwc0
  by_cases h9 : L3.card = 9
  · have hcanon_mem : ∀ s0 s1 s2 s3 s4 s5 c1 c2 : ℕ,
        s0 ≤ 4 → s1 ≤ 4 → s2 ≤ 4 → s3 ≤ 4 → s4 ≤ 4 → s5 ≤ 4 → c1 < 5 → c2 < 6 →
        9 ≤ s0 + s1 + s2 + s3 + s4 + s5 → s0 + s1 + s2 + s3 + s4 + s5 ≤ 9 →
        1 ≤ s5 → 3 ≤ s0 → s1 ≤ s0 → s2 ≤ s1 → s3 ≤ s2 → s4 ≤ s3 → s5 ≤ s4 →
        c1 ≤ c2 → (c1 = c2 → 2 ≤ [s0,s1,s2,s3,s4,s5].getD c1 0) →
        3 * s0 + (if 0 = c1 then 1 else 0) + (if 0 = c2 then 1 else 0) ≤ 13 →
        3 * s1 + (if 1 = c1 then 1 else 0) + (if 1 = c2 then 1 else 0) ≤ 3 * s0 + (if 0 = c1 then 1 else 0) + (if 0 = c2 then 1 else 0) →
        3 * s2 + (if 2 = c1 then 1 else 0) + (if 2 = c2 then 1 else 0) ≤ 3 * s1 + (if 1 = c1 then 1 else 0) + (if 1 = c2 then 1 else 0) →
        3 * s3 + (if 3 = c1 then 1 else 0) + (if 3 = c2 then 1 else 0) ≤ 3 * s2 + (if 2 = c1 then 1 else 0) + (if 2 = c2 then 1 else 0) →
        3 * s4 + (if 4 = c1 then 1 else 0) + (if 4 = c2 then 1 else 0) ≤ 3 * s3 + (if 3 = c1 then 1 else 0) + (if 3 = c2 then 1 else 0) →
        3 * s5 + (if 5 = c1 then 1 else 0) + (if 5 = c2 then 1 else 0) ≤ 3 * s4 + (if 4 = c1 then 1 else 0) + (if 4 = c2 then 1 else 0) →
        (True) →
        (s0, s1, s2, s3, s4, s5, c1, c2) ∈ [(4,1,1,1,1,1,0,1),(4,1,1,1,1,1,1,2),(3,2,1,1,1,1,0,0),(3,2,1,1,1,1,0,1),(3,2,1,1,1,1,0,2),(3,2,1,1,1,1,1,1),(3,2,1,1,1,1,1,2),(3,2,1,1,1,1,2,3)] := by
      intro s0 s1 s2 s3 s4 s5 c1 c2 h0 h1 h2 h3 h4 h5 hc1 hc2 hlo hhi hp5 hs0 hd0 hd1 hd2 hd3 hd4 hle heq hw0 hw1 hw2 hw3 hw4 hw5 hex
      clear * - h0 h1 h2 h3 h4 h5 hc1 hc2 hlo hhi hp5 hs0 hd0 hd1 hd2 hd3 hd4 hle heq hw0 hw1 hw2 hw3 hw4 hw5 hex
      have hs : (s0 = 3 ∧ s1 = 2 ∧ s2 = 1 ∧ s3 = 1 ∧ s4 = 1 ∧ s5 = 1) ∨ (s0 = 4 ∧ s1 = 1 ∧ s2 = 1 ∧ s3 = 1 ∧ s4 = 1 ∧ s5 = 1) := by omega
      rcases hs with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      all_goals
        interval_cases c1 <;> interval_cases c2 <;>
          first | (simp; done) | (exfalso; simp at hw0 hw1 hw2 hw3 hw4 hw5 heq hle; try omega)
    exact h1 L hsize hlin hcov hMcore hW12 hd3 b₁ hb₁L b₂ hb₂L hne12 hb₁4 hb₂4 hrest3 c3 c6 hc6_inj hc3 hsurj hwsq cb1 cb2 hcb1c hcb2c (hcanon_mem (sc 0) (sc 1) (sc 2) (sc 3) (sc 4) (sc 5) cb1.1 cb2.1 hsc0_le4 (by omega) (by omega) (by omega) (by omega) (by omega) hcb1_lt5 cb2.2 (by omega) (by omega) hpos5 hsc0_ge3 hd0 hd1 hd2 hd3' hd4 hcb1_le_cb2 hcb_eq' hwc0 hw0 hw1 hw2 hw3 hw4 trivial)
  · by_cases h10 : L3.card = 10
    · have hcanon_mem : ∀ s0 s1 s2 s3 s4 s5 c1 c2 : ℕ,
          s0 ≤ 4 → s1 ≤ 4 → s2 ≤ 4 → s3 ≤ 4 → s4 ≤ 4 → s5 ≤ 4 → c1 < 5 → c2 < 6 →
          10 ≤ s0 + s1 + s2 + s3 + s4 + s5 → s0 + s1 + s2 + s3 + s4 + s5 ≤ 10 →
          1 ≤ s5 → 3 ≤ s0 → s1 ≤ s0 → s2 ≤ s1 → s3 ≤ s2 → s4 ≤ s3 → s5 ≤ s4 →
          c1 ≤ c2 → (c1 = c2 → 2 ≤ [s0,s1,s2,s3,s4,s5].getD c1 0) →
          3 * s0 + (if 0 = c1 then 1 else 0) + (if 0 = c2 then 1 else 0) ≤ 13 →
          3 * s1 + (if 1 = c1 then 1 else 0) + (if 1 = c2 then 1 else 0) ≤ 3 * s0 + (if 0 = c1 then 1 else 0) + (if 0 = c2 then 1 else 0) →
          3 * s2 + (if 2 = c1 then 1 else 0) + (if 2 = c2 then 1 else 0) ≤ 3 * s1 + (if 1 = c1 then 1 else 0) + (if 1 = c2 then 1 else 0) →
          3 * s3 + (if 3 = c1 then 1 else 0) + (if 3 = c2 then 1 else 0) ≤ 3 * s2 + (if 2 = c1 then 1 else 0) + (if 2 = c2 then 1 else 0) →
          3 * s4 + (if 4 = c1 then 1 else 0) + (if 4 = c2 then 1 else 0) ≤ 3 * s3 + (if 3 = c1 then 1 else 0) + (if 3 = c2 then 1 else 0) →
          3 * s5 + (if 5 = c1 then 1 else 0) + (if 5 = c2 then 1 else 0) ≤ 3 * s4 + (if 4 = c1 then 1 else 0) + (if 4 = c2 then 1 else 0) →
          (True) →
          (s0, s1, s2, s3, s4, s5, c1, c2) ∈ [(4,2,1,1,1,1,0,1),(4,2,1,1,1,1,0,2),(4,2,1,1,1,1,1,1),(4,2,1,1,1,1,1,2),(4,2,1,1,1,1,2,3),(3,3,1,1,1,1,0,0),(3,3,1,1,1,1,0,1),(3,3,1,1,1,1,0,2),(3,3,1,1,1,1,2,3),(3,2,2,1,1,1,0,0),(3,2,2,1,1,1,0,1),(3,2,2,1,1,1,0,3),(3,2,2,1,1,1,1,1),(3,2,2,1,1,1,1,2),(3,2,2,1,1,1,1,3),(3,2,2,1,1,1,3,4)] := by
        intro s0 s1 s2 s3 s4 s5 c1 c2 h0 h1 h2 h3 h4 h5 hc1 hc2 hlo hhi hp5 hs0 hd0 hd1 hd2 hd3 hd4 hle heq hw0 hw1 hw2 hw3 hw4 hw5 hex
        clear * - h0 h1 h2 h3 h4 h5 hc1 hc2 hlo hhi hp5 hs0 hd0 hd1 hd2 hd3 hd4 hle heq hw0 hw1 hw2 hw3 hw4 hw5 hex
        have hs : (s0 = 3 ∧ s1 = 2 ∧ s2 = 2 ∧ s3 = 1 ∧ s4 = 1 ∧ s5 = 1) ∨ (s0 = 3 ∧ s1 = 3 ∧ s2 = 1 ∧ s3 = 1 ∧ s4 = 1 ∧ s5 = 1) ∨ (s0 = 4 ∧ s1 = 2 ∧ s2 = 1 ∧ s3 = 1 ∧ s4 = 1 ∧ s5 = 1) := by omega
        rcases hs with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        all_goals
          interval_cases c1 <;> interval_cases c2 <;>
            first | (simp; done) | (exfalso; simp at hw0 hw1 hw2 hw3 hw4 hw5 heq hle; try omega)
      exact h2 L hsize hlin hcov hMcore hW12 hd3 b₁ hb₁L b₂ hb₂L hne12 hb₁4 hb₂4 hrest3 c3 c6 hc6_inj hc3 hsurj hwsq cb1 cb2 hcb1c hcb2c (hcanon_mem (sc 0) (sc 1) (sc 2) (sc 3) (sc 4) (sc 5) cb1.1 cb2.1 hsc0_le4 (by omega) (by omega) (by omega) (by omega) (by omega) hcb1_lt5 cb2.2 (by omega) (by omega) hpos5 hsc0_ge3 hd0 hd1 hd2 hd3' hd4 hcb1_le_cb2 hcb_eq' hwc0 hw0 hw1 hw2 hw3 hw4 trivial)
    · have h11 : L3.card = 11 := by omega
      by_cases hs4 : sc 0 = 4
      · have hcanon_mem : ∀ s0 s1 s2 s3 s4 s5 c1 c2 : ℕ,
            s0 ≤ 4 → s1 ≤ 4 → s2 ≤ 4 → s3 ≤ 4 → s4 ≤ 4 → s5 ≤ 4 → c1 < 5 → c2 < 6 →
            11 ≤ s0 + s1 + s2 + s3 + s4 + s5 → s0 + s1 + s2 + s3 + s4 + s5 ≤ 11 →
            1 ≤ s5 → 3 ≤ s0 → s1 ≤ s0 → s2 ≤ s1 → s3 ≤ s2 → s4 ≤ s3 → s5 ≤ s4 →
            c1 ≤ c2 → (c1 = c2 → 2 ≤ [s0,s1,s2,s3,s4,s5].getD c1 0) →
            3 * s0 + (if 0 = c1 then 1 else 0) + (if 0 = c2 then 1 else 0) ≤ 13 →
            3 * s1 + (if 1 = c1 then 1 else 0) + (if 1 = c2 then 1 else 0) ≤ 3 * s0 + (if 0 = c1 then 1 else 0) + (if 0 = c2 then 1 else 0) →
            3 * s2 + (if 2 = c1 then 1 else 0) + (if 2 = c2 then 1 else 0) ≤ 3 * s1 + (if 1 = c1 then 1 else 0) + (if 1 = c2 then 1 else 0) →
            3 * s3 + (if 3 = c1 then 1 else 0) + (if 3 = c2 then 1 else 0) ≤ 3 * s2 + (if 2 = c1 then 1 else 0) + (if 2 = c2 then 1 else 0) →
            3 * s4 + (if 4 = c1 then 1 else 0) + (if 4 = c2 then 1 else 0) ≤ 3 * s3 + (if 3 = c1 then 1 else 0) + (if 3 = c2 then 1 else 0) →
            3 * s5 + (if 5 = c1 then 1 else 0) + (if 5 = c2 then 1 else 0) ≤ 3 * s4 + (if 4 = c1 then 1 else 0) + (if 4 = c2 then 1 else 0) →
            (s0 = 4) →
            (s0, s1, s2, s3, s4, s5, c1, c2) ∈ [(4,3,1,1,1,1,0,1),(4,3,1,1,1,1,0,2),(4,3,1,1,1,1,1,1),(4,3,1,1,1,1,1,2),(4,3,1,1,1,1,2,3),(4,2,2,1,1,1,0,1),(4,2,2,1,1,1,0,3),(4,2,2,1,1,1,1,1),(4,2,2,1,1,1,1,2),(4,2,2,1,1,1,1,3),(4,2,2,1,1,1,3,4)] := by
          intro s0 s1 s2 s3 s4 s5 c1 c2 h0 h1 h2 h3 h4 h5 hc1 hc2 hlo hhi hp5 hs0 hd0 hd1 hd2 hd3 hd4 hle heq hw0 hw1 hw2 hw3 hw4 hw5 hex
          clear * - h0 h1 h2 h3 h4 h5 hc1 hc2 hlo hhi hp5 hs0 hd0 hd1 hd2 hd3 hd4 hle heq hw0 hw1 hw2 hw3 hw4 hw5 hex
          have hs : (s0 = 4 ∧ s1 = 2 ∧ s2 = 2 ∧ s3 = 1 ∧ s4 = 1 ∧ s5 = 1) ∨ (s0 = 4 ∧ s1 = 3 ∧ s2 = 1 ∧ s3 = 1 ∧ s4 = 1 ∧ s5 = 1) := by omega
          rcases hs with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          all_goals
            interval_cases c1 <;> interval_cases c2 <;>
              first | (simp; done) | (exfalso; simp at hw0 hw1 hw2 hw3 hw4 hw5 heq hle; try omega)
        exact h3 L hsize hlin hcov hMcore hW12 hd3 b₁ hb₁L b₂ hb₂L hne12 hb₁4 hb₂4 hrest3 c3 c6 hc6_inj hc3 hsurj hwsq cb1 cb2 hcb1c hcb2c (hcanon_mem (sc 0) (sc 1) (sc 2) (sc 3) (sc 4) (sc 5) cb1.1 cb2.1 hsc0_le4 (by omega) (by omega) (by omega) (by omega) (by omega) hcb1_lt5 cb2.2 (by omega) (by omega) hpos5 hsc0_ge3 hd0 hd1 hd2 hd3' hd4 hcb1_le_cb2 hcb_eq' hwc0 hw0 hw1 hw2 hw3 hw4 hs4)
      · have hs3 : sc 0 = 3 := by omega
        have hcanon_mem : ∀ s0 s1 s2 s3 s4 s5 c1 c2 : ℕ,
            s0 ≤ 4 → s1 ≤ 4 → s2 ≤ 4 → s3 ≤ 4 → s4 ≤ 4 → s5 ≤ 4 → c1 < 5 → c2 < 6 →
            11 ≤ s0 + s1 + s2 + s3 + s4 + s5 → s0 + s1 + s2 + s3 + s4 + s5 ≤ 11 →
            1 ≤ s5 → 3 ≤ s0 → s1 ≤ s0 → s2 ≤ s1 → s3 ≤ s2 → s4 ≤ s3 → s5 ≤ s4 →
            c1 ≤ c2 → (c1 = c2 → 2 ≤ [s0,s1,s2,s3,s4,s5].getD c1 0) →
            3 * s0 + (if 0 = c1 then 1 else 0) + (if 0 = c2 then 1 else 0) ≤ 13 →
            3 * s1 + (if 1 = c1 then 1 else 0) + (if 1 = c2 then 1 else 0) ≤ 3 * s0 + (if 0 = c1 then 1 else 0) + (if 0 = c2 then 1 else 0) →
            3 * s2 + (if 2 = c1 then 1 else 0) + (if 2 = c2 then 1 else 0) ≤ 3 * s1 + (if 1 = c1 then 1 else 0) + (if 1 = c2 then 1 else 0) →
            3 * s3 + (if 3 = c1 then 1 else 0) + (if 3 = c2 then 1 else 0) ≤ 3 * s2 + (if 2 = c1 then 1 else 0) + (if 2 = c2 then 1 else 0) →
            3 * s4 + (if 4 = c1 then 1 else 0) + (if 4 = c2 then 1 else 0) ≤ 3 * s3 + (if 3 = c1 then 1 else 0) + (if 3 = c2 then 1 else 0) →
            3 * s5 + (if 5 = c1 then 1 else 0) + (if 5 = c2 then 1 else 0) ≤ 3 * s4 + (if 4 = c1 then 1 else 0) + (if 4 = c2 then 1 else 0) →
            (s0 = 3) →
            (s0, s1, s2, s3, s4, s5, c1, c2) ∈ [(3,3,2,1,1,1,0,0),(3,3,2,1,1,1,0,1),(3,3,2,1,1,1,0,2),(3,3,2,1,1,1,0,3),(3,3,2,1,1,1,2,2),(3,3,2,1,1,1,2,3),(3,3,2,1,1,1,3,4),(3,2,2,2,1,1,0,0),(3,2,2,2,1,1,0,1),(3,2,2,2,1,1,0,4),(3,2,2,2,1,1,1,1),(3,2,2,2,1,1,1,2),(3,2,2,2,1,1,1,4),(3,2,2,2,1,1,4,5)] := by
          intro s0 s1 s2 s3 s4 s5 c1 c2 h0 h1 h2 h3 h4 h5 hc1 hc2 hlo hhi hp5 hs0 hd0 hd1 hd2 hd3 hd4 hle heq hw0 hw1 hw2 hw3 hw4 hw5 hex
          clear * - h0 h1 h2 h3 h4 h5 hc1 hc2 hlo hhi hp5 hs0 hd0 hd1 hd2 hd3 hd4 hle heq hw0 hw1 hw2 hw3 hw4 hw5 hex
          have hs : (s0 = 3 ∧ s1 = 2 ∧ s2 = 2 ∧ s3 = 2 ∧ s4 = 1 ∧ s5 = 1) ∨ (s0 = 3 ∧ s1 = 3 ∧ s2 = 2 ∧ s3 = 1 ∧ s4 = 1 ∧ s5 = 1) := by omega
          rcases hs with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          all_goals
            interval_cases c1 <;> interval_cases c2 <;>
              first | (simp; done) | (exfalso; simp at hw0 hw1 hw2 hw3 hw4 hw5 heq hle; try omega)
        exact h4 L hsize hlin hcov hMcore hW12 hd3 b₁ hb₁L b₂ hb₂L hne12 hb₁4 hb₂4 hrest3 c3 c6 hc6_inj hc3 hsurj hwsq cb1 cb2 hcb1c hcb2c (hcanon_mem (sc 0) (sc 1) (sc 2) (sc 3) (sc 4) (sc 5) cb1.1 cb2.1 hsc0_le4 (by omega) (by omega) (by omega) (by omega) (by omega) hcb1_lt5 cb2.2 (by omega) (by omega) hpos5 hsc0_ge3 hd0 hd1 hd2 hd3' hd4 hcb1_le_cb2 hcb_eq' hwc0 hw0 hw1 hw2 hw3 hw4 hs3)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
