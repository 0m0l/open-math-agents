import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

section

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1

def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
#L3 ≤ 13 →
(∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ #b₁ = 4 ∧ #b₂ = 4 ∧ ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
(∀ v : Fin 13, #(L3.filter fun b => v ∈ b) ≤ 5) →
(¬ ∃ c6 : ↑L3 → Fin 6, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B) →
(∃ c3 : ↑L3 → Fin 7,
  let sz (c : Fin 7) := #(univ.filter fun B : ↑L3 => c3 B = c);
  let wc (c : Fin 7) := #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c).biUnion id);
  (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
  (∀ c₁ c₂, c₁ ≠ c₂ → ∀ A : ↑L3, c3 A = c₁ → wc c₁ ≤ wc c₂ + #A.1 - 1 → ∃ B : ↑L3, c3 B = c₂ ∧ (A.1 ∩ B.1).Nonempty) ∧
  (∃ c₁ c₂, c₁ ≠ c₂ ∧ sz c₁ = 4 ∧ sz c₂ = 4)) → False

def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
#L3 ≤ 13 →
(∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ #b₁ = 4 ∧ #b₂ = 4 ∧ ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
(∀ v : Fin 13, #(L3.filter fun b => v ∈ b) ≤ 5) →
(¬ ∃ c6 : ↑L3 → Fin 6, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B) →
(∃ c3 : ↑L3 → Fin 7,
  let sz (c : Fin 7) := #(univ.filter fun B : ↑L3 => c3 B = c);
  let wc (c : Fin 7) := #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c).biUnion id);
  (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
  (∀ c₁ c₂, c₁ ≠ c₂ → ∀ A : ↑L3, c3 A = c₁ → wc c₁ ≤ wc c₂ + #A.1 - 1 → ∃ B : ↑L3, c3 B = c₂ ∧ (A.1 ∩ B.1).Nonempty) ∧
  (∃! c, sz c = 4) ∧ (∃ c, sz c = 4 ∧ wc c = 13)) → False

def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
#L3 ≤ 12 →
(∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ #b₁ = 4 ∧ #b₂ = 4 ∧ ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
(∀ v : Fin 13, #(L3.filter fun b => v ∈ b) ≤ 5) →
(¬ ∃ c6 : ↑L3 → Fin 6, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B) →
(∃ c3 : ↑L3 → Fin 7,
  let sz (c : Fin 7) := #(univ.filter fun B : ↑L3 => c3 B = c);
  let wc (c : Fin 7) := #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c).biUnion id);
  (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
  (∀ c₁ c₂, c₁ ≠ c₂ → ∀ A : ↑L3, c3 A = c₁ → wc c₁ ≤ wc c₂ + #A.1 - 1 → ∃ B : ↑L3, c3 B = c₂ ∧ (A.1 ∩ B.1).Nonempty) ∧
  (∃! c, sz c = 4) ∧ (∀ c, sz c = 4 → wc c = 12)) → False

def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
#L3 = 13 →
(∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ #b₁ = 4 ∧ #b₂ = 4 ∧ ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
(∀ v : Fin 13, #(L3.filter fun b => v ∈ b) ≤ 5) →
(¬ ∃ c6 : ↑L3 → Fin 6, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B) →
(∃ c3 : ↑L3 → Fin 7,
  let sz (c : Fin 7) := #(univ.filter fun B : ↑L3 => c3 B = c);
  let wc (c : Fin 7) := #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c).biUnion id);
  (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
  (∀ c₁ c₂, c₁ ≠ c₂ → ∀ A : ↑L3, c3 A = c₁ → wc c₁ ≤ wc c₂ + #A.1 - 1 → ∃ B : ↑L3, c3 B = c₂ ∧ (A.1 ∩ B.1).Nonempty) ∧
  (∃! c, sz c = 4) ∧ (∀ c, sz c = 4 → wc c = 12)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 L L3 hsize hlin hcov hMcore _hge9 hle13 _hW12 hex4 hle5 hno6 ⟨c3, hc3, hwsq, ⟨c0, hc0⟩⟩
  by_cases htwo : ∃ c₁ c₂ : Fin 7, c₁ ≠ c₂ ∧ #(univ.filter fun B : ↑L3 => c3 B = c₁) = 4 ∧ #(univ.filter fun B : ↑L3 => c3 B = c₂) = 4
  · exact h1 L hsize hlin hcov hMcore hle13 hex4 hle5 hno6 ⟨c3, hc3, hwsq, htwo⟩
  · push Not at htwo
    have huniq : ∃! c : Fin 7, #(univ.filter fun B : ↑L3 => c3 B = c) = 4 :=
      ⟨c0, hc0, fun c hc => by by_contra hne; exact htwo c c0 hne hc hc0⟩
    by_cases hw13 : #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c0).biUnion id) = 13
    · exact h2 L hsize hlin hcov hMcore hle13 hex4 hle5 hno6 ⟨c3, hc3, hwsq, huniq, ⟨c0, hc0, hw13⟩⟩
    · have hw12 : ∀ c : Fin 7, #(univ.filter fun B : ↑L3 => c3 B = c) = 4 → #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c).biUnion id) = 12 := by
        intro c hc
        have heq : c = c0 := huniq.unique hc hc0
        subst heq
        have hle13w : #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c).biUnion id) ≤ 13 :=
          (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
        have hge12w : 12 ≤ #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c).biUnion id) := by
          have hdj : ((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c) : Set (Finset (Fin 13))).PairwiseDisjoint id := by
            intro a ha b hb hab
            obtain ⟨haL3, hca⟩ := (mem_filter.mp ha).2
            obtain ⟨hbL3, hcb⟩ := (mem_filter.mp hb).2
            exact disjoint_left.mpr fun v hva hvb =>
              hc3 ⟨a, haL3⟩ ⟨b, hbL3⟩ (fun h => hab (congrArg Subtype.val h)) ⟨v, mem_inter.mpr ⟨hva, hvb⟩⟩ (hca.trans hcb.symm)
          rw [card_biUnion (fun a ha b hb hab => hdj ha hb hab)]
          have hcard : #(L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c) = 4 := by
            rw [← hc]
            refine card_bij (fun b hb => ⟨b, (mem_filter.mp hb).1⟩) (fun b hb => ?_) (fun _ _ _ _ h => congrArg Subtype.val h) (fun X hX => ?_)
            · obtain ⟨hbL3, hcb⟩ := (mem_filter.mp hb).2; exact mem_filter.mpr ⟨mem_univ _, hcb⟩
            · exact ⟨X.1, mem_filter.mpr ⟨X.2, X.2, (mem_filter.mp hX).2⟩, rfl⟩
          calc 12 = ∑ _b ∈ L3.filter (fun b => ∃ hb, c3 ⟨b, hb⟩ = c), 3 := by rw [sum_const, smul_eq_mul, hcard]
            _ ≤ ∑ b ∈ L3.filter (fun b => ∃ hb, c3 ⟨b, hb⟩ = c), #b := sum_le_sum fun b hb => (mem_filter.mp (mem_filter.mp hb).1).2
        omega
      by_cases h12 : #L3 ≤ 12
      · exact h3 L hsize hlin hcov hMcore h12 hex4 hle5 hno6 ⟨c3, hc3, hwsq, huniq, hw12⟩
      · exact h4 L hsize hlin hcov hMcore (by dsimp only [L3] at h12 hle13 ⊢; omega) hex4 hle5 hno6 ⟨c3, hc3, hwsq, huniq, hw12⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1

end
