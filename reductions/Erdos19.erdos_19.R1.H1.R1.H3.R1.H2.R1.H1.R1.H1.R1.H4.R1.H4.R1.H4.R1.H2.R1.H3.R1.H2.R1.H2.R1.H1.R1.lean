import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1` (`n = 13`, `n_4 = 2`, `Δ_{L_3} = 5`, `χ(L_3) = 7`)

Splits `H1` (`n = 13`, `n_4 = 2`, `Δ_{L_3} = 5`, `9 ≤ |L_3| ≤ 13`, `12 ≤ |W|`, `hMcore`, no 6-coloring,
admits a 7-coloring) by existence of a `7`-clique `K_7 ⊆ L_3`:
- `H1`: `∃ K7 ⊆ L3, K7.card = 7 ∧ ∀ a ∈ K7, ∀ b ∈ K7, a ≠ b → (a ∩ b).Nonempty` (Fano `K_7` subsystem);
- `H2`: `¬ ∃ K7 ⊆ L3, K7.card = 7 ∧ ∀ a ∈ K7, ∀ b ∈ K7, a ≠ b → (a ∩ b).Nonempty` (`K_7`-free).
-/

section

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1

/-- `H1`: `n = 13`, `n_4 = 2`, `Δ_{L_3} = 5`, `χ(L_3) = 7`, with a `7`-clique `K_7 ⊆ L_3`. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  9 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ b₁.card = 4 ∧ b₂.card = 4 ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  (∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 5) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5) →
  (¬ ∃ c3 : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  (∃ c3 : ↑L3 → Fin 7, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  (∃ K7 ⊆ L3, K7.card = 7 ∧ ∀ a ∈ K7, ∀ b ∈ K7, a ≠ b → (a ∩ b).Nonempty) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- `H2`: `n = 13`, `n_4 = 2`, `Δ_{L_3} = 5`, `χ(L_3) = 7`, `K_7`-free. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  9 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ b₁.card = 4 ∧ b₂.card = 4 ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  (∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 5) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5) →
  (¬ ∃ c3 : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  (∃ c3 : ↑L3 → Fin 7, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  (¬ ∃ K7 ⊆ L3, K7.card = 7 ∧ ∀ a ∈ K7, ∀ b ∈ K7, a ≠ b → (a ∩ b).Nonempty) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 L L3 hsize hlin hcov hMcore hge9 hle13 hLlo hLhi hW12 hex4 hex5 hle5 hno6 hc7
  by_cases hK7 : ∃ K7 ⊆ L3, K7.card = 7 ∧ ∀ a ∈ K7, ∀ b ∈ K7, a ≠ b → (a ∩ b).Nonempty
  · exact h1 L hsize hlin hcov hMcore hge9 hle13 hLlo hLhi hW12 hex4 hex5 hle5 hno6 hc7 hK7
  · exact h2 L hsize hlin hcov hMcore hge9 hle13 hLlo hLhi hW12 hex4 hex5 hle5 hno6 hc7 hK7

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1

end
