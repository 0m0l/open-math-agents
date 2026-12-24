import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H3.R1` (`n = 13`, `n_4 = 2`, `Δ_{L_3} = 4`)

Splits `H3` (`n = 13`, `n_4 = 2`, `Δ_{L_3} = 4`, `9 ≤ |L_3| ≤ 13`, `12 ≤ |W|`, `hMcore`)
by chromatic number of `L_3`:
- `H1`: `L_3` admits a proper 6-coloring (`c3 : ↑L3 → Fin 6`);
- `H2`: `L_3` admits no proper 6-coloring, and admits a proper 7-coloring (`c3 : ↑L3 → Fin 7`);
- `H3`: `L_3` admits no proper 7-coloring.
-/

section

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1

/-- `H1`: `n = 13`, `n_4 = 2`, `Δ_{L_3} = 4`, `9 ≤ |L_3| ≤ 13`, admits a proper 6-coloring. -/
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
  (∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 4) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4) →
  (∃ c3 : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- `H2`: `n = 13`, `n_4 = 2`, `Δ_{L_3} = 4`, `9 ≤ |L_3| ≤ 13`, no 6-coloring, admits a proper 7-coloring. -/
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
  (∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 4) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4) →
  (¬ ∃ c3 : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  (∃ c3 : ↑L3 → Fin 7, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- `H3`: `n = 13`, `n_4 = 2`, `Δ_{L_3} = 4`, `9 ≤ |L_3| ≤ 13`, no proper 7-coloring. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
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
  (∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 4) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4) →
  (¬ ∃ c3 : ↑L3 → Fin 7, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 L L3 hsize hlin hcov hMcore hge9 hle13 hLlo hLhi hW12 hex4 hex4d hle4d
  by_cases hc6 : ∃ c3 : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B
  · exact h1 L hsize hlin hcov hMcore hge9 hle13 hLlo hLhi hW12 hex4 hex4d hle4d hc6
  · by_cases hc7 : ∃ c3 : ↑L3 → Fin 7, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B
    · exact h2 L hsize hlin hcov hMcore hge9 hle13 hLlo hLhi hW12 hex4 hex4d hle4d hc6 hc7
    · exact h3 L hsize hlin hcov hMcore hge9 hle13 hLlo hLhi hW12 hex4 hex4d hle4d hc7

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1

end
