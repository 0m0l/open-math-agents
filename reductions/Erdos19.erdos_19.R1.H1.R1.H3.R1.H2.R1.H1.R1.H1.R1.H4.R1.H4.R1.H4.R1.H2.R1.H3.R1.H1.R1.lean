import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H1.R1` (`n = 13`, `n_4 = 2`, `Δ_{L_3} = 6`)

Splits the `Δ_{L_3} = 6` leaf `P.H4.R1.H2.R1.H3.R1.H1` (`n = 13`, `n_4 = 2`, `9 ≤ |L_3| ≤ 13`, `hMcore`)
at a degree-6 star center `v0` into four disjoint sub-leaves:
- `H1`: `|L_3| ≤ 12`, not `(|L_3| = 12 ∧ C2)`, and not `C3` (6-coloring + `k = 6, m = 6` precover);
- `H2`: `12 ≤ |L_3| ≤ 13` and `C2` (some star triple at `v0` meets every block of `T`);
- `H3`: `|L_3| ≤ 12` and `C3` (Pasch: 3 star triples at `v0` all met by at least 4 blocks of `T`);
- `H4`: `|L_3| = 13` and not `C2` (`OptA`: 7 off-star blocks, no common star triple).
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1

open Finset
open scoped Classical

/-- `H1`: `n = 13`, `n_4 = 2`, `Δ = 6` at `v0`, `9 ≤ |L_3| ≤ 12`, `¬(|L_3| = 12 ∧ C2)`, `¬C3`. -/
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
  9 ≤ L3.card → L3.card ≤ 12 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ b₁.card = 4 ∧ b₂.card = 4 ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∀ (v0 : Fin 13), (L3.filter fun b => v0 ∈ b).card = 6 →
  (L3.card = 12 → ¬ ∃ s ∈ L3, v0 ∈ s ∧ ∀ t ∈ L3, v0 ∉ t → (s ∩ t).Nonempty) →
  (¬ ∃ S3 ⊆ L3.filter (fun s => v0 ∈ s), S3.card = 3 ∧
      4 ≤ (L3.filter fun t => v0 ∉ t ∧ ∀ s ∈ S3, (s ∩ t).Nonempty).card) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- `H2`: `n = 13`, `n_4 = 2`, `Δ = 6` at `v0`, `12 ≤ |L_3| ≤ 13`, `C2`. -/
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
  12 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ b₁.card = 4 ∧ b₂.card = 4 ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∀ (v0 : Fin 13), (L3.filter fun b => v0 ∈ b).card = 6 →
  (∃ s ∈ L3, v0 ∈ s ∧ ∀ t ∈ L3, v0 ∉ t → (s ∩ t).Nonempty) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- `H3`: `n = 13`, `n_4 = 2`, `Δ = 6` at `v0`, `9 ≤ |L_3| ≤ 12`, `C3` (Pasch). -/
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
  9 ≤ L3.card → L3.card ≤ 12 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ b₁.card = 4 ∧ b₂.card = 4 ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∀ (v0 : Fin 13), (L3.filter fun b => v0 ∈ b).card = 6 →
  (∃ S3 ⊆ L3.filter (fun s => v0 ∈ s), S3.card = 3 ∧
      4 ≤ (L3.filter fun t => v0 ∉ t ∧ ∀ s ∈ S3, (s ∩ t).Nonempty).card) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- `H4`: `n = 13`, `n_4 = 2`, `Δ = 6` at `v0`, `|L_3| = 13`, `¬C2` (`OptA`). -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))),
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
  L3.card = 13 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ b₁.card = 4 ∧ b₂.card = 4 ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∀ (v0 : Fin 13), (L3.filter fun b => v0 ∈ b).card = 6 →
  (¬ ∃ s ∈ L3, v0 ∈ s ∧ ∀ t ∈ L3, v0 ∉ t → (s ∩ t).Nonempty) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 L L3 hsize hlin hcov hMcore hge9 hle13 hLlo hLhi hW12 hex4 ⟨v0, hv0⟩
  by_cases h13 : L3.card = 13
  · by_cases hC2 : ∃ s ∈ L3, v0 ∈ s ∧ ∀ t ∈ L3, v0 ∉ t → (s ∩ t).Nonempty
    · have h12 : 12 ≤ L3.card := by omega
      exact h2 L hsize hlin hcov hMcore h12 hle13 hLlo hLhi hW12 hex4 v0 hv0 hC2
    · exact h4 L hsize hlin hcov hMcore h13 hLlo hLhi hW12 hex4 v0 hv0 hC2
  · have hle12 : L3.card ≤ 12 := by omega
    by_cases hC3 : ∃ S3 ⊆ L3.filter (fun s => v0 ∈ s), S3.card = 3 ∧
        4 ≤ (L3.filter fun t => v0 ∉ t ∧ ∀ s ∈ S3, (s ∩ t).Nonempty).card
    · exact h3 L hsize hlin hcov hMcore hge9 hle12 hLlo hLhi hW12 hex4 v0 hv0 hC3
    · by_cases hC2_12 : L3.card = 12 ∧ ∃ s ∈ L3, v0 ∈ s ∧ ∀ t ∈ L3, v0 ∉ t → (s ∩ t).Nonempty
      · have h12 : 12 ≤ L3.card := by omega
        exact h2 L hsize hlin hcov hMcore h12 hle13 hLlo hLhi hW12 hex4 v0 hv0 hC2_12.2
      · exact h1 L hsize hlin hcov hMcore hge9 hle12 hLlo hLhi hW12 hex4 v0 hv0
          (fun h12 hC2 => hC2_12 ⟨h12, hC2⟩) hC3

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
