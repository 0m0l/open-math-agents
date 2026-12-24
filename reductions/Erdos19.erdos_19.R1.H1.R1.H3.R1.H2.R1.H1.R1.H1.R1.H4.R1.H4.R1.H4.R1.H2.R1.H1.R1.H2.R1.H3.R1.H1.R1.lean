import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-!
# Pure Split of `BASE.H2.R1.H3.R1.H1` (`Δ_3 = 5`, `|L_3| = 12`, `¬ K_7 ∧ ¬ 3STAR`)

Splits `BASE.H2.R1.H3.R1.H1` into three clean leaves:
- `H1`: `L_3` admits a balanced star-5 6-coloring (`|S c| ≤ 6` for all `c : Fin 6`),
- `H2`: `L_3` admits a non-recolorable `(3,2,2,2,2,1)` star-5 6-coloring,
- `H3`: neither coloring exists.
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1

open Finset

/-- H1: `Δ_3 = 5`, `|L_3| = 12`, `¬ K_7 ∧ ¬ 3STAR`, balanced star-5 6-coloring (`|S c| ≤ 6`). -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∀ b ∈ L, b.card ≤ 3) →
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
  L3.card = 12 →
  (∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 5) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5) →
  (∀ K7 ⊆ L3, K7.card = 7 → ¬ ∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty) →
  (∀ s0 ∈ L3, ∃ t ∈ L3, Disjoint t s0) →
  (∃ (v0 : Fin 13) (c3 : ↑L3 → Fin 6) (S : Fin 6 → Finset (Fin 13)),
    (L3.filter fun b => v0 ∈ b).card = 5 ∧
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ A : ↑L3, A.1 ⊆ S (c3 A)) ∧ v0 ∉ S 5 ∧ ∀ c : Fin 6, (S c).card ≤ 6) →
  False

/-- H2: `Δ_3 = 5`, `|L_3| = 12`, `¬ K_7 ∧ ¬ 3STAR`, non-recolorable `(3,2,2,2,2,1)` 6-coloring. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∀ b ∈ L, b.card ≤ 3) →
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
  L3.card = 12 →
  (∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 5) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5) →
  (∀ K7 ⊆ L3, K7.card = 7 → ¬ ∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty) →
  (∀ s0 ∈ L3, ∃ t ∈ L3, Disjoint t s0) →
  (∃ (v0 : Fin 13) (c3 : ↑L3 → Fin 6) (S : Fin 6 → Finset (Fin 13)) (c0 : Fin 5),
    (L3.filter fun b => v0 ∈ b).card = 5 ∧
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ A : ↑L3, A.1 ⊆ S (c3 A)) ∧ (∀ c, ∀ v ∈ S c, ∃ A, c3 A = c ∧ v ∈ A.1) ∧
    v0 ∉ S 5 ∧ (S ⟨c0.1, by omega⟩).card = 9 ∧ (S 5).card = 3 ∧
    (∀ c : Fin 5, c ≠ c0 → (S ⟨c.1, by omega⟩).card ≤ 6) ∧
    ∀ A : ↑L3, c3 A = ⟨c0.1, by omega⟩ → v0 ∉ A.1 → (A.1 ∩ S 5).Nonempty) →
  False

/-- H3: `Δ_3 = 5`, `|L_3| = 12`, `¬ K_7 ∧ ¬ 3STAR`, neither balanced nor non-recolorable `(3,2,2,2,2,1)` 6-coloring. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∀ b ∈ L, b.card ≤ 3) →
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
  L3.card = 12 →
  (∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 5) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5) →
  (∀ K7 ⊆ L3, K7.card = 7 → ¬ ∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty) →
  (∀ s0 ∈ L3, ∃ t ∈ L3, Disjoint t s0) →
  ¬ (∃ (v0 : Fin 13) (c3 : ↑L3 → Fin 6) (S : Fin 6 → Finset (Fin 13)),
    (L3.filter fun b => v0 ∈ b).card = 5 ∧
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ A : ↑L3, A.1 ⊆ S (c3 A)) ∧ v0 ∉ S 5 ∧ ∀ c : Fin 6, (S c).card ≤ 6) →
  ¬ (∃ (v0 : Fin 13) (c3 : ↑L3 → Fin 6) (S : Fin 6 → Finset (Fin 13)) (c0 : Fin 5),
    (L3.filter fun b => v0 ∈ b).card = 5 ∧
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ A : ↑L3, A.1 ⊆ S (c3 A)) ∧ (∀ c, ∀ v ∈ S c, ∃ A, c3 A = c ∧ v ∈ A.1) ∧
    v0 ∉ S 5 ∧ (S ⟨c0.1, by omega⟩).card = 9 ∧ (S 5).card = 3 ∧
    (∀ c : Fin 5, c ≠ c0 → (S ⟨c.1, by omega⟩).card ≤ 6) ∧
    ∀ A : ↑L3, c3 A = ⟨c0.1, by omega⟩ → v0 ∉ A.1 → (A.1 ∩ S 5).Nonempty) →
  False

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3 L L3 hsize hlin hcov hb3 hMcore hL12 hv5 hd5 hnoK7 hno3s
  by_cases hb : ∃ (v0 : Fin 13) (c3 : ↑L3 → Fin 6) (S : Fin 6 → Finset (Fin 13)),
      (L3.filter fun b => v0 ∈ b).card = 5 ∧
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ A : ↑L3, A.1 ⊆ S (c3 A)) ∧ v0 ∉ S 5 ∧ ∀ c : Fin 6, (S c).card ≤ 6
  · exact h1 L hsize hlin hcov hb3 hMcore hL12 hv5 hd5 hnoK7 hno3s hb
  · by_cases h32 : ∃ (v0 : Fin 13) (c3 : ↑L3 → Fin 6) (S : Fin 6 → Finset (Fin 13)) (c0 : Fin 5),
        (L3.filter fun b => v0 ∈ b).card = 5 ∧
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ A : ↑L3, A.1 ⊆ S (c3 A)) ∧ (∀ c, ∀ v ∈ S c, ∃ A, c3 A = c ∧ v ∈ A.1) ∧
        v0 ∉ S 5 ∧ (S ⟨c0.1, by omega⟩).card = 9 ∧ (S 5).card = 3 ∧
        (∀ c : Fin 5, c ≠ c0 → (S ⟨c.1, by omega⟩).card ≤ 6) ∧
        ∀ A : ↑L3, c3 A = ⟨c0.1, by omega⟩ → v0 ∉ A.1 → (A.1 ∩ S 5).Nonempty
    · exact h2 L hsize hlin hcov hb3 hMcore hL12 hv5 hd5 hnoK7 hno3s h32
    · exact h3 L hsize hlin hcov hb3 hMcore hL12 hv5 hd5 hnoK7 hno3s hb h32

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
