import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1` (`n = 13`, `max|b| <= 5`)

Splits the `n = 13`, `max|b| <= 5` leaf into four clean sub-leaves by 5-block and disjoint-4-block profile:
- `H1`: exists a pair of disjoint 5-blocks (`2x5 disj`);
- `H2`: at least two 5-blocks, every pair of 5-blocks intersecting (`2x5 hit`);
- `H3`: unique 5-block plus a disjoint 4-block (`1x5 + 4-disj`);
- `H4`: residual (`1x5` with every 4-block hitting the 5-block, or `max|b| <= 4`).
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1

open scoped Classical

/-- H1: `n = 13`, `max|b| <= 5`, `4 <= |L_3| <= 13`, with two disjoint 5-blocks. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  4 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∀ b ∈ L, b.card ≤ 5) →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁.card = 5 ∧ b₂.card = 5 ∧ Disjoint b₁ b₂) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `n = 13`, `max|b| <= 5`, `4 <= |L_3| <= 13`, with at least two 5-blocks and every two 5-blocks intersecting. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  4 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∀ b ∈ L, b.card ≤ 5) →
  (∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁.card = 5 → b₂.card = 5 → (b₁ ∩ b₂).Nonempty) →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ b₁.card = 5 ∧ b₂.card = 5) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3: `n = 13`, `max|b| <= 5`, `4 <= |L_3| <= 13`, unique 5-block plus a disjoint 4-block. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  4 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, b₁.card = 5 ∧ (∀ b₂ ∈ L, b₂ ≠ b₁ → b₂.card ≤ 4) ∧
    ∃ b₂ ∈ L, b₂.card = 4 ∧ Disjoint b₁ b₂) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H4: `n = 13` residual (`1x5` with every 4-block hitting the 5-block, or `max|b| <= 4`). -/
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
  4 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 5) →
  (∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁.card = 5 → b₂.card = 5 → b₁ = b₂) →
  (∀ b₁ ∈ L, b₁.card = 5 → ∀ b₂ ∈ L, b₂.card = 4 → (b₁ ∩ b₂).Nonempty) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 L L3 hsize hlin hcov hMcore hge4 hle13 hLlo hLhi hW12 hb5 _ _ _
  by_cases h2d : ∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁.card = 5 ∧ b₂.card = 5 ∧ Disjoint b₁ b₂
  · exact h1 L hsize hlin hcov hge4 hle13 hLlo hLhi hb5 h2d
  · have hall5hit : ∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁.card = 5 → b₂.card = 5 → (b₁ ∩ b₂).Nonempty := by
      intro b₁ hb₁ b₂ hb₂ hc1 hc2
      rw [← Finset.not_disjoint_iff_nonempty_inter]
      intro hd; exact h2d ⟨b₁, hb₁, b₂, hb₂, hc1, hc2, hd⟩
    by_cases h25 : ∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ b₁.card = 5 ∧ b₂.card = 5
    · exact h2 L hsize hlin hcov hge4 hle13 hLlo hLhi hb5 hall5hit h25
    · have huniq5 : ∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁.card = 5 → b₂.card = 5 → b₁ = b₂ := by
        intro b₁ hb₁ b₂ hb₂ hc1 hc2
        by_contra hne; exact h25 ⟨b₁, hb₁, b₂, hb₂, hne, hc1, hc2⟩
      by_cases h15d4 : ∃ b₁ ∈ L, b₁.card = 5 ∧ ∃ b₂ ∈ L, b₂.card = 4 ∧ Disjoint b₁ b₂
      · obtain ⟨b₁, hb₁L, hb₁5, b₂, hb₂L, hb₂4, hdisj⟩ := h15d4
        have hall4 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 4 := by
          intro b hbL hne
          have h5 := hb5 b hbL
          by_contra hgt; exact hne (huniq5 b hbL b₁ hb₁L (by omega) hb₁5)
        exact h3 L hsize hlin hcov hge4 hle13 hLlo hLhi ⟨b₁, hb₁L, hb₁5, hall4, b₂, hb₂L, hb₂4, hdisj⟩
      · have h15h4 : ∀ b₁ ∈ L, b₁.card = 5 → ∀ b₂ ∈ L, b₂.card = 4 → (b₁ ∩ b₂).Nonempty := by
          intro b₁ hb₁ hc1 b₂ hb₂ hc2
          rw [← Finset.not_disjoint_iff_nonempty_inter]
          intro hd; exact h15d4 ⟨b₁, hb₁, hc1, b₂, hb₂, hc2, hd⟩
        exact h4 L hsize hlin hcov hMcore hge4 hle13 hLlo hLhi hW12 hb5 huniq5 h15h4

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
