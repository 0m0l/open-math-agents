import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1` (`n = 13`, `|W| >= 12`, `|L_3| <= 13`)

Splits the finite `n = 13` Conjecture 9.1 small-block residual leaf (`|W| in {12, 13}`, `max|b| <= 6`,
`|L_3| <= 13`, `33 <= |L| <= 54`) into four clean structural sub-leaves by block-size profile:
- `H1`: `max|b| = 6` with a second block of size `>= 5` (`2x6` or `1x6 + 5`);
- `H2`: `max|b| = 6`, all other blocks of size `<= 4`, with a disjoint 4-block (`1x6 + 4-disj`);
- `H3`: `max|b| = 6`, all other blocks of size `<= 4`, every 4-block meeting the unique 6-block (`1x6 + 4-hit` or `1x6 + only 3s`);
- `H4`: `max|b| <= 5` (which forces `4 <= |L_3| <= 13` via Half-Order Opt-MCVC).
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1

open scoped Classical

/-- H1: `n = 13`, `max|b| = 6` with a second large block of size `>= 5` (`2x6` or `1x6 + 5`). -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  4 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∀ b ∈ L, b.card ≤ 6) →
  (∃ b₁ ∈ L, b₁.card = 6 ∧ ∃ b₂ ∈ L, b₂ ≠ b₁ ∧ 5 ≤ b₂.card) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `n = 13`, unique 6-block, all other blocks of size `<= 4`, with a disjoint 4-block. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  4 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∀ b ∈ L, b.card ≤ 6) →
  (∃ b₁ ∈ L, b₁.card = 6 ∧ (∀ b₂ ∈ L, b₂ ≠ b₁ → b₂.card ≤ 4) ∧
    ∃ b₂ ∈ L, b₂.card = 4 ∧ Disjoint b₁ b₂) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3: `n = 13`, unique 6-block, all other blocks of size `<= 4`, every 4-block intersecting the 6-block. -/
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
  4 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card →
  (∃ b₁ ∈ L, b₁.card = 6 ∧ (∀ b₂ ∈ L, b₂ ≠ b₁ → b₂.card ≤ 4) ∧
    (∀ b₂ ∈ L, b₂.card = 4 → (b₁ ∩ b₂).Nonempty)) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H4: `n = 13`, `|W| >= 12`, `max|b| <= 5`, `4 <= |L_3| <= 13`, outside Half-Order Opt-MCVC,
Vizing `Delta(G_2)` tightening, Small-Overfull Absorption, and Peeled Match-Absorb-Fournier. -/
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
  (∃ b ∈ L3, 13 ≤ 2 * L3.card + b.card) →
  (∃ v, 13 ≤ L3.card + (L.filter fun a => a.card = 2 ∧ v ∈ a).card) →
  (∃ b ∈ L3, 13 < ((Finset.univ.filter fun v =>
      13 ≤ L3.card + (L.filter fun a => a.card = 2 ∧ v ∈ a).card) ∪ b).card + L3.card) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 L L3 hsize hlin hcov hMcore _ hsparse hLlo hLhi hW12 hb6 hnot_half hnot_viz hnot_ovf
  have hge4 : 4 ≤ L3.card := by
    obtain ⟨b, hbL3, hle⟩ := hnot_half
    have := hb6 b (Finset.mem_filter.mp hbL3).1
    omega
  by_cases hex6 : ∃ b₁ ∈ L, b₁.card = 6
  · obtain ⟨b₁, hb₁L, hb₁6⟩ := hex6
    by_cases hex5 : ∃ b₂ ∈ L, b₂ ≠ b₁ ∧ 5 ≤ b₂.card
    · exact h1 L hsize hlin hcov hge4 hsparse hLlo hLhi hb6 ⟨b₁, hb₁L, hb₁6, hex5⟩
    · have hall4 : ∀ b₂ ∈ L, b₂ ≠ b₁ → b₂.card ≤ 4 := by
        intro b₂ hb₂L hne; by_contra hgt; exact hex5 ⟨b₂, hb₂L, hne, by omega⟩
      by_cases hex4d : ∃ b₂ ∈ L, b₂.card = 4 ∧ Disjoint b₁ b₂
      · exact h2 L hsize hlin hcov hge4 hsparse hLlo hLhi hb6 ⟨b₁, hb₁L, hb₁6, hall4, hex4d⟩
      · have hall4h : ∀ b₂ ∈ L, b₂.card = 4 → (b₁ ∩ b₂).Nonempty := by
          intro b₂ hb₂L hb₂4
          rw [← Finset.not_disjoint_iff_nonempty_inter]
          intro hd; exact hex4d ⟨b₂, hb₂L, hb₂4, hd⟩
        exact h3 L hsize hlin hcov hMcore hge4 hsparse hLlo hLhi hW12 ⟨b₁, hb₁L, hb₁6, hall4, hall4h⟩
  · have hb5 : ∀ b ∈ L, b.card ≤ 5 := by
      intro b hbL
      have h6 := hb6 b hbL
      by_contra hgt
      exact hex6 ⟨b, hbL, by omega⟩
    exact h4 L hsize hlin hcov hMcore hge4 hsparse hLlo hLhi hW12 hb5 hnot_half hnot_viz hnot_ovf

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
