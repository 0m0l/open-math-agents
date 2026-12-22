import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H3.R1` (`n = 13`, `1x6 + 4-hit / only 3s`)

Splits the `n = 13` unique-6-block residual leaf (`1x6 + <= 4`, every 4-block hitting the 6-block,
`4 <= |L_3| <= 13`) into two clean finite sub-leaves so each SupportCertW13 proof fits comfortably
under the `480 KiB` file limit:
- `H1`: exists a 4-block (necessarily hitting the unique 6-block);
- `H2`: no 4-blocks (unique 6-block plus only 3-blocks and 2-edges).
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1

open scoped Classical

/-- H1: `n = 13`, unique 6-block, all other blocks `<= 4`, every 4-block hitting the 6-block, and at least one 4-block. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  4 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, b₁.card = 6 ∧ (∀ b₂ ∈ L, b₂ ≠ b₁ → b₂.card ≤ 4) ∧
    (∀ b₂ ∈ L, b₂.card = 4 → (b₁ ∩ b₂).Nonempty) ∧
    ∃ b₂ ∈ L, b₂.card = 4) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `n = 13`, unique 6-block, all other blocks of size `<= 3`. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  4 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, b₁.card = 6 ∧ ∀ b₂ ∈ L, b₂ ≠ b₁ → b₂.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 L L3 hsize hlin hcov _ hge4 hle13 hLlo hLhi _ h6
  obtain ⟨b₁, hb₁L, hb₁6, hall4, hall4h⟩ := h6
  by_cases hex4 : ∃ b₂ ∈ L, b₂.card = 4
  · exact h1 L hsize hlin hcov hge4 hle13 hLlo hLhi ⟨b₁, hb₁L, hb₁6, hall4, hall4h, hex4⟩
  · have hall3 : ∀ b₂ ∈ L, b₂ ≠ b₁ → b₂.card ≤ 3 := by
      intro b₂ hb₂L hne
      have h4 := hall4 b₂ hb₂L hne
      by_contra hgt
      exact hex4 ⟨b₂, hb₂L, by omega⟩
    exact h2 L hsize hlin hcov hge4 hle13 hLlo hLhi ⟨b₁, hb₁L, hb₁6, hall3⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
