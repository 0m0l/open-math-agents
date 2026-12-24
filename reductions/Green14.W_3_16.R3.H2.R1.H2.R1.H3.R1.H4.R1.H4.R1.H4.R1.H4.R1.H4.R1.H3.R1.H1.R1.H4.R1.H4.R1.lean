import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1
import Mathlib

/-! Split of the slice with innermost unequal reflection pair 108 by the colours of a few cells. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1

/-- The slice p = 108 with cell 116 blue, cell 118 blue, cell 114 blue, cell 110 blue, cell 132 blue, cell 136 blue, cell 140 red. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 108 ≤ p → p ≤ 108 → c 116 = 1 → c 118 = 1 → c 114 = 1 → c 110 = 1 → c 132 = 1 → c 136 = 1 → c 140 = 0 →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 108 with cell 116 blue, cell 118 blue, cell 114 blue, cell 110 blue, cell 132 blue, cell 136 blue, cell 140 blue, cell 104 red. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 108 ≤ p → p ≤ 108 → c 116 = 1 → c 118 = 1 → c 114 = 1 → c 110 = 1 → c 132 = 1 → c 136 = 1 → c 140 = 1 → c 104 = 0 →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 108 with cell 116 blue, cell 118 blue, cell 114 blue, cell 110 blue, cell 132 blue, cell 136 blue, cell 140 blue, cell 104 blue, cell 146 red. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 108 ≤ p → p ≤ 108 → c 116 = 1 → c 118 = 1 → c 114 = 1 → c 110 = 1 → c 132 = 1 → c 136 = 1 → c 140 = 1 → c 104 = 1 → c 146 = 0 →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 108 with cell 116 blue, cell 118 blue, cell 114 blue, cell 110 blue, cell 132 blue, cell 136 blue, cell 140 blue, cell 104 blue, cell 146 blue. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 108 ≤ p → p ≤ 108 → c 116 = 1 → c 118 = 1 → c 114 = 1 → c 110 = 1 → c 132 = 1 → c 136 = 1 → c 140 = 1 → c 104 = 1 → c 146 = 1 →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1.H4 := by
  intro k1 k2 k3 k4 c p hlo hhi w0 w1 w2 w3 w4 w5 q1 q2 q3 q4 q5
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  rcases two (c 140) with w6 | w6
  · exact k1 c p hlo hhi w0 w1 w2 w3 w4 w5 w6 q1 q2 q3 q4 q5
  · rcases two (c 104) with w7 | w7
    · exact k2 c p hlo hhi w0 w1 w2 w3 w4 w5 w6 w7 q1 q2 q3 q4 q5
    · rcases two (c 146) with w8 | w8
      · exact k3 c p hlo hhi w0 w1 w2 w3 w4 w5 w6 w7 w8 q1 q2 q3 q4 q5
      · exact k4 c p hlo hhi w0 w1 w2 w3 w4 w5 w6 w7 w8 q1 q2 q3 q4 q5

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1
