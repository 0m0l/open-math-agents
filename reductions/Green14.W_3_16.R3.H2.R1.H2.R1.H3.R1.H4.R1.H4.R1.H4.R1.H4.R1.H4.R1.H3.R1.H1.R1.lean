import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-! Split of the slice with innermost unequal reflection pair 108 by the colours of a few cells. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1

/-- The slice p = 108 with cell 116 red. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 108 ≤ p → p ≤ 108 → c 116 = 0 →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 108 with cell 116 blue, cell 118 red. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 108 ≤ p → p ≤ 108 → c 116 = 1 → c 118 = 0 →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 108 with cell 116 blue, cell 118 blue, cell 114 red. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 108 ≤ p → p ≤ 108 → c 116 = 1 → c 118 = 1 → c 114 = 0 →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 108 with cell 116 blue, cell 118 blue, cell 114 blue. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 108 ≤ p → p ≤ 108 → c 116 = 1 → c 118 = 1 → c 114 = 1 →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro k1 k2 k3 k4 c p hlo hhi q1 q2 q3 q4 q5
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  rcases two (c 116) with w0 | w0
  · exact k1 c p hlo hhi w0 q1 q2 q3 q4 q5
  · rcases two (c 118) with w1 | w1
    · exact k2 c p hlo hhi w0 w1 q1 q2 q3 q4 q5
    · rcases two (c 114) with w2 | w2
      · exact k3 c p hlo hhi w0 w1 w2 q1 q2 q3 q4 q5
      · exact k4 c p hlo hhi w0 w1 w2 q1 q2 q3 q4 q5

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1
