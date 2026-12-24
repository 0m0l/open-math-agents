import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib

/-! Split of the slice with innermost unequal reflection pair 107 by the colours of a few cells. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1

/-- The slice p = 107 with cell 117 blue, cell 119 blue, cell 115 blue, cell 109 blue, cell 135 blue, cell 103 red. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 107 ≤ p → p ≤ 107 → c 117 = 1 → c 119 = 1 → c 115 = 1 → c 109 = 1 → c 135 = 1 → c 103 = 0 →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 107 with cell 117 blue, cell 119 blue, cell 115 blue, cell 109 blue, cell 135 blue, cell 103 blue, cell 139 red. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 107 ≤ p → p ≤ 107 → c 117 = 1 → c 119 = 1 → c 115 = 1 → c 109 = 1 → c 135 = 1 → c 103 = 1 → c 139 = 0 →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 107 with cell 117 blue, cell 119 blue, cell 115 blue, cell 109 blue, cell 135 blue, cell 103 blue, cell 139 blue, cell 145 red. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 107 ≤ p → p ≤ 107 → c 117 = 1 → c 119 = 1 → c 115 = 1 → c 109 = 1 → c 135 = 1 → c 103 = 1 → c 139 = 1 → c 145 = 0 →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 107 with cell 117 blue, cell 119 blue, cell 115 blue, cell 109 blue, cell 135 blue, cell 103 blue, cell 139 blue, cell 145 blue. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 107 ≤ p → p ≤ 107 → c 117 = 1 → c 119 = 1 → c 115 = 1 → c 109 = 1 → c 135 = 1 → c 103 = 1 → c 139 = 1 → c 145 = 1 →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H4 := by
  intro k1 k2 k3 k4 c p hlo hhi w0 w1 w2 w3 w4 q1 q2 q3 q4 q5
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  rcases two (c 103) with w5 | w5
  · exact k1 c p hlo hhi w0 w1 w2 w3 w4 w5 q1 q2 q3 q4 q5
  · rcases two (c 139) with w6 | w6
    · exact k2 c p hlo hhi w0 w1 w2 w3 w4 w5 w6 q1 q2 q3 q4 q5
    · rcases two (c 145) with w7 | w7
      · exact k3 c p hlo hhi w0 w1 w2 w3 w4 w5 w6 w7 q1 q2 q3 q4 q5
      · exact k4 c p hlo hhi w0 w1 w2 w3 w4 w5 w6 w7 q1 q2 q3 q4 q5

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1
