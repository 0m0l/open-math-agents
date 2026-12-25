import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1
import Mathlib

/-! Balanced 4-way case split on outer symmetric cells 85, 79, 77 for x = 88. -/
-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1

/-- x = 88 with c 85 = 0. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ x y : ℕ, 88 ≤ x → x ≤ 88 → x < y → y ≤ 119 →
    c x = 0 → c (239 - x) = 1 → c (239 - y) ≠ c y →
    (∀ z : ℕ, 1 ≤ z → z < x → c (239 - z) = c z) →
    c 86 = 1 ∧ c 82 = 1 ∧ c 80 = 1 →
    c 83 = 1 ∧ c 81 = 1 ∧ c 87 = 1 →
    c 85 = 0 →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- x = 88 with c 85 = 1 and c 79 = 0. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ x y : ℕ, 88 ≤ x → x ≤ 88 → x < y → y ≤ 119 →
    c x = 0 → c (239 - x) = 1 → c (239 - y) ≠ c y →
    (∀ z : ℕ, 1 ≤ z → z < x → c (239 - z) = c z) →
    c 86 = 1 ∧ c 82 = 1 ∧ c 80 = 1 →
    c 83 = 1 ∧ c 81 = 1 ∧ c 87 = 1 →
    c 85 = 1 ∧ c 79 = 0 →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- x = 88 with c 85 = 1, c 79 = 1, and c 77 = 0. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ x y : ℕ, 88 ≤ x → x ≤ 88 → x < y → y ≤ 119 →
    c x = 0 → c (239 - x) = 1 → c (239 - y) ≠ c y →
    (∀ z : ℕ, 1 ≤ z → z < x → c (239 - z) = c z) →
    c 86 = 1 ∧ c 82 = 1 ∧ c 80 = 1 →
    c 83 = 1 ∧ c 81 = 1 ∧ c 87 = 1 →
    c 85 = 1 ∧ c 79 = 1 ∧ c 77 = 0 →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- x = 88 with c 85 = 1, c 79 = 1, and c 77 = 1. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ x y : ℕ, 88 ≤ x → x ≤ 88 → x < y → y ≤ 119 →
    c x = 0 → c (239 - x) = 1 → c (239 - y) ≠ c y →
    (∀ z : ℕ, 1 ≤ z → z < x → c (239 - z) = c z) →
    c 86 = 1 ∧ c 82 = 1 ∧ c 80 = 1 →
    c 83 = 1 ∧ c 81 = 1 ∧ c 87 = 1 →
    c 85 = 1 ∧ c 79 = 1 ∧ c 77 = 1 →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1.H4 := by
  intro k1 k2 k3 k4 c x y hlo hhi hlt hy q1 q2 q3 q4 hp1 hp2 q5 q6
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  rcases two (c 85) with h1 | h1
  · exact k1 c x y hlo hhi hlt hy q1 q2 q3 q4 hp1 hp2 h1 q5 q6
  · rcases two (c 79) with h2 | h2
    · exact k2 c x y hlo hhi hlt hy q1 q2 q3 q4 hp1 hp2 ⟨h1, h2⟩ q5 q6
    · rcases two (c 77) with h3 | h3
      · exact k3 c x y hlo hhi hlt hy q1 q2 q3 q4 hp1 hp2 ⟨h1, h2, h3⟩ q5 q6
      · exact k4 c x y hlo hhi hlt hy q1 q2 q3 q4 hp1 hp2 ⟨h1, h2, h3⟩ q5 q6

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1
