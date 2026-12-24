import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1
import Mathlib

/-! Split of the position of the first unequal reflection pair into 4 ranges. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1

/-- No avoiding colouring of {1,...,238} has at least two unequal reflection pairs, the first one
red at x and blue at 239 - x with x in [92, 92]. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ x y : ℕ, 92 ≤ x → x ≤ 92 → x < y → y ≤ 119 →
    c x = 0 → c (239 - x) = 1 → c (239 - y) ≠ c y →
    (∀ z : ℕ, 1 ≤ z → z < x → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- No avoiding colouring of {1,...,238} has at least two unequal reflection pairs, the first one
red at x and blue at 239 - x with x in [91, 91]. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ x y : ℕ, 91 ≤ x → x ≤ 91 → x < y → y ≤ 119 →
    c x = 0 → c (239 - x) = 1 → c (239 - y) ≠ c y →
    (∀ z : ℕ, 1 ≤ z → z < x → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- No avoiding colouring of {1,...,238} has at least two unequal reflection pairs, the first one
red at x and blue at 239 - x with x in [90, 90]. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ x y : ℕ, 90 ≤ x → x ≤ 90 → x < y → y ≤ 119 →
    c x = 0 → c (239 - x) = 1 → c (239 - y) ≠ c y →
    (∀ z : ℕ, 1 ≤ z → z < x → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- No avoiding colouring of {1,...,238} has at least two unequal reflection pairs, the first one
red at x and blue at 239 - x with x in [1, 89]. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ x y : ℕ, 1 ≤ x → x ≤ 89 → x < y → y ≤ 119 →
    c x = 0 → c (239 - x) = 1 → c (239 - y) ≠ c y →
    (∀ z : ℕ, 1 ≤ z → z < x → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1.H4 := by
  intro k1 k2 k3 k4 c x y hlo hhi hlt hy q1 q2 q3 q4 q5 q6
  have h1 : 1 ≤ x := hlo
  have h2 : x ≤ 92 := hhi
  have hs : (92 ≤ x ∧ x ≤ 92) ∨ (91 ≤ x ∧ x ≤ 91) ∨ (90 ≤ x ∧ x ≤ 90) ∨ (1 ≤ x ∧ x ≤ 89) := by omega
  rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact k1 c x y ha hb hlt hy q1 q2 q3 q4 q5 q6
  · exact k2 c x y ha hb hlt hy q1 q2 q3 q4 q5 q6
  · exact k3 c x y ha hb hlt hy q1 q2 q3 q4 q5 q6
  · exact k4 c x y ha hb hlt hy q1 q2 q3 q4 q5 q6

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1
