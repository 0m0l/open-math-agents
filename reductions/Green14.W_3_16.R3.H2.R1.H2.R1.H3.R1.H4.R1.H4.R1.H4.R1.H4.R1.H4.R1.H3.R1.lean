import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-! Split of the position of the INNERMOST unequal reflection pair p into 4 ranges.
The pairs between p and the centre are equal, so they fold. A reflection makes p red. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1

/-- No avoiding colouring of {1,...,238} has its innermost unequal reflection pair at p in
[108, 108], with p red and 239 - p blue. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 108 ≤ p → p ≤ 108 →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- No avoiding colouring of {1,...,238} has its innermost unequal reflection pair at p in
[109, 109], with p red and 239 - p blue. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 109 ≤ p → p ≤ 109 →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- No avoiding colouring of {1,...,238} has its innermost unequal reflection pair at p in
[110, 110], with p red and 239 - p blue. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 110 ≤ p → p ≤ 110 →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- No avoiding colouring of {1,...,238} has its innermost unequal reflection pair at p in
[111, 119], with p red and 239 - p blue. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 111 ≤ p → p ≤ 119 →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro k1 k2 k3 k4 c p hlo hhi q1 q2 q3 q4 q5
  have h1 : 108 ≤ p := hlo
  have h2 : p ≤ 119 := hhi
  have hs : (108 ≤ p ∧ p ≤ 108) ∨ (109 ≤ p ∧ p ≤ 109) ∨ (110 ≤ p ∧ p ≤ 110) ∨ (111 ≤ p ∧ p ≤ 119) := by omega
  rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact k1 c p ha hb q1 q2 q3 q4 q5
  · exact k2 c p ha hb q1 q2 q3 q4 q5
  · exact k3 c p ha hb q1 q2 q3 q4 q5
  · exact k4 c p ha hb q1 q2 q3 q4 q5

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
