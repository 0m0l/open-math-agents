import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of the position p of the INNERMOST unequal reflection pair (p, 237 - p) into 2 ranges, for boards
with cells 110 and 127 blue. The pairs between p and the centre are equal. A reflection makes p red. -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1

/-- No avoiding board is equal to its mirror image outside the end pair, or has its innermost
unequal reflection pair at p in [1, 21]. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, ∀ p : ℕ, 0 ≤ p → p ≤ 21 →
    (0 < p → c p = true ∧ c (237 - p) = false) →
    (∀ z : ℕ, p < z → z ≤ 118 → c (237 - z) = c z) →
    c 110 = false → c 127 = false →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) → False

/-- No avoiding board has its innermost unequal reflection pair at p in [22, 43]. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, ∀ p : ℕ, 22 ≤ p → p ≤ 43 →
    c p = true → c (237 - p) = false →
    (∀ z : ℕ, p < z → z ≤ 118 → c (237 - z) = c z) →
    c 110 = false → c 127 = false →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) → False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro k1 k2 c p hlo hhi q1 q3 e1 e2 hr hb'
  have h1 : 0 ≤ p := hlo
  have h2 : p ≤ 43 := hhi
  have hs : (0 ≤ p ∧ p ≤ 21) ∨ (22 ≤ p ∧ p ≤ 43) := by omega
  rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact k1 c p ha hb q1 q3 e1 e2 hr hb'
  · exact k2 c p ha hb (q1 (by omega)).1 (q1 (by omega)).2 q3 e1 e2 hr hb'

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
