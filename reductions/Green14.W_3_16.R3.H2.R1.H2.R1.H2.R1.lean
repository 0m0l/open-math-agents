import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1
import Mathlib

/-! Split of the position of the single unequal reflection pair into 4 ranges. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1

/-- No red set common to both halves of {1,...,238} supports exactly one unequal reflection pair
whose left end lies in [1, 16]. -/
def H1 : Prop :=
  ∀ p : ℕ, 1 ≤ p → p ≤ 16 → ∀ r : ℕ → Prop, ¬ r p →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 →
      ∃ i < 3, ¬ r (min (a + i * d) (239 - (a + i * d)))) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 →
      (∃ i < 16, r (min (a + i * d) (239 - (a + i * d)))) ∨
        ((∃ i < 16, a + i * d = p) ∧ (∃ i < 16, a + i * d = 239 - p))) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 →
      (∃ i < 3, a + i * d = p) →
      ∃ i < 3, a + i * d ≠ p ∧ ¬ r (min (a + i * d) (239 - (a + i * d)))) →
    False

/-- No red set common to both halves of {1,...,238} supports exactly one unequal reflection pair
whose left end lies in [17, 26]. -/
def H2 : Prop :=
  ∀ p : ℕ, 17 ≤ p → p ≤ 26 → ∀ r : ℕ → Prop, ¬ r p →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 →
      ∃ i < 3, ¬ r (min (a + i * d) (239 - (a + i * d)))) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 →
      (∃ i < 16, r (min (a + i * d) (239 - (a + i * d)))) ∨
        ((∃ i < 16, a + i * d = p) ∧ (∃ i < 16, a + i * d = 239 - p))) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 →
      (∃ i < 3, a + i * d = p) →
      ∃ i < 3, a + i * d ≠ p ∧ ¬ r (min (a + i * d) (239 - (a + i * d)))) →
    False

/-- No red set common to both halves of {1,...,238} supports exactly one unequal reflection pair
whose left end lies in [27, 52]. -/
def H3 : Prop :=
  ∀ p : ℕ, 27 ≤ p → p ≤ 52 → ∀ r : ℕ → Prop, ¬ r p →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 →
      ∃ i < 3, ¬ r (min (a + i * d) (239 - (a + i * d)))) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 →
      (∃ i < 16, r (min (a + i * d) (239 - (a + i * d)))) ∨
        ((∃ i < 16, a + i * d = p) ∧ (∃ i < 16, a + i * d = 239 - p))) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 →
      (∃ i < 3, a + i * d = p) →
      ∃ i < 3, a + i * d ≠ p ∧ ¬ r (min (a + i * d) (239 - (a + i * d)))) →
    False

/-- No red set common to both halves of {1,...,238} supports exactly one unequal reflection pair
whose left end lies in [53, 115]. -/
def H4 : Prop :=
  ∀ p : ℕ, 53 ≤ p → p ≤ 115 → ∀ r : ℕ → Prop, ¬ r p →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 →
      ∃ i < 3, ¬ r (min (a + i * d) (239 - (a + i * d)))) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 →
      (∃ i < 16, r (min (a + i * d) (239 - (a + i * d)))) ∨
        ((∃ i < 16, a + i * d = p) ∧ (∃ i < 16, a + i * d = 239 - p))) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 →
      (∃ i < 3, a + i * d = p) →
      ∃ i < 3, a + i * d ≠ p ∧ ¬ r (min (a + i * d) (239 - (a + i * d)))) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1.H2 := by
  intro k1 k2 k3 k4 p hp hcut r hr h3 h16 hx
  have hlo : 1 ≤ p := hp
  have hhi : p ≤ 115 := hcut
  have hs : (1 ≤ p ∧ p ≤ 16) ∨ (17 ≤ p ∧ p ≤ 26) ∨ (27 ≤ p ∧ p ≤ 52) ∨ (53 ≤ p ∧ p ≤ 115) := by omega
  rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact k1 p ha hb r hr h3 h16 hx
  · exact k2 p ha hb r hr h3 h16 hx
  · exact k3 p ha hb r hr h3 h16 hx
  · exact k4 p ha hb r hr h3 h16 hx

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1
