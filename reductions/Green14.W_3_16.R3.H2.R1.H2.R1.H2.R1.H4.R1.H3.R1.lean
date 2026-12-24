import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/- Split of the position of the single unequal reflection pair in [73, 90] into 3 balanced ranges. -/
-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1

/-- No red set common to both halves of {1,...,238} supports exactly one unequal reflection pair
whose left end lies in [73, 78]. -/
def H1 : Prop :=
  ∀ p : ℕ, 73 ≤ p → p ≤ 78 → ∀ r : ℕ → Prop, ¬ r p →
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
whose left end lies in [79, 84]. -/
def H2 : Prop :=
  ∀ p : ℕ, 79 ≤ p → p ≤ 84 → ∀ r : ℕ → Prop, ¬ r p →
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
whose left end lies in [85, 90]. -/
def H3 : Prop :=
  ∀ p : ℕ, 85 ≤ p → p ≤ 90 → ∀ r : ℕ → Prop, ¬ r p →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 →
      ∃ i < 3, ¬ r (min (a + i * d) (239 - (a + i * d)))) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 →
      (∃ i < 16, r (min (a + i * d) (239 - (a + i * d)))) ∨
        ((∃ i < 16, a + i * d = p) ∧ (∃ i < 16, a + i * d = 239 - p))) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 →
      (∃ i < 3, a + i * d = p) →
      ∃ i < 3, a + i * d ≠ p ∧ ¬ r (min (a + i * d) (239 - (a + i * d)))) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro k1 k2 k3 p hlo hhi r hr h3 h16 hx
  have hs : (73 ≤ p ∧ p ≤ 78) ∨ (79 ≤ p ∧ p ≤ 84) ∨ (85 ≤ p ∧ p ≤ 90) := by omega
  rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact k1 p ha hb r hr h3 h16 hx
  · exact k2 p ha hb r hr h3 h16 hx
  · exact k3 p ha hb r hr h3 h16 hx

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
