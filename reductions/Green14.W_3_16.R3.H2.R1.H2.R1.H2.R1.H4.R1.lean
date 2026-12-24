import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1
import Mathlib

/- Split of the position of the single unequal reflection pair in [53, 115] into 4 balanced ranges. -/
-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1

/-- No red set common to both halves of {1,...,238} supports exactly one unequal reflection pair
whose left end lies in [53, 60]. -/
def H1 : Prop :=
  ∀ p : ℕ, 53 ≤ p → p ≤ 60 → ∀ r : ℕ → Prop, ¬ r p →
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
whose left end lies in [61, 72]. -/
def H2 : Prop :=
  ∀ p : ℕ, 61 ≤ p → p ≤ 72 → ∀ r : ℕ → Prop, ¬ r p →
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
whose left end lies in [73, 90]. -/
def H3 : Prop :=
  ∀ p : ℕ, 73 ≤ p → p ≤ 90 → ∀ r : ℕ → Prop, ¬ r p →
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
whose left end lies in [91, 115]. -/
def H4 : Prop :=
  ∀ p : ℕ, 91 ≤ p → p ≤ 115 → ∀ r : ℕ → Prop, ¬ r p →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 →
      ∃ i < 3, ¬ r (min (a + i * d) (239 - (a + i * d)))) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 →
      (∃ i < 16, r (min (a + i * d) (239 - (a + i * d)))) ∨
        ((∃ i < 16, a + i * d = p) ∧ (∃ i < 16, a + i * d = 239 - p))) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 →
      (∃ i < 3, a + i * d = p) →
      ∃ i < 3, a + i * d ≠ p ∧ ¬ r (min (a + i * d) (239 - (a + i * d)))) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1.H4 := by
  intro k1 k2 k3 k4 p hp hcut r hr h3 h16 hx
  have hlo : 53 ≤ p := hp
  have hhi : p ≤ 115 := hcut
  have hs : (53 ≤ p ∧ p ≤ 60) ∨ (61 ≤ p ∧ p ≤ 72) ∨ (73 ≤ p ∧ p ≤ 90) ∨ (91 ≤ p ∧ p ≤ 115) := by omega
  rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact k1 p ha hb r hr h3 h16 hx
  · exact k2 p ha hb r hr h3 h16 hx
  · exact k3 p ha hb r hr h3 h16 hx
  · exact k4 p ha hb r hr h3 h16 hx

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1
