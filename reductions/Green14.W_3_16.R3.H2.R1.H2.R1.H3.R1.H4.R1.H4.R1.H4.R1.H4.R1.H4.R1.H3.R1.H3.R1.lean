import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-! Split of the slice with innermost unequal reflection pair 110 into 4 groups of cubes of one refutation tree. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1

/-- The slice p = 110, part 1: the colouring extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 110 ≤ p → p ≤ 110 →
    (∃ F ∈ ([
      [(118, 0)],
      [(118, 1), (116, 0), (112, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 110, part 2: the colouring extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 110 ≤ p → p ≤ 110 →
    (∃ F ∈ ([
      [(118, 1), (116, 0), (112, 1)],
      [(118, 1), (116, 1), (112, 0), (117, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 110, part 3: the colouring extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 110 ≤ p → p ≤ 110 →
    (∃ F ∈ ([
      [(118, 1), (116, 1), (112, 0), (117, 1)],
      [(118, 1), (116, 1), (112, 1), (130, 0)],
      [(118, 1), (116, 1), (112, 1), (130, 1), (106, 0)],
      [(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 0)],
      [(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 1), (94, 0)],
      [(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 1), (94, 1), (115, 0), (135, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 110, part 4: the colouring extends one of the listed partial colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 110 ≤ p → p ≤ 110 →
    (∃ F ∈ ([
      [(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 1), (94, 1), (115, 0), (135, 1)],
      [(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 1), (94, 1), (115, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro k1 k2 k3 k4 c p hlo hhi q1 q2 q3 q4 q5
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  rcases two (c 118) with w118 | w118
  · exact k1 c p hlo hhi ⟨[(118, 0)], by decide, by simp [w118]⟩ q1 q2 q3 q4 q5
  · rcases two (c 116) with w116 | w116
    · rcases two (c 112) with w112 | w112
      · exact k1 c p hlo hhi ⟨[(118, 1), (116, 0), (112, 0)], by decide, by simp [w118, w116, w112]⟩ q1 q2 q3 q4 q5
      · exact k2 c p hlo hhi ⟨[(118, 1), (116, 0), (112, 1)], by decide, by simp [w118, w116, w112]⟩ q1 q2 q3 q4 q5
    · rcases two (c 112) with w112 | w112
      · rcases two (c 117) with w117 | w117
        · exact k2 c p hlo hhi ⟨[(118, 1), (116, 1), (112, 0), (117, 0)], by decide, by simp [w118, w116, w112, w117]⟩ q1 q2 q3 q4 q5
        · exact k3 c p hlo hhi ⟨[(118, 1), (116, 1), (112, 0), (117, 1)], by decide, by simp [w118, w116, w112, w117]⟩ q1 q2 q3 q4 q5
      · rcases two (c 130) with w130 | w130
        · exact k3 c p hlo hhi ⟨[(118, 1), (116, 1), (112, 1), (130, 0)], by decide, by simp [w118, w116, w112, w130]⟩ q1 q2 q3 q4 q5
        · rcases two (c 106) with w106 | w106
          · exact k3 c p hlo hhi ⟨[(118, 1), (116, 1), (112, 1), (130, 1), (106, 0)], by decide, by simp [w118, w116, w112, w130, w106]⟩ q1 q2 q3 q4 q5
          · rcases two (c 100) with w100 | w100
            · exact k3 c p hlo hhi ⟨[(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 0)], by decide, by simp [w118, w116, w112, w130, w106, w100]⟩ q1 q2 q3 q4 q5
            · rcases two (c 94) with w94 | w94
              · exact k3 c p hlo hhi ⟨[(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 1), (94, 0)], by decide, by simp [w118, w116, w112, w130, w106, w100, w94]⟩ q1 q2 q3 q4 q5
              · rcases two (c 115) with w115 | w115
                · rcases two (c 135) with w135 | w135
                  · exact k3 c p hlo hhi ⟨[(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 1), (94, 1), (115, 0), (135, 0)], by decide, by simp [w118, w116, w112, w130, w106, w100, w94, w115, w135]⟩ q1 q2 q3 q4 q5
                  · exact k4 c p hlo hhi ⟨[(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 1), (94, 1), (115, 0), (135, 1)], by decide, by simp [w118, w116, w112, w130, w106, w100, w94, w115, w135]⟩ q1 q2 q3 q4 q5
                · exact k4 c p hlo hhi ⟨[(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 1), (94, 1), (115, 1)], by decide, by simp [w118, w116, w112, w130, w106, w100, w94, w115]⟩ q1 q2 q3 q4 q5

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1
