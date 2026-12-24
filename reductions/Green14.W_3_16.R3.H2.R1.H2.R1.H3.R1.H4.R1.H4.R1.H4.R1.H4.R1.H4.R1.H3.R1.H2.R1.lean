import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-! Split of the slice with innermost unequal reflection pair 109 into 4 groups of cubes of one refutation tree. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1

/-- The slice p = 109, part 1: the colouring extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 109 ≤ p → p ≤ 109 →
    (∃ F ∈ ([
      [(119, 0)],
      [(119, 1), (115, 0), (113, 0)],
      [(119, 1), (115, 0), (113, 1), (148, 0)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 0)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 0)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 0)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 0), (175, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 109, part 2: the colouring extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 109 ≤ p → p ≤ 109 →
    (∃ F ∈ ([
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 0), (175, 1)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 0)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 1), (184, 0), (58, 0)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 1), (184, 0), (58, 1), (67, 0)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 1), (184, 0), (58, 1), (67, 1), (31, 0)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 1), (184, 0), (58, 1), (67, 1), (31, 1), (40, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 109, part 3: the colouring extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 109 ≤ p → p ≤ 109 →
    (∃ F ∈ ([
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 1), (184, 0), (58, 1), (67, 1), (31, 1), (40, 1)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 1), (184, 1)],
      [(119, 1), (115, 1), (117, 0)],
      [(119, 1), (115, 1), (117, 1), (111, 0)],
      [(119, 1), (115, 1), (117, 1), (111, 1), (133, 0)],
      [(119, 1), (115, 1), (117, 1), (111, 1), (133, 1), (105, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 109, part 4: the colouring extends one of the listed partial colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 109 ≤ p → p ≤ 109 →
    (∃ F ∈ ([
      [(119, 1), (115, 1), (117, 1), (111, 1), (133, 1), (105, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro k1 k2 k3 k4 c p hlo hhi q1 q2 q3 q4 q5
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  rcases two (c 119) with w119 | w119
  · exact k1 c p hlo hhi ⟨[(119, 0)], by decide, by simp [w119]⟩ q1 q2 q3 q4 q5
  · rcases two (c 115) with w115 | w115
    · rcases two (c 113) with w113 | w113
      · exact k1 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 0)], by decide, by simp [w119, w115, w113]⟩ q1 q2 q3 q4 q5
      · rcases two (c 148) with w148 | w148
        · exact k1 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 0)], by decide, by simp [w119, w115, w113, w148]⟩ q1 q2 q3 q4 q5
        · rcases two (c 85) with w85 | w85
          · exact k1 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 0)], by decide, by simp [w119, w115, w113, w148, w85]⟩ q1 q2 q3 q4 q5
          · rcases two (c 157) with w157 | w157
            · exact k1 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 0)], by decide, by simp [w119, w115, w113, w148, w85, w157]⟩ q1 q2 q3 q4 q5
            · rcases two (c 166) with w166 | w166
              · exact k1 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 0)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166]⟩ q1 q2 q3 q4 q5
              · rcases two (c 76) with w76 | w76
                · rcases two (c 175) with w175 | w175
                  · exact k1 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 0), (175, 0)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w76, w175]⟩ q1 q2 q3 q4 q5
                  · exact k2 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 0), (175, 1)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w76, w175]⟩ q1 q2 q3 q4 q5
                · rcases two (c 175) with w175 | w175
                  · exact k2 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 0)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w76, w175]⟩ q1 q2 q3 q4 q5
                  · rcases two (c 184) with w184 | w184
                    · rcases two (c 58) with w58 | w58
                      · exact k2 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 1), (184, 0), (58, 0)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w76, w175, w184, w58]⟩ q1 q2 q3 q4 q5
                      · rcases two (c 67) with w67 | w67
                        · exact k2 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 1), (184, 0), (58, 1), (67, 0)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w76, w175, w184, w58, w67]⟩ q1 q2 q3 q4 q5
                        · rcases two (c 31) with w31 | w31
                          · exact k2 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 1), (184, 0), (58, 1), (67, 1), (31, 0)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w76, w175, w184, w58, w67, w31]⟩ q1 q2 q3 q4 q5
                          · rcases two (c 40) with w40 | w40
                            · exact k2 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 1), (184, 0), (58, 1), (67, 1), (31, 1), (40, 0)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w76, w175, w184, w58, w67, w31, w40]⟩ q1 q2 q3 q4 q5
                            · exact k3 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 1), (184, 0), (58, 1), (67, 1), (31, 1), (40, 1)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w76, w175, w184, w58, w67, w31, w40]⟩ q1 q2 q3 q4 q5
                    · exact k3 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 1), (184, 1)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w76, w175, w184]⟩ q1 q2 q3 q4 q5
    · rcases two (c 117) with w117 | w117
      · exact k3 c p hlo hhi ⟨[(119, 1), (115, 1), (117, 0)], by decide, by simp [w119, w115, w117]⟩ q1 q2 q3 q4 q5
      · rcases two (c 111) with w111 | w111
        · exact k3 c p hlo hhi ⟨[(119, 1), (115, 1), (117, 1), (111, 0)], by decide, by simp [w119, w115, w117, w111]⟩ q1 q2 q3 q4 q5
        · rcases two (c 133) with w133 | w133
          · exact k3 c p hlo hhi ⟨[(119, 1), (115, 1), (117, 1), (111, 1), (133, 0)], by decide, by simp [w119, w115, w117, w111, w133]⟩ q1 q2 q3 q4 q5
          · rcases two (c 105) with w105 | w105
            · exact k3 c p hlo hhi ⟨[(119, 1), (115, 1), (117, 1), (111, 1), (133, 1), (105, 0)], by decide, by simp [w119, w115, w117, w111, w133, w105]⟩ q1 q2 q3 q4 q5
            · exact k4 c p hlo hhi ⟨[(119, 1), (115, 1), (117, 1), (111, 1), (133, 1), (105, 1)], by decide, by simp [w119, w115, w117, w111, w133, w105]⟩ q1 q2 q3 q4 q5

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1
