import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-! Split of the slice with innermost unequal reflection pair 109 into 4 groups of cubes of one refutation tree. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1

/-- The slice p = 109, part 1: the colouring extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 109 ≤ p → p ≤ 109 →
    (∃ F ∈ ([
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 0), (175, 1), (184, 0)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 0), (175, 1), (184, 1), (193, 0)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 0), (175, 1), (184, 1), (193, 1), (202, 0)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 0), (175, 1), (184, 1), (193, 1), (202, 1), (220, 0), (116, 0)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 0), (175, 1), (184, 1), (193, 1), (202, 1), (220, 0), (116, 1), (145, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 109, part 2: the colouring extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 109 ≤ p → p ≤ 109 →
    (∃ F ∈ ([
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 0), (175, 1), (184, 1), (193, 1), (202, 1), (220, 0), (116, 1), (145, 1)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 0), (175, 1), (184, 1), (193, 1), (202, 1), (220, 1)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 0), (58, 0)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 0), (58, 1), (67, 0), (136, 0)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 0), (58, 1), (67, 0), (136, 1), (154, 0)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 0), (58, 1), (67, 0), (136, 1), (154, 1), (160, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 109, part 3: the colouring extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 109 ≤ p → p ≤ 109 →
    (∃ F ∈ ([
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 0), (58, 1), (67, 0), (136, 1), (154, 1), (160, 1)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 0), (58, 1), (67, 1), (49, 0)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 0), (58, 1), (67, 1), (49, 1), (31, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 109, part 4: the colouring extends one of the listed partial colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 109 ≤ p → p ≤ 109 →
    (∃ F ∈ ([
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 0), (58, 1), (67, 1), (49, 1), (31, 1)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 1), (184, 0), (58, 0)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 1), (184, 0), (58, 1), (67, 0)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 1), (184, 0), (58, 1), (67, 1), (31, 0)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 1), (184, 0), (58, 1), (67, 1), (31, 1), (40, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro k1 k2 k3 k4 c p hlo hhi hc q1 q2 q3 q4 q5
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w115 : c 115 = 0 := hq (115, 0) (by decide)
    have w113 : c 113 = 1 := hq (113, 1) (by decide)
    have w148 : c 148 = 1 := hq (148, 1) (by decide)
    have w85 : c 85 = 1 := hq (85, 1) (by decide)
    have w157 : c 157 = 1 := hq (157, 1) (by decide)
    have w166 : c 166 = 1 := hq (166, 1) (by decide)
    have w76 : c 76 = 0 := hq (76, 0) (by decide)
    have w175 : c 175 = 1 := hq (175, 1) (by decide)
    rcases two (c 184) with w184 | w184
    · exact k1 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 0), (175, 1), (184, 0)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w76, w175, w184]⟩ q1 q2 q3 q4 q5
    · rcases two (c 193) with w193 | w193
      · exact k1 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 0), (175, 1), (184, 1), (193, 0)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w76, w175, w184, w193]⟩ q1 q2 q3 q4 q5
      · rcases two (c 202) with w202 | w202
        · exact k1 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 0), (175, 1), (184, 1), (193, 1), (202, 0)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w76, w175, w184, w193, w202]⟩ q1 q2 q3 q4 q5
        · rcases two (c 220) with w220 | w220
          · rcases two (c 116) with w116 | w116
            · exact k1 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 0), (175, 1), (184, 1), (193, 1), (202, 1), (220, 0), (116, 0)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w76, w175, w184, w193, w202, w220, w116]⟩ q1 q2 q3 q4 q5
            · rcases two (c 145) with w145 | w145
              · exact k1 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 0), (175, 1), (184, 1), (193, 1), (202, 1), (220, 0), (116, 1), (145, 0)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w76, w175, w184, w193, w202, w220, w116, w145]⟩ q1 q2 q3 q4 q5
              · exact k2 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 0), (175, 1), (184, 1), (193, 1), (202, 1), (220, 0), (116, 1), (145, 1)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w76, w175, w184, w193, w202, w220, w116, w145]⟩ q1 q2 q3 q4 q5
          · exact k2 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 0), (175, 1), (184, 1), (193, 1), (202, 1), (220, 1)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w76, w175, w184, w193, w202, w220]⟩ q1 q2 q3 q4 q5
  · have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w115 : c 115 = 0 := hq (115, 0) (by decide)
    have w113 : c 113 = 1 := hq (113, 1) (by decide)
    have w148 : c 148 = 1 := hq (148, 1) (by decide)
    have w85 : c 85 = 1 := hq (85, 1) (by decide)
    have w157 : c 157 = 1 := hq (157, 1) (by decide)
    have w166 : c 166 = 1 := hq (166, 1) (by decide)
    have w76 : c 76 = 1 := hq (76, 1) (by decide)
    have w175 : c 175 = 0 := hq (175, 0) (by decide)
    rcases two (c 58) with w58 | w58
    · exact k2 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 0), (58, 0)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w76, w175, w58]⟩ q1 q2 q3 q4 q5
    · rcases two (c 67) with w67 | w67
      · rcases two (c 136) with w136 | w136
        · exact k2 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 0), (58, 1), (67, 0), (136, 0)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w76, w175, w58, w67, w136]⟩ q1 q2 q3 q4 q5
        · rcases two (c 154) with w154 | w154
          · exact k2 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 0), (58, 1), (67, 0), (136, 1), (154, 0)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w76, w175, w58, w67, w136, w154]⟩ q1 q2 q3 q4 q5
          · rcases two (c 160) with w160 | w160
            · exact k2 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 0), (58, 1), (67, 0), (136, 1), (154, 1), (160, 0)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w76, w175, w58, w67, w136, w154, w160]⟩ q1 q2 q3 q4 q5
            · exact k3 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 0), (58, 1), (67, 0), (136, 1), (154, 1), (160, 1)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w76, w175, w58, w67, w136, w154, w160]⟩ q1 q2 q3 q4 q5
      · rcases two (c 49) with w49 | w49
        · exact k3 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 0), (58, 1), (67, 1), (49, 0)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w76, w175, w58, w67, w49]⟩ q1 q2 q3 q4 q5
        · rcases two (c 31) with w31 | w31
          · exact k3 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 0), (58, 1), (67, 1), (49, 1), (31, 0)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w76, w175, w58, w67, w49, w31]⟩ q1 q2 q3 q4 q5
          · exact k4 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 0), (58, 1), (67, 1), (49, 1), (31, 1)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w76, w175, w58, w67, w49, w31]⟩ q1 q2 q3 q4 q5
  · have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w115 : c 115 = 0 := hq (115, 0) (by decide)
    have w113 : c 113 = 1 := hq (113, 1) (by decide)
    have w148 : c 148 = 1 := hq (148, 1) (by decide)
    have w85 : c 85 = 1 := hq (85, 1) (by decide)
    have w157 : c 157 = 1 := hq (157, 1) (by decide)
    have w166 : c 166 = 1 := hq (166, 1) (by decide)
    have w76 : c 76 = 1 := hq (76, 1) (by decide)
    have w175 : c 175 = 1 := hq (175, 1) (by decide)
    have w184 : c 184 = 0 := hq (184, 0) (by decide)
    have w58 : c 58 = 0 := hq (58, 0) (by decide)
    exact k4 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 1), (184, 0), (58, 0)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w76, w175, w184, w58]⟩ q1 q2 q3 q4 q5
  · have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w115 : c 115 = 0 := hq (115, 0) (by decide)
    have w113 : c 113 = 1 := hq (113, 1) (by decide)
    have w148 : c 148 = 1 := hq (148, 1) (by decide)
    have w85 : c 85 = 1 := hq (85, 1) (by decide)
    have w157 : c 157 = 1 := hq (157, 1) (by decide)
    have w166 : c 166 = 1 := hq (166, 1) (by decide)
    have w76 : c 76 = 1 := hq (76, 1) (by decide)
    have w175 : c 175 = 1 := hq (175, 1) (by decide)
    have w184 : c 184 = 0 := hq (184, 0) (by decide)
    have w58 : c 58 = 1 := hq (58, 1) (by decide)
    have w67 : c 67 = 0 := hq (67, 0) (by decide)
    exact k4 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 1), (184, 0), (58, 1), (67, 0)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w76, w175, w184, w58, w67]⟩ q1 q2 q3 q4 q5
  · have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w115 : c 115 = 0 := hq (115, 0) (by decide)
    have w113 : c 113 = 1 := hq (113, 1) (by decide)
    have w148 : c 148 = 1 := hq (148, 1) (by decide)
    have w85 : c 85 = 1 := hq (85, 1) (by decide)
    have w157 : c 157 = 1 := hq (157, 1) (by decide)
    have w166 : c 166 = 1 := hq (166, 1) (by decide)
    have w76 : c 76 = 1 := hq (76, 1) (by decide)
    have w175 : c 175 = 1 := hq (175, 1) (by decide)
    have w184 : c 184 = 0 := hq (184, 0) (by decide)
    have w58 : c 58 = 1 := hq (58, 1) (by decide)
    have w67 : c 67 = 1 := hq (67, 1) (by decide)
    have w31 : c 31 = 0 := hq (31, 0) (by decide)
    exact k4 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 1), (184, 0), (58, 1), (67, 1), (31, 0)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w76, w175, w184, w58, w67, w31]⟩ q1 q2 q3 q4 q5
  · have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w115 : c 115 = 0 := hq (115, 0) (by decide)
    have w113 : c 113 = 1 := hq (113, 1) (by decide)
    have w148 : c 148 = 1 := hq (148, 1) (by decide)
    have w85 : c 85 = 1 := hq (85, 1) (by decide)
    have w157 : c 157 = 1 := hq (157, 1) (by decide)
    have w166 : c 166 = 1 := hq (166, 1) (by decide)
    have w76 : c 76 = 1 := hq (76, 1) (by decide)
    have w175 : c 175 = 1 := hq (175, 1) (by decide)
    have w184 : c 184 = 0 := hq (184, 0) (by decide)
    have w58 : c 58 = 1 := hq (58, 1) (by decide)
    have w67 : c 67 = 1 := hq (67, 1) (by decide)
    have w31 : c 31 = 1 := hq (31, 1) (by decide)
    have w40 : c 40 = 0 := hq (40, 0) (by decide)
    exact k4 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 1), (175, 1), (184, 0), (58, 1), (67, 1), (31, 1), (40, 0)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w76, w175, w184, w58, w67, w31, w40]⟩ q1 q2 q3 q4 q5

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1
