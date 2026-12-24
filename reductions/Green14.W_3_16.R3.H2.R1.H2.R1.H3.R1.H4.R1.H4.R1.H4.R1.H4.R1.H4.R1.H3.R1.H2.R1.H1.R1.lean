import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-! Split of the slice with innermost unequal reflection pair 109 into 4 groups of cubes of one refutation tree. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1

/-- The slice p = 109, part 1: the colouring extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 109 ≤ p → p ≤ 109 →
    (∃ F ∈ ([
      [(119, 0), (106, 0)],
      [(119, 0), (106, 1), (102, 0)],
      [(119, 0), (106, 1), (102, 1), (94, 0), (138, 0)],
      [(119, 0), (106, 1), (102, 1), (94, 0), (138, 1), (134, 0)],
      [(119, 0), (106, 1), (102, 1), (94, 0), (138, 1), (134, 1), (142, 0)],
      [(119, 0), (106, 1), (102, 1), (94, 0), (138, 1), (134, 1), (142, 1), (154, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 109, part 2: the colouring extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 109 ≤ p → p ≤ 109 →
    (∃ F ∈ ([
      [(119, 0), (106, 1), (102, 1), (94, 0), (138, 1), (134, 1), (142, 1), (154, 1)],
      [(119, 0), (106, 1), (102, 1), (94, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 109, part 3: the colouring extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 109 ≤ p → p ≤ 109 →
    (∃ F ∈ ([
      [(119, 1), (115, 0), (113, 0)],
      [(119, 1), (115, 0), (113, 1), (148, 0)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 0)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 0)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 0), (67, 0)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 0), (67, 1), (76, 0)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 0), (67, 1), (76, 1), (58, 0)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 0), (67, 1), (76, 1), (58, 1), (49, 0), (70, 0)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 0), (67, 1), (76, 1), (58, 1), (49, 0), (70, 1), (88, 0)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 0), (67, 1), (76, 1), (58, 1), (49, 0), (70, 1), (88, 1), (100, 0)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 0), (67, 1), (76, 1), (58, 1), (49, 0), (70, 1), (88, 1), (100, 1), (97, 0)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 0), (67, 1), (76, 1), (58, 1), (49, 0), (70, 1), (88, 1), (100, 1), (97, 1), (91, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 109, part 4: the colouring extends one of the listed partial colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 109 ≤ p → p ≤ 109 →
    (∃ F ∈ ([
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 0), (67, 1), (76, 1), (58, 1), (49, 0), (70, 1), (88, 1), (100, 1), (97, 1), (91, 1)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 0), (67, 1), (76, 1), (58, 1), (49, 1)],
      [(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 0), (175, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro k1 k2 k3 k4 c p hlo hhi hc q1 q2 q3 q4 q5
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have w119 : c 119 = 0 := hq (119, 0) (by decide)
    rcases two (c 106) with w106 | w106
    · exact k1 c p hlo hhi ⟨[(119, 0), (106, 0)], by decide, by simp [w119, w106]⟩ q1 q2 q3 q4 q5
    · rcases two (c 102) with w102 | w102
      · exact k1 c p hlo hhi ⟨[(119, 0), (106, 1), (102, 0)], by decide, by simp [w119, w106, w102]⟩ q1 q2 q3 q4 q5
      · rcases two (c 94) with w94 | w94
        · rcases two (c 138) with w138 | w138
          · exact k1 c p hlo hhi ⟨[(119, 0), (106, 1), (102, 1), (94, 0), (138, 0)], by decide, by simp [w119, w106, w102, w94, w138]⟩ q1 q2 q3 q4 q5
          · rcases two (c 134) with w134 | w134
            · exact k1 c p hlo hhi ⟨[(119, 0), (106, 1), (102, 1), (94, 0), (138, 1), (134, 0)], by decide, by simp [w119, w106, w102, w94, w138, w134]⟩ q1 q2 q3 q4 q5
            · rcases two (c 142) with w142 | w142
              · exact k1 c p hlo hhi ⟨[(119, 0), (106, 1), (102, 1), (94, 0), (138, 1), (134, 1), (142, 0)], by decide, by simp [w119, w106, w102, w94, w138, w134, w142]⟩ q1 q2 q3 q4 q5
              · rcases two (c 154) with w154 | w154
                · exact k1 c p hlo hhi ⟨[(119, 0), (106, 1), (102, 1), (94, 0), (138, 1), (134, 1), (142, 1), (154, 0)], by decide, by simp [w119, w106, w102, w94, w138, w134, w142, w154]⟩ q1 q2 q3 q4 q5
                · exact k2 c p hlo hhi ⟨[(119, 0), (106, 1), (102, 1), (94, 0), (138, 1), (134, 1), (142, 1), (154, 1)], by decide, by simp [w119, w106, w102, w94, w138, w134, w142, w154]⟩ q1 q2 q3 q4 q5
        · exact k2 c p hlo hhi ⟨[(119, 0), (106, 1), (102, 1), (94, 1)], by decide, by simp [w119, w106, w102, w94]⟩ q1 q2 q3 q4 q5
  · have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w115 : c 115 = 0 := hq (115, 0) (by decide)
    have w113 : c 113 = 0 := hq (113, 0) (by decide)
    exact k3 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 0)], by decide, by simp [w119, w115, w113]⟩ q1 q2 q3 q4 q5
  · have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w115 : c 115 = 0 := hq (115, 0) (by decide)
    have w113 : c 113 = 1 := hq (113, 1) (by decide)
    have w148 : c 148 = 0 := hq (148, 0) (by decide)
    exact k3 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 0)], by decide, by simp [w119, w115, w113, w148]⟩ q1 q2 q3 q4 q5
  · have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w115 : c 115 = 0 := hq (115, 0) (by decide)
    have w113 : c 113 = 1 := hq (113, 1) (by decide)
    have w148 : c 148 = 1 := hq (148, 1) (by decide)
    have w85 : c 85 = 0 := hq (85, 0) (by decide)
    exact k3 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 0)], by decide, by simp [w119, w115, w113, w148, w85]⟩ q1 q2 q3 q4 q5
  · have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w115 : c 115 = 0 := hq (115, 0) (by decide)
    have w113 : c 113 = 1 := hq (113, 1) (by decide)
    have w148 : c 148 = 1 := hq (148, 1) (by decide)
    have w85 : c 85 = 1 := hq (85, 1) (by decide)
    have w157 : c 157 = 0 := hq (157, 0) (by decide)
    exact k3 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 0)], by decide, by simp [w119, w115, w113, w148, w85, w157]⟩ q1 q2 q3 q4 q5
  · have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w115 : c 115 = 0 := hq (115, 0) (by decide)
    have w113 : c 113 = 1 := hq (113, 1) (by decide)
    have w148 : c 148 = 1 := hq (148, 1) (by decide)
    have w85 : c 85 = 1 := hq (85, 1) (by decide)
    have w157 : c 157 = 1 := hq (157, 1) (by decide)
    have w166 : c 166 = 0 := hq (166, 0) (by decide)
    rcases two (c 67) with w67 | w67
    · exact k3 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 0), (67, 0)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w67]⟩ q1 q2 q3 q4 q5
    · rcases two (c 76) with w76 | w76
      · exact k3 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 0), (67, 1), (76, 0)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w67, w76]⟩ q1 q2 q3 q4 q5
      · rcases two (c 58) with w58 | w58
        · exact k3 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 0), (67, 1), (76, 1), (58, 0)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w67, w76, w58]⟩ q1 q2 q3 q4 q5
        · rcases two (c 49) with w49 | w49
          · rcases two (c 70) with w70 | w70
            · exact k3 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 0), (67, 1), (76, 1), (58, 1), (49, 0), (70, 0)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w67, w76, w58, w49, w70]⟩ q1 q2 q3 q4 q5
            · rcases two (c 88) with w88 | w88
              · exact k3 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 0), (67, 1), (76, 1), (58, 1), (49, 0), (70, 1), (88, 0)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w67, w76, w58, w49, w70, w88]⟩ q1 q2 q3 q4 q5
              · rcases two (c 100) with w100 | w100
                · exact k3 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 0), (67, 1), (76, 1), (58, 1), (49, 0), (70, 1), (88, 1), (100, 0)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w67, w76, w58, w49, w70, w88, w100]⟩ q1 q2 q3 q4 q5
                · rcases two (c 97) with w97 | w97
                  · exact k3 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 0), (67, 1), (76, 1), (58, 1), (49, 0), (70, 1), (88, 1), (100, 1), (97, 0)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w67, w76, w58, w49, w70, w88, w100, w97]⟩ q1 q2 q3 q4 q5
                  · rcases two (c 91) with w91 | w91
                    · exact k3 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 0), (67, 1), (76, 1), (58, 1), (49, 0), (70, 1), (88, 1), (100, 1), (97, 1), (91, 0)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w67, w76, w58, w49, w70, w88, w100, w97, w91]⟩ q1 q2 q3 q4 q5
                    · exact k4 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 0), (67, 1), (76, 1), (58, 1), (49, 0), (70, 1), (88, 1), (100, 1), (97, 1), (91, 1)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w67, w76, w58, w49, w70, w88, w100, w97, w91]⟩ q1 q2 q3 q4 q5
          · exact k4 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 0), (67, 1), (76, 1), (58, 1), (49, 1)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w67, w76, w58, w49]⟩ q1 q2 q3 q4 q5
  · have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w115 : c 115 = 0 := hq (115, 0) (by decide)
    have w113 : c 113 = 1 := hq (113, 1) (by decide)
    have w148 : c 148 = 1 := hq (148, 1) (by decide)
    have w85 : c 85 = 1 := hq (85, 1) (by decide)
    have w157 : c 157 = 1 := hq (157, 1) (by decide)
    have w166 : c 166 = 1 := hq (166, 1) (by decide)
    have w76 : c 76 = 0 := hq (76, 0) (by decide)
    have w175 : c 175 = 0 := hq (175, 0) (by decide)
    exact k4 c p hlo hhi ⟨[(119, 1), (115, 0), (113, 1), (148, 1), (85, 1), (157, 1), (166, 1), (76, 0), (175, 0)], by decide, by simp [w119, w115, w113, w148, w85, w157, w166, w76, w175]⟩ q1 q2 q3 q4 q5

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
