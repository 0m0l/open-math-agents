import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/-! Split of the slice with innermost unequal reflection pair 110 into 4 groups of cubes of one refutation tree. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1

/-- The slice p = 110, part 1: the colouring extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 110 ≤ p → p ≤ 110 →
    (∃ F ∈ ([
      [(118, 1), (116, 1), (112, 0), (117, 1), (105, 0)],
      [(118, 1), (116, 1), (112, 0), (117, 1), (105, 1), (102, 0)],
      [(118, 1), (116, 1), (112, 0), (117, 1), (105, 1), (102, 1), (99, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 110, part 2: the colouring extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 110 ≤ p → p ≤ 110 →
    (∃ F ∈ ([
      [(118, 1), (116, 1), (112, 0), (117, 1), (105, 1), (102, 1), (99, 1)],
      [(118, 1), (116, 1), (112, 1), (130, 0), (132, 0)],
      [(118, 1), (116, 1), (112, 1), (130, 0), (132, 1), (117, 0)],
      [(118, 1), (116, 1), (112, 1), (130, 0), (132, 1), (117, 1), (96, 0)],
      [(118, 1), (116, 1), (112, 1), (130, 0), (132, 1), (117, 1), (96, 1), (115, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 110, part 3: the colouring extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 110 ≤ p → p ≤ 110 →
    (∃ F ∈ ([
      [(118, 1), (116, 1), (112, 1), (130, 0), (132, 1), (117, 1), (96, 1), (115, 1)],
      [(118, 1), (116, 1), (112, 1), (130, 1), (106, 0)],
      [(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 0), (117, 0)],
      [(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 0), (117, 1), (113, 0)],
      [(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 0), (117, 1), (113, 1), (115, 0), (102, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 110, part 4: the colouring extends one of the listed partial colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 110 ≤ p → p ≤ 110 →
    (∃ F ∈ ([
      [(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 0), (117, 1), (113, 1), (115, 0), (102, 1)],
      [(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 0), (117, 1), (113, 1), (115, 1)],
      [(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 1), (94, 0)],
      [(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 1), (94, 1), (115, 0), (135, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1.H3 := by
  intro k1 k2 k3 k4 c p hlo hhi hc q1 q2 q3 q4 q5
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 1 := hq (116, 1) (by decide)
    have w112 : c 112 = 0 := hq (112, 0) (by decide)
    have w117 : c 117 = 1 := hq (117, 1) (by decide)
    rcases two (c 105) with w105 | w105
    · exact k1 c p hlo hhi ⟨[(118, 1), (116, 1), (112, 0), (117, 1), (105, 0)], by decide, by simp [w118, w116, w112, w117, w105]⟩ q1 q2 q3 q4 q5
    · rcases two (c 102) with w102 | w102
      · exact k1 c p hlo hhi ⟨[(118, 1), (116, 1), (112, 0), (117, 1), (105, 1), (102, 0)], by decide, by simp [w118, w116, w112, w117, w105, w102]⟩ q1 q2 q3 q4 q5
      · rcases two (c 99) with w99 | w99
        · exact k1 c p hlo hhi ⟨[(118, 1), (116, 1), (112, 0), (117, 1), (105, 1), (102, 1), (99, 0)], by decide, by simp [w118, w116, w112, w117, w105, w102, w99]⟩ q1 q2 q3 q4 q5
        · exact k2 c p hlo hhi ⟨[(118, 1), (116, 1), (112, 0), (117, 1), (105, 1), (102, 1), (99, 1)], by decide, by simp [w118, w116, w112, w117, w105, w102, w99]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 1 := hq (116, 1) (by decide)
    have w112 : c 112 = 1 := hq (112, 1) (by decide)
    have w130 : c 130 = 0 := hq (130, 0) (by decide)
    rcases two (c 132) with w132 | w132
    · exact k2 c p hlo hhi ⟨[(118, 1), (116, 1), (112, 1), (130, 0), (132, 0)], by decide, by simp [w118, w116, w112, w130, w132]⟩ q1 q2 q3 q4 q5
    · rcases two (c 117) with w117 | w117
      · exact k2 c p hlo hhi ⟨[(118, 1), (116, 1), (112, 1), (130, 0), (132, 1), (117, 0)], by decide, by simp [w118, w116, w112, w130, w132, w117]⟩ q1 q2 q3 q4 q5
      · rcases two (c 96) with w96 | w96
        · exact k2 c p hlo hhi ⟨[(118, 1), (116, 1), (112, 1), (130, 0), (132, 1), (117, 1), (96, 0)], by decide, by simp [w118, w116, w112, w130, w132, w117, w96]⟩ q1 q2 q3 q4 q5
        · rcases two (c 115) with w115 | w115
          · exact k2 c p hlo hhi ⟨[(118, 1), (116, 1), (112, 1), (130, 0), (132, 1), (117, 1), (96, 1), (115, 0)], by decide, by simp [w118, w116, w112, w130, w132, w117, w96, w115]⟩ q1 q2 q3 q4 q5
          · exact k3 c p hlo hhi ⟨[(118, 1), (116, 1), (112, 1), (130, 0), (132, 1), (117, 1), (96, 1), (115, 1)], by decide, by simp [w118, w116, w112, w130, w132, w117, w96, w115]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 1 := hq (116, 1) (by decide)
    have w112 : c 112 = 1 := hq (112, 1) (by decide)
    have w130 : c 130 = 1 := hq (130, 1) (by decide)
    have w106 : c 106 = 0 := hq (106, 0) (by decide)
    exact k3 c p hlo hhi ⟨[(118, 1), (116, 1), (112, 1), (130, 1), (106, 0)], by decide, by simp [w118, w116, w112, w130, w106]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 1 := hq (116, 1) (by decide)
    have w112 : c 112 = 1 := hq (112, 1) (by decide)
    have w130 : c 130 = 1 := hq (130, 1) (by decide)
    have w106 : c 106 = 1 := hq (106, 1) (by decide)
    have w100 : c 100 = 0 := hq (100, 0) (by decide)
    rcases two (c 117) with w117 | w117
    · exact k3 c p hlo hhi ⟨[(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 0), (117, 0)], by decide, by simp [w118, w116, w112, w130, w106, w100, w117]⟩ q1 q2 q3 q4 q5
    · rcases two (c 113) with w113 | w113
      · exact k3 c p hlo hhi ⟨[(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 0), (117, 1), (113, 0)], by decide, by simp [w118, w116, w112, w130, w106, w100, w117, w113]⟩ q1 q2 q3 q4 q5
      · rcases two (c 115) with w115 | w115
        · rcases two (c 102) with w102 | w102
          · exact k3 c p hlo hhi ⟨[(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 0), (117, 1), (113, 1), (115, 0), (102, 0)], by decide, by simp [w118, w116, w112, w130, w106, w100, w117, w113, w115, w102]⟩ q1 q2 q3 q4 q5
          · exact k4 c p hlo hhi ⟨[(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 0), (117, 1), (113, 1), (115, 0), (102, 1)], by decide, by simp [w118, w116, w112, w130, w106, w100, w117, w113, w115, w102]⟩ q1 q2 q3 q4 q5
        · exact k4 c p hlo hhi ⟨[(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 0), (117, 1), (113, 1), (115, 1)], by decide, by simp [w118, w116, w112, w130, w106, w100, w117, w113, w115]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 1 := hq (116, 1) (by decide)
    have w112 : c 112 = 1 := hq (112, 1) (by decide)
    have w130 : c 130 = 1 := hq (130, 1) (by decide)
    have w106 : c 106 = 1 := hq (106, 1) (by decide)
    have w100 : c 100 = 1 := hq (100, 1) (by decide)
    have w94 : c 94 = 0 := hq (94, 0) (by decide)
    exact k4 c p hlo hhi ⟨[(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 1), (94, 0)], by decide, by simp [w118, w116, w112, w130, w106, w100, w94]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 1 := hq (116, 1) (by decide)
    have w112 : c 112 = 1 := hq (112, 1) (by decide)
    have w130 : c 130 = 1 := hq (130, 1) (by decide)
    have w106 : c 106 = 1 := hq (106, 1) (by decide)
    have w100 : c 100 = 1 := hq (100, 1) (by decide)
    have w94 : c 94 = 1 := hq (94, 1) (by decide)
    have w115 : c 115 = 0 := hq (115, 0) (by decide)
    have w135 : c 135 = 0 := hq (135, 0) (by decide)
    exact k4 c p hlo hhi ⟨[(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 1), (94, 1), (115, 0), (135, 0)], by decide, by simp [w118, w116, w112, w130, w106, w100, w94, w115, w135]⟩ q1 q2 q3 q4 q5

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1
