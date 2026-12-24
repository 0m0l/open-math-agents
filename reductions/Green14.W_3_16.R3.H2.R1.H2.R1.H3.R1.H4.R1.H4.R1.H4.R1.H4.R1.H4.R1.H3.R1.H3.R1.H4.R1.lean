import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/-! Split of the slice with innermost unequal reflection pair 110 into 3 groups of cubes of one refutation tree. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1

/-- The slice p = 110, part 1: the colouring extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 110 ≤ p → p ≤ 110 →
    (∃ F ∈ ([
      [(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 1), (94, 1), (115, 0), (135, 1)],
      [(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 1), (94, 1), (115, 1), (109, 0), (119, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 110, part 2: the colouring extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 110 ≤ p → p ≤ 110 →
    (∃ F ∈ ([
      [(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 1), (94, 1), (115, 1), (109, 0), (119, 1)],
      [(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 1), (94, 1), (115, 1), (109, 1), (103, 0)],
      [(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 1), (94, 1), (115, 1), (109, 1), (103, 1), (97, 0), (136, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 110, part 3: the colouring extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 110 ≤ p → p ≤ 110 →
    (∃ F ∈ ([
      [(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 1), (94, 1), (115, 1), (109, 1), (103, 1), (97, 0), (136, 1)],
      [(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 1), (94, 1), (115, 1), (109, 1), (103, 1), (97, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1.H4 := by
  intro k1 k2 k3 c p hlo hhi hc q1 q2 q3 q4 q5
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 1 := hq (116, 1) (by decide)
    have w112 : c 112 = 1 := hq (112, 1) (by decide)
    have w130 : c 130 = 1 := hq (130, 1) (by decide)
    have w106 : c 106 = 1 := hq (106, 1) (by decide)
    have w100 : c 100 = 1 := hq (100, 1) (by decide)
    have w94 : c 94 = 1 := hq (94, 1) (by decide)
    have w115 : c 115 = 0 := hq (115, 0) (by decide)
    have w135 : c 135 = 1 := hq (135, 1) (by decide)
    exact k1 c p hlo hhi ⟨[(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 1), (94, 1), (115, 0), (135, 1)], by decide, by simp [w118, w116, w112, w130, w106, w100, w94, w115, w135]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 1 := hq (116, 1) (by decide)
    have w112 : c 112 = 1 := hq (112, 1) (by decide)
    have w130 : c 130 = 1 := hq (130, 1) (by decide)
    have w106 : c 106 = 1 := hq (106, 1) (by decide)
    have w100 : c 100 = 1 := hq (100, 1) (by decide)
    have w94 : c 94 = 1 := hq (94, 1) (by decide)
    have w115 : c 115 = 1 := hq (115, 1) (by decide)
    rcases two (c 109) with w109 | w109
    · rcases two (c 119) with w119 | w119
      · exact k1 c p hlo hhi ⟨[(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 1), (94, 1), (115, 1), (109, 0), (119, 0)], by decide, by simp [w118, w116, w112, w130, w106, w100, w94, w115, w109, w119]⟩ q1 q2 q3 q4 q5
      · exact k2 c p hlo hhi ⟨[(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 1), (94, 1), (115, 1), (109, 0), (119, 1)], by decide, by simp [w118, w116, w112, w130, w106, w100, w94, w115, w109, w119]⟩ q1 q2 q3 q4 q5
    · rcases two (c 103) with w103 | w103
      · exact k2 c p hlo hhi ⟨[(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 1), (94, 1), (115, 1), (109, 1), (103, 0)], by decide, by simp [w118, w116, w112, w130, w106, w100, w94, w115, w109, w103]⟩ q1 q2 q3 q4 q5
      · rcases two (c 97) with w97 | w97
        · rcases two (c 136) with w136 | w136
          · exact k2 c p hlo hhi ⟨[(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 1), (94, 1), (115, 1), (109, 1), (103, 1), (97, 0), (136, 0)], by decide, by simp [w118, w116, w112, w130, w106, w100, w94, w115, w109, w103, w97, w136]⟩ q1 q2 q3 q4 q5
          · exact k3 c p hlo hhi ⟨[(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 1), (94, 1), (115, 1), (109, 1), (103, 1), (97, 0), (136, 1)], by decide, by simp [w118, w116, w112, w130, w106, w100, w94, w115, w109, w103, w97, w136]⟩ q1 q2 q3 q4 q5
        · exact k3 c p hlo hhi ⟨[(118, 1), (116, 1), (112, 1), (130, 1), (106, 1), (100, 1), (94, 1), (115, 1), (109, 1), (103, 1), (97, 1)], by decide, by simp [w118, w116, w112, w130, w106, w100, w94, w115, w109, w103, w97]⟩ q1 q2 q3 q4 q5

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1
