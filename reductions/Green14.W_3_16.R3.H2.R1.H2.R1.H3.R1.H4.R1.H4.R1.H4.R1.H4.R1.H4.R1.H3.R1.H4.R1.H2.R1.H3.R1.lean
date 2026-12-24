import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/-! Split of the slice with innermost unequal reflection pair 112 into 4 groups of cubes of one refutation tree. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1

/-- The slice p = 112, part 1: the colouring extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 112 ≤ p → p ≤ 112 →
    (∃ F ∈ ([
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 1), (110, 1), (134, 1), (102, 1), (150, 1), (90, 1), (114, 1), (108, 1), (117, 1), (84, 1)],
      [(118, 1), (116, 1), (128, 1), (110, 0), (100, 0)],
      [(118, 1), (116, 1), (128, 1), (110, 0), (100, 1), (130, 0)],
      [(118, 1), (116, 1), (128, 1), (110, 0), (100, 1), (130, 1), (117, 0)],
      [(118, 1), (116, 1), (128, 1), (110, 0), (100, 1), (130, 1), (117, 1), (119, 0), (129, 0)],
      [(118, 1), (116, 1), (128, 1), (110, 0), (100, 1), (130, 1), (117, 1), (119, 0), (129, 1), (133, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 112, part 2: the colouring extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 112 ≤ p → p ≤ 112 →
    (∃ F ∈ ([
      [(118, 1), (116, 1), (128, 1), (110, 0), (100, 1), (130, 1), (117, 1), (119, 0), (129, 1), (133, 1)],
      [(118, 1), (116, 1), (128, 1), (110, 0), (100, 1), (130, 1), (117, 1), (119, 1)],
      [(118, 1), (116, 1), (128, 1), (110, 1), (132, 0), (119, 0), (98, 0), (138, 0)],
      [(118, 1), (116, 1), (128, 1), (110, 1), (132, 0), (119, 0), (98, 0), (138, 1), (131, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 112, part 3: the colouring extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 112 ≤ p → p ≤ 112 →
    (∃ F ∈ ([
      [(118, 1), (116, 1), (128, 1), (110, 1), (132, 0), (119, 0), (98, 0), (138, 1), (131, 1)],
      [(118, 1), (116, 1), (128, 1), (110, 1), (132, 0), (119, 0), (98, 1)],
      [(118, 1), (116, 1), (128, 1), (110, 1), (132, 0), (119, 1), (98, 0)],
      [(118, 1), (116, 1), (128, 1), (110, 1), (132, 0), (119, 1), (98, 1), (140, 0)],
      [(118, 1), (116, 1), (128, 1), (110, 1), (132, 0), (119, 1), (98, 1), (140, 1), (138, 0)],
      [(118, 1), (116, 1), (128, 1), (110, 1), (132, 0), (119, 1), (98, 1), (140, 1), (138, 1), (115, 0)],
      [(118, 1), (116, 1), (128, 1), (110, 1), (132, 0), (119, 1), (98, 1), (140, 1), (138, 1), (115, 1), (114, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 112, part 4: the colouring extends one of the listed partial colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 112 ≤ p → p ≤ 112 →
    (∃ F ∈ ([
      [(118, 1), (116, 1), (128, 1), (110, 1), (132, 0), (119, 1), (98, 1), (140, 1), (138, 1), (115, 1), (114, 1)],
      [(118, 1), (116, 1), (128, 1), (110, 1), (132, 1), (104, 0)],
      [(118, 1), (116, 1), (128, 1), (110, 1), (132, 1), (104, 1), (136, 0)],
      [(118, 1), (116, 1), (128, 1), (110, 1), (132, 1), (104, 1), (136, 1), (138, 0)],
      [(118, 1), (116, 1), (128, 1), (110, 1), (132, 1), (104, 1), (136, 1), (138, 1), (140, 0), (130, 0)],
      [(118, 1), (116, 1), (128, 1), (110, 1), (132, 1), (104, 1), (136, 1), (138, 1), (140, 0), (130, 1), (117, 0)],
      [(118, 1), (116, 1), (128, 1), (110, 1), (132, 1), (104, 1), (136, 1), (138, 1), (140, 0), (130, 1), (117, 1), (100, 0)],
      [(118, 1), (116, 1), (128, 1), (110, 1), (132, 1), (104, 1), (136, 1), (138, 1), (140, 0), (130, 1), (117, 1), (100, 1), (58, 0)],
      [(118, 1), (116, 1), (128, 1), (110, 1), (132, 1), (104, 1), (136, 1), (138, 1), (140, 0), (130, 1), (117, 1), (100, 1), (58, 1), (119, 0)],
      [(118, 1), (116, 1), (128, 1), (110, 1), (132, 1), (104, 1), (136, 1), (138, 1), (140, 0), (130, 1), (117, 1), (100, 1), (58, 1), (119, 1), (115, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro k1 k2 k3 k4 c p hlo hhi hc q1 q2 q3 q4 q5
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 1 := hq (116, 1) (by decide)
    have w128 : c 128 = 0 := hq (128, 0) (by decide)
    have w132 : c 132 = 1 := hq (132, 1) (by decide)
    have w138 : c 138 = 1 := hq (138, 1) (by decide)
    have w106 : c 106 = 1 := hq (106, 1) (by decide)
    have w110 : c 110 = 1 := hq (110, 1) (by decide)
    have w134 : c 134 = 1 := hq (134, 1) (by decide)
    have w102 : c 102 = 1 := hq (102, 1) (by decide)
    have w150 : c 150 = 1 := hq (150, 1) (by decide)
    have w90 : c 90 = 1 := hq (90, 1) (by decide)
    have w114 : c 114 = 1 := hq (114, 1) (by decide)
    have w108 : c 108 = 1 := hq (108, 1) (by decide)
    have w117 : c 117 = 1 := hq (117, 1) (by decide)
    have w84 : c 84 = 1 := hq (84, 1) (by decide)
    exact k1 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 1), (110, 1), (134, 1), (102, 1), (150, 1), (90, 1), (114, 1), (108, 1), (117, 1), (84, 1)], by decide, by simp [w118, w116, w128, w132, w138, w106, w110, w134, w102, w150, w90, w114, w108, w117, w84]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 1 := hq (116, 1) (by decide)
    have w128 : c 128 = 1 := hq (128, 1) (by decide)
    have w110 : c 110 = 0 := hq (110, 0) (by decide)
    rcases two (c 100) with w100 | w100
    · exact k1 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 1), (110, 0), (100, 0)], by decide, by simp [w118, w116, w128, w110, w100]⟩ q1 q2 q3 q4 q5
    · rcases two (c 130) with w130 | w130
      · exact k1 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 1), (110, 0), (100, 1), (130, 0)], by decide, by simp [w118, w116, w128, w110, w100, w130]⟩ q1 q2 q3 q4 q5
      · rcases two (c 117) with w117 | w117
        · exact k1 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 1), (110, 0), (100, 1), (130, 1), (117, 0)], by decide, by simp [w118, w116, w128, w110, w100, w130, w117]⟩ q1 q2 q3 q4 q5
        · rcases two (c 119) with w119 | w119
          · rcases two (c 129) with w129 | w129
            · exact k1 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 1), (110, 0), (100, 1), (130, 1), (117, 1), (119, 0), (129, 0)], by decide, by simp [w118, w116, w128, w110, w100, w130, w117, w119, w129]⟩ q1 q2 q3 q4 q5
            · rcases two (c 133) with w133 | w133
              · exact k1 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 1), (110, 0), (100, 1), (130, 1), (117, 1), (119, 0), (129, 1), (133, 0)], by decide, by simp [w118, w116, w128, w110, w100, w130, w117, w119, w129, w133]⟩ q1 q2 q3 q4 q5
              · exact k2 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 1), (110, 0), (100, 1), (130, 1), (117, 1), (119, 0), (129, 1), (133, 1)], by decide, by simp [w118, w116, w128, w110, w100, w130, w117, w119, w129, w133]⟩ q1 q2 q3 q4 q5
          · exact k2 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 1), (110, 0), (100, 1), (130, 1), (117, 1), (119, 1)], by decide, by simp [w118, w116, w128, w110, w100, w130, w117, w119]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 1 := hq (116, 1) (by decide)
    have w128 : c 128 = 1 := hq (128, 1) (by decide)
    have w110 : c 110 = 1 := hq (110, 1) (by decide)
    have w132 : c 132 = 0 := hq (132, 0) (by decide)
    rcases two (c 119) with w119 | w119
    · rcases two (c 98) with w98 | w98
      · rcases two (c 138) with w138 | w138
        · exact k2 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 1), (110, 1), (132, 0), (119, 0), (98, 0), (138, 0)], by decide, by simp [w118, w116, w128, w110, w132, w119, w98, w138]⟩ q1 q2 q3 q4 q5
        · rcases two (c 131) with w131 | w131
          · exact k2 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 1), (110, 1), (132, 0), (119, 0), (98, 0), (138, 1), (131, 0)], by decide, by simp [w118, w116, w128, w110, w132, w119, w98, w138, w131]⟩ q1 q2 q3 q4 q5
          · exact k3 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 1), (110, 1), (132, 0), (119, 0), (98, 0), (138, 1), (131, 1)], by decide, by simp [w118, w116, w128, w110, w132, w119, w98, w138, w131]⟩ q1 q2 q3 q4 q5
      · exact k3 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 1), (110, 1), (132, 0), (119, 0), (98, 1)], by decide, by simp [w118, w116, w128, w110, w132, w119, w98]⟩ q1 q2 q3 q4 q5
    · rcases two (c 98) with w98 | w98
      · exact k3 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 1), (110, 1), (132, 0), (119, 1), (98, 0)], by decide, by simp [w118, w116, w128, w110, w132, w119, w98]⟩ q1 q2 q3 q4 q5
      · rcases two (c 140) with w140 | w140
        · exact k3 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 1), (110, 1), (132, 0), (119, 1), (98, 1), (140, 0)], by decide, by simp [w118, w116, w128, w110, w132, w119, w98, w140]⟩ q1 q2 q3 q4 q5
        · rcases two (c 138) with w138 | w138
          · exact k3 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 1), (110, 1), (132, 0), (119, 1), (98, 1), (140, 1), (138, 0)], by decide, by simp [w118, w116, w128, w110, w132, w119, w98, w140, w138]⟩ q1 q2 q3 q4 q5
          · rcases two (c 115) with w115 | w115
            · exact k3 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 1), (110, 1), (132, 0), (119, 1), (98, 1), (140, 1), (138, 1), (115, 0)], by decide, by simp [w118, w116, w128, w110, w132, w119, w98, w140, w138, w115]⟩ q1 q2 q3 q4 q5
            · rcases two (c 114) with w114 | w114
              · exact k3 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 1), (110, 1), (132, 0), (119, 1), (98, 1), (140, 1), (138, 1), (115, 1), (114, 0)], by decide, by simp [w118, w116, w128, w110, w132, w119, w98, w140, w138, w115, w114]⟩ q1 q2 q3 q4 q5
              · exact k4 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 1), (110, 1), (132, 0), (119, 1), (98, 1), (140, 1), (138, 1), (115, 1), (114, 1)], by decide, by simp [w118, w116, w128, w110, w132, w119, w98, w140, w138, w115, w114]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 1 := hq (116, 1) (by decide)
    have w128 : c 128 = 1 := hq (128, 1) (by decide)
    have w110 : c 110 = 1 := hq (110, 1) (by decide)
    have w132 : c 132 = 1 := hq (132, 1) (by decide)
    have w104 : c 104 = 0 := hq (104, 0) (by decide)
    exact k4 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 1), (110, 1), (132, 1), (104, 0)], by decide, by simp [w118, w116, w128, w110, w132, w104]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 1 := hq (116, 1) (by decide)
    have w128 : c 128 = 1 := hq (128, 1) (by decide)
    have w110 : c 110 = 1 := hq (110, 1) (by decide)
    have w132 : c 132 = 1 := hq (132, 1) (by decide)
    have w104 : c 104 = 1 := hq (104, 1) (by decide)
    have w136 : c 136 = 0 := hq (136, 0) (by decide)
    exact k4 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 1), (110, 1), (132, 1), (104, 1), (136, 0)], by decide, by simp [w118, w116, w128, w110, w132, w104, w136]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 1 := hq (116, 1) (by decide)
    have w128 : c 128 = 1 := hq (128, 1) (by decide)
    have w110 : c 110 = 1 := hq (110, 1) (by decide)
    have w132 : c 132 = 1 := hq (132, 1) (by decide)
    have w104 : c 104 = 1 := hq (104, 1) (by decide)
    have w136 : c 136 = 1 := hq (136, 1) (by decide)
    have w138 : c 138 = 0 := hq (138, 0) (by decide)
    exact k4 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 1), (110, 1), (132, 1), (104, 1), (136, 1), (138, 0)], by decide, by simp [w118, w116, w128, w110, w132, w104, w136, w138]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 1 := hq (116, 1) (by decide)
    have w128 : c 128 = 1 := hq (128, 1) (by decide)
    have w110 : c 110 = 1 := hq (110, 1) (by decide)
    have w132 : c 132 = 1 := hq (132, 1) (by decide)
    have w104 : c 104 = 1 := hq (104, 1) (by decide)
    have w136 : c 136 = 1 := hq (136, 1) (by decide)
    have w138 : c 138 = 1 := hq (138, 1) (by decide)
    have w140 : c 140 = 0 := hq (140, 0) (by decide)
    have w130 : c 130 = 0 := hq (130, 0) (by decide)
    exact k4 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 1), (110, 1), (132, 1), (104, 1), (136, 1), (138, 1), (140, 0), (130, 0)], by decide, by simp [w118, w116, w128, w110, w132, w104, w136, w138, w140, w130]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 1 := hq (116, 1) (by decide)
    have w128 : c 128 = 1 := hq (128, 1) (by decide)
    have w110 : c 110 = 1 := hq (110, 1) (by decide)
    have w132 : c 132 = 1 := hq (132, 1) (by decide)
    have w104 : c 104 = 1 := hq (104, 1) (by decide)
    have w136 : c 136 = 1 := hq (136, 1) (by decide)
    have w138 : c 138 = 1 := hq (138, 1) (by decide)
    have w140 : c 140 = 0 := hq (140, 0) (by decide)
    have w130 : c 130 = 1 := hq (130, 1) (by decide)
    have w117 : c 117 = 0 := hq (117, 0) (by decide)
    exact k4 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 1), (110, 1), (132, 1), (104, 1), (136, 1), (138, 1), (140, 0), (130, 1), (117, 0)], by decide, by simp [w118, w116, w128, w110, w132, w104, w136, w138, w140, w130, w117]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 1 := hq (116, 1) (by decide)
    have w128 : c 128 = 1 := hq (128, 1) (by decide)
    have w110 : c 110 = 1 := hq (110, 1) (by decide)
    have w132 : c 132 = 1 := hq (132, 1) (by decide)
    have w104 : c 104 = 1 := hq (104, 1) (by decide)
    have w136 : c 136 = 1 := hq (136, 1) (by decide)
    have w138 : c 138 = 1 := hq (138, 1) (by decide)
    have w140 : c 140 = 0 := hq (140, 0) (by decide)
    have w130 : c 130 = 1 := hq (130, 1) (by decide)
    have w117 : c 117 = 1 := hq (117, 1) (by decide)
    have w100 : c 100 = 0 := hq (100, 0) (by decide)
    exact k4 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 1), (110, 1), (132, 1), (104, 1), (136, 1), (138, 1), (140, 0), (130, 1), (117, 1), (100, 0)], by decide, by simp [w118, w116, w128, w110, w132, w104, w136, w138, w140, w130, w117, w100]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 1 := hq (116, 1) (by decide)
    have w128 : c 128 = 1 := hq (128, 1) (by decide)
    have w110 : c 110 = 1 := hq (110, 1) (by decide)
    have w132 : c 132 = 1 := hq (132, 1) (by decide)
    have w104 : c 104 = 1 := hq (104, 1) (by decide)
    have w136 : c 136 = 1 := hq (136, 1) (by decide)
    have w138 : c 138 = 1 := hq (138, 1) (by decide)
    have w140 : c 140 = 0 := hq (140, 0) (by decide)
    have w130 : c 130 = 1 := hq (130, 1) (by decide)
    have w117 : c 117 = 1 := hq (117, 1) (by decide)
    have w100 : c 100 = 1 := hq (100, 1) (by decide)
    have w58 : c 58 = 0 := hq (58, 0) (by decide)
    exact k4 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 1), (110, 1), (132, 1), (104, 1), (136, 1), (138, 1), (140, 0), (130, 1), (117, 1), (100, 1), (58, 0)], by decide, by simp [w118, w116, w128, w110, w132, w104, w136, w138, w140, w130, w117, w100, w58]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 1 := hq (116, 1) (by decide)
    have w128 : c 128 = 1 := hq (128, 1) (by decide)
    have w110 : c 110 = 1 := hq (110, 1) (by decide)
    have w132 : c 132 = 1 := hq (132, 1) (by decide)
    have w104 : c 104 = 1 := hq (104, 1) (by decide)
    have w136 : c 136 = 1 := hq (136, 1) (by decide)
    have w138 : c 138 = 1 := hq (138, 1) (by decide)
    have w140 : c 140 = 0 := hq (140, 0) (by decide)
    have w130 : c 130 = 1 := hq (130, 1) (by decide)
    have w117 : c 117 = 1 := hq (117, 1) (by decide)
    have w100 : c 100 = 1 := hq (100, 1) (by decide)
    have w58 : c 58 = 1 := hq (58, 1) (by decide)
    have w119 : c 119 = 0 := hq (119, 0) (by decide)
    exact k4 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 1), (110, 1), (132, 1), (104, 1), (136, 1), (138, 1), (140, 0), (130, 1), (117, 1), (100, 1), (58, 1), (119, 0)], by decide, by simp [w118, w116, w128, w110, w132, w104, w136, w138, w140, w130, w117, w100, w58, w119]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 1 := hq (116, 1) (by decide)
    have w128 : c 128 = 1 := hq (128, 1) (by decide)
    have w110 : c 110 = 1 := hq (110, 1) (by decide)
    have w132 : c 132 = 1 := hq (132, 1) (by decide)
    have w104 : c 104 = 1 := hq (104, 1) (by decide)
    have w136 : c 136 = 1 := hq (136, 1) (by decide)
    have w138 : c 138 = 1 := hq (138, 1) (by decide)
    have w140 : c 140 = 0 := hq (140, 0) (by decide)
    have w130 : c 130 = 1 := hq (130, 1) (by decide)
    have w117 : c 117 = 1 := hq (117, 1) (by decide)
    have w100 : c 100 = 1 := hq (100, 1) (by decide)
    have w58 : c 58 = 1 := hq (58, 1) (by decide)
    have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w115 : c 115 = 0 := hq (115, 0) (by decide)
    exact k4 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 1), (110, 1), (132, 1), (104, 1), (136, 1), (138, 1), (140, 0), (130, 1), (117, 1), (100, 1), (58, 1), (119, 1), (115, 0)], by decide, by simp [w118, w116, w128, w110, w132, w104, w136, w138, w140, w130, w117, w100, w58, w119, w115]⟩ q1 q2 q3 q4 q5

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1
