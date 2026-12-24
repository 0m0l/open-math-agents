import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/-! Split of the slice with innermost unequal reflection pair 112 into 4 groups of cubes of one refutation tree. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1

/-- The slice p = 112, part 1: the colouring extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 112 ≤ p → p ≤ 112 →
    (∃ F ∈ ([
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 0), (108, 1)],
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 1), (110, 0), (117, 0)],
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 1), (110, 0), (117, 1), (129, 0), (90, 0), (113, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 112, part 2: the colouring extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 112 ≤ p → p ≤ 112 →
    (∃ F ∈ ([
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 1), (110, 0), (117, 1), (129, 0), (90, 0), (113, 1)],
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 1), (110, 0), (117, 1), (129, 0), (90, 1)],
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 1), (110, 0), (117, 1), (129, 1)],
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 1), (110, 1), (134, 0), (114, 0), (111, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 112, part 3: the colouring extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 112 ≤ p → p ≤ 112 →
    (∃ F ∈ ([
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 1), (110, 1), (134, 0), (114, 0), (111, 1)],
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 1), (110, 1), (134, 0), (114, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 112, part 4: the colouring extends one of the listed partial colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 112 ≤ p → p ≤ 112 →
    (∃ F ∈ ([
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 1), (110, 1), (134, 1), (102, 0)],
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 1), (110, 1), (134, 1), (102, 1), (150, 0)],
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 1), (110, 1), (134, 1), (102, 1), (150, 1), (90, 0)],
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 1), (110, 1), (134, 1), (102, 1), (150, 1), (90, 1), (114, 0)],
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 1), (110, 1), (134, 1), (102, 1), (150, 1), (90, 1), (114, 1), (108, 0)],
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 1), (110, 1), (134, 1), (102, 1), (150, 1), (90, 1), (114, 1), (108, 1), (117, 0)],
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 1), (110, 1), (134, 1), (102, 1), (150, 1), (90, 1), (114, 1), (108, 1), (117, 1), (84, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro k1 k2 k3 k4 c p hlo hhi hc q1 q2 q3 q4 q5
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 1 := hq (116, 1) (by decide)
    have w128 : c 128 = 0 := hq (128, 0) (by decide)
    have w132 : c 132 = 1 := hq (132, 1) (by decide)
    have w138 : c 138 = 1 := hq (138, 1) (by decide)
    have w106 : c 106 = 0 := hq (106, 0) (by decide)
    have w108 : c 108 = 1 := hq (108, 1) (by decide)
    exact k1 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 0), (108, 1)], by decide, by simp [w118, w116, w128, w132, w138, w106, w108]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 1 := hq (116, 1) (by decide)
    have w128 : c 128 = 0 := hq (128, 0) (by decide)
    have w132 : c 132 = 1 := hq (132, 1) (by decide)
    have w138 : c 138 = 1 := hq (138, 1) (by decide)
    have w106 : c 106 = 1 := hq (106, 1) (by decide)
    have w110 : c 110 = 0 := hq (110, 0) (by decide)
    rcases two (c 117) with w117 | w117
    · exact k1 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 1), (110, 0), (117, 0)], by decide, by simp [w118, w116, w128, w132, w138, w106, w110, w117]⟩ q1 q2 q3 q4 q5
    · rcases two (c 129) with w129 | w129
      · rcases two (c 90) with w90 | w90
        · rcases two (c 113) with w113 | w113
          · exact k1 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 1), (110, 0), (117, 1), (129, 0), (90, 0), (113, 0)], by decide, by simp [w118, w116, w128, w132, w138, w106, w110, w117, w129, w90, w113]⟩ q1 q2 q3 q4 q5
          · exact k2 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 1), (110, 0), (117, 1), (129, 0), (90, 0), (113, 1)], by decide, by simp [w118, w116, w128, w132, w138, w106, w110, w117, w129, w90, w113]⟩ q1 q2 q3 q4 q5
        · exact k2 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 1), (110, 0), (117, 1), (129, 0), (90, 1)], by decide, by simp [w118, w116, w128, w132, w138, w106, w110, w117, w129, w90]⟩ q1 q2 q3 q4 q5
      · exact k2 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 1), (110, 0), (117, 1), (129, 1)], by decide, by simp [w118, w116, w128, w132, w138, w106, w110, w117, w129]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 1 := hq (116, 1) (by decide)
    have w128 : c 128 = 0 := hq (128, 0) (by decide)
    have w132 : c 132 = 1 := hq (132, 1) (by decide)
    have w138 : c 138 = 1 := hq (138, 1) (by decide)
    have w106 : c 106 = 1 := hq (106, 1) (by decide)
    have w110 : c 110 = 1 := hq (110, 1) (by decide)
    have w134 : c 134 = 0 := hq (134, 0) (by decide)
    rcases two (c 114) with w114 | w114
    · rcases two (c 111) with w111 | w111
      · exact k2 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 1), (110, 1), (134, 0), (114, 0), (111, 0)], by decide, by simp [w118, w116, w128, w132, w138, w106, w110, w134, w114, w111]⟩ q1 q2 q3 q4 q5
      · exact k3 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 1), (110, 1), (134, 0), (114, 0), (111, 1)], by decide, by simp [w118, w116, w128, w132, w138, w106, w110, w134, w114, w111]⟩ q1 q2 q3 q4 q5
    · exact k3 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 1), (110, 1), (134, 0), (114, 1)], by decide, by simp [w118, w116, w128, w132, w138, w106, w110, w134, w114]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 1 := hq (116, 1) (by decide)
    have w128 : c 128 = 0 := hq (128, 0) (by decide)
    have w132 : c 132 = 1 := hq (132, 1) (by decide)
    have w138 : c 138 = 1 := hq (138, 1) (by decide)
    have w106 : c 106 = 1 := hq (106, 1) (by decide)
    have w110 : c 110 = 1 := hq (110, 1) (by decide)
    have w134 : c 134 = 1 := hq (134, 1) (by decide)
    have w102 : c 102 = 0 := hq (102, 0) (by decide)
    exact k4 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 1), (110, 1), (134, 1), (102, 0)], by decide, by simp [w118, w116, w128, w132, w138, w106, w110, w134, w102]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 1 := hq (116, 1) (by decide)
    have w128 : c 128 = 0 := hq (128, 0) (by decide)
    have w132 : c 132 = 1 := hq (132, 1) (by decide)
    have w138 : c 138 = 1 := hq (138, 1) (by decide)
    have w106 : c 106 = 1 := hq (106, 1) (by decide)
    have w110 : c 110 = 1 := hq (110, 1) (by decide)
    have w134 : c 134 = 1 := hq (134, 1) (by decide)
    have w102 : c 102 = 1 := hq (102, 1) (by decide)
    have w150 : c 150 = 0 := hq (150, 0) (by decide)
    exact k4 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 1), (110, 1), (134, 1), (102, 1), (150, 0)], by decide, by simp [w118, w116, w128, w132, w138, w106, w110, w134, w102, w150]⟩ q1 q2 q3 q4 q5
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
    have w90 : c 90 = 0 := hq (90, 0) (by decide)
    exact k4 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 1), (110, 1), (134, 1), (102, 1), (150, 1), (90, 0)], by decide, by simp [w118, w116, w128, w132, w138, w106, w110, w134, w102, w150, w90]⟩ q1 q2 q3 q4 q5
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
    have w114 : c 114 = 0 := hq (114, 0) (by decide)
    exact k4 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 1), (110, 1), (134, 1), (102, 1), (150, 1), (90, 1), (114, 0)], by decide, by simp [w118, w116, w128, w132, w138, w106, w110, w134, w102, w150, w90, w114]⟩ q1 q2 q3 q4 q5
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
    have w108 : c 108 = 0 := hq (108, 0) (by decide)
    exact k4 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 1), (110, 1), (134, 1), (102, 1), (150, 1), (90, 1), (114, 1), (108, 0)], by decide, by simp [w118, w116, w128, w132, w138, w106, w110, w134, w102, w150, w90, w114, w108]⟩ q1 q2 q3 q4 q5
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
    have w117 : c 117 = 0 := hq (117, 0) (by decide)
    exact k4 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 1), (110, 1), (134, 1), (102, 1), (150, 1), (90, 1), (114, 1), (108, 1), (117, 0)], by decide, by simp [w118, w116, w128, w132, w138, w106, w110, w134, w102, w150, w90, w114, w108, w117]⟩ q1 q2 q3 q4 q5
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
    have w84 : c 84 = 0 := hq (84, 0) (by decide)
    exact k4 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 1), (110, 1), (134, 1), (102, 1), (150, 1), (90, 1), (114, 1), (108, 1), (117, 1), (84, 0)], by decide, by simp [w118, w116, w128, w132, w138, w106, w110, w134, w102, w150, w90, w114, w108, w117, w84]⟩ q1 q2 q3 q4 q5

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1
