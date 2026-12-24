import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/-! Split of the slice with innermost unequal reflection pair 112 into 4 groups of cubes of one refutation tree. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

/-- The slice p = 112, part 1: the colouring extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 112 ≤ p → p ≤ 112 →
    (∃ F ∈ ([
      [(118, 0), (116, 0)],
      [(118, 0), (116, 1), (110, 0)],
      [(118, 0), (116, 1), (110, 1), (104, 0)],
      [(118, 0), (116, 1), (110, 1), (104, 1), (95, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 112, part 2: the colouring extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 112 ≤ p → p ≤ 112 →
    (∃ F ∈ ([
      [(118, 0), (116, 1), (110, 1), (104, 1), (95, 1)],
      [(118, 1), (116, 0), (129, 0), (138, 0)],
      [(118, 1), (116, 0), (129, 0), (138, 1), (110, 0)],
      [(118, 1), (116, 0), (129, 0), (138, 1), (110, 1), (106, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 112, part 3: the colouring extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 112 ≤ p → p ≤ 112 →
    (∃ F ∈ ([
      [(118, 1), (116, 0), (129, 0), (138, 1), (110, 1), (106, 1)],
      [(118, 1), (116, 0), (129, 1)],
      [(118, 1), (116, 1), (128, 0), (132, 0)],
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 0), (106, 0)],
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 0), (106, 1), (134, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 112, part 4: the colouring extends one of the listed partial colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 112 ≤ p → p ≤ 112 →
    (∃ F ∈ ([
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 0), (106, 1), (134, 1)],
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 0), (108, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro k1 k2 k3 k4 c p hlo hhi hc q1 q2 q3 q4 q5
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · have w118 : c 118 = 0 := hq (118, 0) (by decide)
    rcases two (c 116) with w116 | w116
    · exact k1 c p hlo hhi ⟨[(118, 0), (116, 0)], by decide, by simp [w118, w116]⟩ q1 q2 q3 q4 q5
    · rcases two (c 110) with w110 | w110
      · exact k1 c p hlo hhi ⟨[(118, 0), (116, 1), (110, 0)], by decide, by simp [w118, w116, w110]⟩ q1 q2 q3 q4 q5
      · rcases two (c 104) with w104 | w104
        · exact k1 c p hlo hhi ⟨[(118, 0), (116, 1), (110, 1), (104, 0)], by decide, by simp [w118, w116, w110, w104]⟩ q1 q2 q3 q4 q5
        · rcases two (c 95) with w95 | w95
          · exact k1 c p hlo hhi ⟨[(118, 0), (116, 1), (110, 1), (104, 1), (95, 0)], by decide, by simp [w118, w116, w110, w104, w95]⟩ q1 q2 q3 q4 q5
          · exact k2 c p hlo hhi ⟨[(118, 0), (116, 1), (110, 1), (104, 1), (95, 1)], by decide, by simp [w118, w116, w110, w104, w95]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 0 := hq (116, 0) (by decide)
    rcases two (c 129) with w129 | w129
    · rcases two (c 138) with w138 | w138
      · exact k2 c p hlo hhi ⟨[(118, 1), (116, 0), (129, 0), (138, 0)], by decide, by simp [w118, w116, w129, w138]⟩ q1 q2 q3 q4 q5
      · rcases two (c 110) with w110 | w110
        · exact k2 c p hlo hhi ⟨[(118, 1), (116, 0), (129, 0), (138, 1), (110, 0)], by decide, by simp [w118, w116, w129, w138, w110]⟩ q1 q2 q3 q4 q5
        · rcases two (c 106) with w106 | w106
          · exact k2 c p hlo hhi ⟨[(118, 1), (116, 0), (129, 0), (138, 1), (110, 1), (106, 0)], by decide, by simp [w118, w116, w129, w138, w110, w106]⟩ q1 q2 q3 q4 q5
          · exact k3 c p hlo hhi ⟨[(118, 1), (116, 0), (129, 0), (138, 1), (110, 1), (106, 1)], by decide, by simp [w118, w116, w129, w138, w110, w106]⟩ q1 q2 q3 q4 q5
    · exact k3 c p hlo hhi ⟨[(118, 1), (116, 0), (129, 1)], by decide, by simp [w118, w116, w129]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 1 := hq (116, 1) (by decide)
    have w128 : c 128 = 0 := hq (128, 0) (by decide)
    have w132 : c 132 = 0 := hq (132, 0) (by decide)
    exact k3 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 0)], by decide, by simp [w118, w116, w128, w132]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 1 := hq (116, 1) (by decide)
    have w128 : c 128 = 0 := hq (128, 0) (by decide)
    have w132 : c 132 = 1 := hq (132, 1) (by decide)
    have w138 : c 138 = 0 := hq (138, 0) (by decide)
    rcases two (c 106) with w106 | w106
    · exact k3 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 0), (106, 0)], by decide, by simp [w118, w116, w128, w132, w138, w106]⟩ q1 q2 q3 q4 q5
    · rcases two (c 134) with w134 | w134
      · exact k3 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 0), (106, 1), (134, 0)], by decide, by simp [w118, w116, w128, w132, w138, w106, w134]⟩ q1 q2 q3 q4 q5
      · exact k4 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 0), (106, 1), (134, 1)], by decide, by simp [w118, w116, w128, w132, w138, w106, w134]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 1 := hq (116, 1) (by decide)
    have w128 : c 128 = 0 := hq (128, 0) (by decide)
    have w132 : c 132 = 1 := hq (132, 1) (by decide)
    have w138 : c 138 = 1 := hq (138, 1) (by decide)
    have w106 : c 106 = 0 := hq (106, 0) (by decide)
    have w108 : c 108 = 0 := hq (108, 0) (by decide)
    exact k4 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 0), (108, 0)], by decide, by simp [w118, w116, w128, w132, w138, w106, w108]⟩ q1 q2 q3 q4 q5

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
