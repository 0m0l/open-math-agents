import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
import Mathlib

/-! Split of the slice with innermost unequal reflection pair 112 into 4 groups of cubes of one refutation tree. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1

/-- The slice p = 112, part 1: the colouring extends one of the listed groups of fixed cells. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 112 ≤ p → p ≤ 112 →
    (∃ F ∈ ([
      [(118, 1), (116, 0), (129, 0), (138, 1), (110, 1), (106, 1)],
      [(118, 1), (116, 0), (129, 1), (133, 0)],
      [(118, 1), (116, 0), (129, 1), (133, 1), (141, 0)],
      [(118, 1), (116, 0), (129, 1), (133, 1), (141, 1), (149, 0), (93, 0)],
      [(118, 1), (116, 0), (129, 1), (133, 1), (141, 1), (149, 0), (93, 1), (117, 0)],
      [(118, 1), (116, 0), (129, 1), (133, 1), (141, 1), (149, 0), (93, 1), (117, 1), (113, 0)],
      [(118, 1), (116, 0), (129, 1), (133, 1), (141, 1), (149, 0), (93, 1), (117, 1), (113, 1), (105, 0)],
      [(118, 1), (116, 0), (129, 1), (133, 1), (141, 1), (149, 0), (93, 1), (117, 1), (113, 1), (105, 1), (89, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 112, part 2: the colouring extends one of the listed groups of fixed cells. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 112 ≤ p → p ≤ 112 →
    (∃ F ∈ ([
      [(118, 1), (116, 0), (129, 1), (133, 1), (141, 1), (149, 0), (93, 1), (117, 1), (113, 1), (105, 1), (89, 1)],
      [(118, 1), (116, 0), (129, 1), (133, 1), (141, 1), (149, 1), (153, 0)],
      [(118, 1), (116, 0), (129, 1), (133, 1), (141, 1), (149, 1), (153, 1), (117, 0)],
      [(118, 1), (116, 0), (129, 1), (133, 1), (141, 1), (149, 1), (153, 1), (117, 1), (113, 0)],
      [(118, 1), (116, 0), (129, 1), (133, 1), (141, 1), (149, 1), (153, 1), (117, 1), (113, 1), (137, 0)],
      [(118, 1), (116, 0), (129, 1), (133, 1), (141, 1), (149, 1), (153, 1), (117, 1), (113, 1), (137, 1), (105, 0)],
      [(118, 1), (116, 0), (129, 1), (133, 1), (141, 1), (149, 1), (153, 1), (117, 1), (113, 1), (137, 1), (105, 1), (145, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 112, part 3: the colouring extends one of the listed groups of fixed cells. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 112 ≤ p → p ≤ 112 →
    (∃ F ∈ ([
      [(118, 1), (116, 0), (129, 1), (133, 1), (141, 1), (149, 1), (153, 1), (117, 1), (113, 1), (137, 1), (105, 1), (145, 1)],
      [(118, 1), (116, 1), (128, 0), (132, 0), (148, 0)],
      [(118, 1), (116, 1), (128, 0), (132, 0), (148, 1), (154, 0)],
      [(118, 1), (116, 1), (128, 0), (132, 0), (148, 1), (154, 1), (142, 0)],
      [(118, 1), (116, 1), (128, 0), (132, 0), (148, 1), (154, 1), (142, 1), (133, 0)],
      [(118, 1), (116, 1), (128, 0), (132, 0), (148, 1), (154, 1), (142, 1), (133, 1), (139, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 112, part 4: the colouring extends one of the listed groups of fixed cells. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 112 ≤ p → p ≤ 112 →
    (∃ F ∈ ([
      [(118, 1), (116, 1), (128, 0), (132, 0), (148, 1), (154, 1), (142, 1), (133, 1), (139, 1)],
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 0), (106, 0)],
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 0), (106, 1), (134, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro k1 k2 k3 k4 c p hlo hhi hc q1 q2 q3 q4 q5
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 0 := hq (116, 0) (by decide)
    have w129 : c 129 = 0 := hq (129, 0) (by decide)
    have w138 : c 138 = 1 := hq (138, 1) (by decide)
    have w110 : c 110 = 1 := hq (110, 1) (by decide)
    have w106 : c 106 = 1 := hq (106, 1) (by decide)
    exact k1 c p hlo hhi ⟨[(118, 1), (116, 0), (129, 0), (138, 1), (110, 1), (106, 1)], by decide, by simp [w118, w116, w129, w138, w110, w106]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 0 := hq (116, 0) (by decide)
    have w129 : c 129 = 1 := hq (129, 1) (by decide)
    rcases two (c 133) with w133 | w133
    · exact k1 c p hlo hhi ⟨[(118, 1), (116, 0), (129, 1), (133, 0)], by decide, by simp [w118, w116, w129, w133]⟩ q1 q2 q3 q4 q5
    · rcases two (c 141) with w141 | w141
      · exact k1 c p hlo hhi ⟨[(118, 1), (116, 0), (129, 1), (133, 1), (141, 0)], by decide, by simp [w118, w116, w129, w133, w141]⟩ q1 q2 q3 q4 q5
      · rcases two (c 149) with w149 | w149
        · rcases two (c 93) with w93 | w93
          · exact k1 c p hlo hhi ⟨[(118, 1), (116, 0), (129, 1), (133, 1), (141, 1), (149, 0), (93, 0)], by decide, by simp [w118, w116, w129, w133, w141, w149, w93]⟩ q1 q2 q3 q4 q5
          · rcases two (c 117) with w117 | w117
            · exact k1 c p hlo hhi ⟨[(118, 1), (116, 0), (129, 1), (133, 1), (141, 1), (149, 0), (93, 1), (117, 0)], by decide, by simp [w118, w116, w129, w133, w141, w149, w93, w117]⟩ q1 q2 q3 q4 q5
            · rcases two (c 113) with w113 | w113
              · exact k1 c p hlo hhi ⟨[(118, 1), (116, 0), (129, 1), (133, 1), (141, 1), (149, 0), (93, 1), (117, 1), (113, 0)], by decide, by simp [w118, w116, w129, w133, w141, w149, w93, w117, w113]⟩ q1 q2 q3 q4 q5
              · rcases two (c 105) with w105 | w105
                · exact k1 c p hlo hhi ⟨[(118, 1), (116, 0), (129, 1), (133, 1), (141, 1), (149, 0), (93, 1), (117, 1), (113, 1), (105, 0)], by decide, by simp [w118, w116, w129, w133, w141, w149, w93, w117, w113, w105]⟩ q1 q2 q3 q4 q5
                · rcases two (c 89) with w89 | w89
                  · exact k1 c p hlo hhi ⟨[(118, 1), (116, 0), (129, 1), (133, 1), (141, 1), (149, 0), (93, 1), (117, 1), (113, 1), (105, 1), (89, 0)], by decide, by simp [w118, w116, w129, w133, w141, w149, w93, w117, w113, w105, w89]⟩ q1 q2 q3 q4 q5
                  · exact k2 c p hlo hhi ⟨[(118, 1), (116, 0), (129, 1), (133, 1), (141, 1), (149, 0), (93, 1), (117, 1), (113, 1), (105, 1), (89, 1)], by decide, by simp [w118, w116, w129, w133, w141, w149, w93, w117, w113, w105, w89]⟩ q1 q2 q3 q4 q5
        · rcases two (c 153) with w153 | w153
          · exact k2 c p hlo hhi ⟨[(118, 1), (116, 0), (129, 1), (133, 1), (141, 1), (149, 1), (153, 0)], by decide, by simp [w118, w116, w129, w133, w141, w149, w153]⟩ q1 q2 q3 q4 q5
          · rcases two (c 117) with w117 | w117
            · exact k2 c p hlo hhi ⟨[(118, 1), (116, 0), (129, 1), (133, 1), (141, 1), (149, 1), (153, 1), (117, 0)], by decide, by simp [w118, w116, w129, w133, w141, w149, w153, w117]⟩ q1 q2 q3 q4 q5
            · rcases two (c 113) with w113 | w113
              · exact k2 c p hlo hhi ⟨[(118, 1), (116, 0), (129, 1), (133, 1), (141, 1), (149, 1), (153, 1), (117, 1), (113, 0)], by decide, by simp [w118, w116, w129, w133, w141, w149, w153, w117, w113]⟩ q1 q2 q3 q4 q5
              · rcases two (c 137) with w137 | w137
                · exact k2 c p hlo hhi ⟨[(118, 1), (116, 0), (129, 1), (133, 1), (141, 1), (149, 1), (153, 1), (117, 1), (113, 1), (137, 0)], by decide, by simp [w118, w116, w129, w133, w141, w149, w153, w117, w113, w137]⟩ q1 q2 q3 q4 q5
                · rcases two (c 105) with w105 | w105
                  · exact k2 c p hlo hhi ⟨[(118, 1), (116, 0), (129, 1), (133, 1), (141, 1), (149, 1), (153, 1), (117, 1), (113, 1), (137, 1), (105, 0)], by decide, by simp [w118, w116, w129, w133, w141, w149, w153, w117, w113, w137, w105]⟩ q1 q2 q3 q4 q5
                  · rcases two (c 145) with w145 | w145
                    · exact k2 c p hlo hhi ⟨[(118, 1), (116, 0), (129, 1), (133, 1), (141, 1), (149, 1), (153, 1), (117, 1), (113, 1), (137, 1), (105, 1), (145, 0)], by decide, by simp [w118, w116, w129, w133, w141, w149, w153, w117, w113, w137, w105, w145]⟩ q1 q2 q3 q4 q5
                    · exact k3 c p hlo hhi ⟨[(118, 1), (116, 0), (129, 1), (133, 1), (141, 1), (149, 1), (153, 1), (117, 1), (113, 1), (137, 1), (105, 1), (145, 1)], by decide, by simp [w118, w116, w129, w133, w141, w149, w153, w117, w113, w137, w105, w145]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 1 := hq (116, 1) (by decide)
    have w128 : c 128 = 0 := hq (128, 0) (by decide)
    have w132 : c 132 = 0 := hq (132, 0) (by decide)
    rcases two (c 148) with w148 | w148
    · exact k3 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 0), (148, 0)], by decide, by simp [w118, w116, w128, w132, w148]⟩ q1 q2 q3 q4 q5
    · rcases two (c 154) with w154 | w154
      · exact k3 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 0), (148, 1), (154, 0)], by decide, by simp [w118, w116, w128, w132, w148, w154]⟩ q1 q2 q3 q4 q5
      · rcases two (c 142) with w142 | w142
        · exact k3 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 0), (148, 1), (154, 1), (142, 0)], by decide, by simp [w118, w116, w128, w132, w148, w154, w142]⟩ q1 q2 q3 q4 q5
        · rcases two (c 133) with w133 | w133
          · exact k3 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 0), (148, 1), (154, 1), (142, 1), (133, 0)], by decide, by simp [w118, w116, w128, w132, w148, w154, w142, w133]⟩ q1 q2 q3 q4 q5
          · rcases two (c 139) with w139 | w139
            · exact k3 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 0), (148, 1), (154, 1), (142, 1), (133, 1), (139, 0)], by decide, by simp [w118, w116, w128, w132, w148, w154, w142, w133, w139]⟩ q1 q2 q3 q4 q5
            · exact k4 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 0), (148, 1), (154, 1), (142, 1), (133, 1), (139, 1)], by decide, by simp [w118, w116, w128, w132, w148, w154, w142, w133, w139]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 1 := hq (116, 1) (by decide)
    have w128 : c 128 = 0 := hq (128, 0) (by decide)
    have w132 : c 132 = 1 := hq (132, 1) (by decide)
    have w138 : c 138 = 0 := hq (138, 0) (by decide)
    have w106 : c 106 = 0 := hq (106, 0) (by decide)
    exact k4 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 0), (106, 0)], by decide, by simp [w118, w116, w128, w132, w138, w106]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 1 := hq (116, 1) (by decide)
    have w128 : c 128 = 0 := hq (128, 0) (by decide)
    have w132 : c 132 = 1 := hq (132, 1) (by decide)
    have w138 : c 138 = 0 := hq (138, 0) (by decide)
    have w106 : c 106 = 1 := hq (106, 1) (by decide)
    have w134 : c 134 = 0 := hq (134, 0) (by decide)
    exact k4 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 0), (106, 1), (134, 0)], by decide, by simp [w118, w116, w128, w132, w138, w106, w134]⟩ q1 q2 q3 q4 q5

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
