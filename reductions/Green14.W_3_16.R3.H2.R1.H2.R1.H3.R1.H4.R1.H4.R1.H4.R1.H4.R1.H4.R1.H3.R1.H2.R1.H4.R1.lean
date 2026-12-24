import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-! Split of the slice with innermost unequal reflection pair 109 into 4 groups of cubes of one refutation tree. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1

/-- The slice p = 109, part 1: the colouring extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 109 ≤ p → p ≤ 109 →
    (∃ F ∈ ([
      [(119, 1), (115, 1), (117, 1), (111, 1), (133, 1), (105, 1), (137, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 109, part 2: the colouring extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 109 ≤ p → p ≤ 109 →
    (∃ F ∈ ([
      [(119, 1), (115, 1), (117, 1), (111, 1), (133, 1), (105, 1), (137, 1), (141, 0)],
      [(119, 1), (115, 1), (117, 1), (111, 1), (133, 1), (105, 1), (137, 1), (141, 1), (116, 0)],
      [(119, 1), (115, 1), (117, 1), (111, 1), (133, 1), (105, 1), (137, 1), (141, 1), (116, 1), (118, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 109, part 3: the colouring extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 109 ≤ p → p ≤ 109 →
    (∃ F ∈ ([
      [(119, 1), (115, 1), (117, 1), (111, 1), (133, 1), (105, 1), (137, 1), (141, 1), (116, 1), (118, 1), (114, 0)],
      [(119, 1), (115, 1), (117, 1), (111, 1), (133, 1), (105, 1), (137, 1), (141, 1), (116, 1), (118, 1), (114, 1), (145, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 109, part 4: the colouring extends one of the listed partial colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 109 ≤ p → p ≤ 109 →
    (∃ F ∈ ([
      [(119, 1), (115, 1), (117, 1), (111, 1), (133, 1), (105, 1), (137, 1), (141, 1), (116, 1), (118, 1), (114, 1), (145, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.H4 := by
  intro k1 k2 k3 k4 c p hlo hhi hc q1 q2 q3 q4 q5
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w115 : c 115 = 1 := hq (115, 1) (by decide)
    have w117 : c 117 = 1 := hq (117, 1) (by decide)
    have w111 : c 111 = 1 := hq (111, 1) (by decide)
    have w133 : c 133 = 1 := hq (133, 1) (by decide)
    have w105 : c 105 = 1 := hq (105, 1) (by decide)
    rcases two (c 137) with w137 | w137
    · exact k1 c p hlo hhi ⟨[(119, 1), (115, 1), (117, 1), (111, 1), (133, 1), (105, 1), (137, 0)], by decide, by simp [w119, w115, w117, w111, w133, w105, w137]⟩ q1 q2 q3 q4 q5
    · rcases two (c 141) with w141 | w141
      · exact k2 c p hlo hhi ⟨[(119, 1), (115, 1), (117, 1), (111, 1), (133, 1), (105, 1), (137, 1), (141, 0)], by decide, by simp [w119, w115, w117, w111, w133, w105, w137, w141]⟩ q1 q2 q3 q4 q5
      · rcases two (c 116) with w116 | w116
        · exact k2 c p hlo hhi ⟨[(119, 1), (115, 1), (117, 1), (111, 1), (133, 1), (105, 1), (137, 1), (141, 1), (116, 0)], by decide, by simp [w119, w115, w117, w111, w133, w105, w137, w141, w116]⟩ q1 q2 q3 q4 q5
        · rcases two (c 118) with w118 | w118
          · exact k2 c p hlo hhi ⟨[(119, 1), (115, 1), (117, 1), (111, 1), (133, 1), (105, 1), (137, 1), (141, 1), (116, 1), (118, 0)], by decide, by simp [w119, w115, w117, w111, w133, w105, w137, w141, w116, w118]⟩ q1 q2 q3 q4 q5
          · rcases two (c 114) with w114 | w114
            · exact k3 c p hlo hhi ⟨[(119, 1), (115, 1), (117, 1), (111, 1), (133, 1), (105, 1), (137, 1), (141, 1), (116, 1), (118, 1), (114, 0)], by decide, by simp [w119, w115, w117, w111, w133, w105, w137, w141, w116, w118, w114]⟩ q1 q2 q3 q4 q5
            · rcases two (c 145) with w145 | w145
              · exact k3 c p hlo hhi ⟨[(119, 1), (115, 1), (117, 1), (111, 1), (133, 1), (105, 1), (137, 1), (141, 1), (116, 1), (118, 1), (114, 1), (145, 0)], by decide, by simp [w119, w115, w117, w111, w133, w105, w137, w141, w116, w118, w114, w145]⟩ q1 q2 q3 q4 q5
              · exact k4 c p hlo hhi ⟨[(119, 1), (115, 1), (117, 1), (111, 1), (133, 1), (105, 1), (137, 1), (141, 1), (116, 1), (118, 1), (114, 1), (145, 1)], by decide, by simp [w119, w115, w117, w111, w133, w105, w137, w141, w116, w118, w114, w145]⟩ q1 q2 q3 q4 q5

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1
