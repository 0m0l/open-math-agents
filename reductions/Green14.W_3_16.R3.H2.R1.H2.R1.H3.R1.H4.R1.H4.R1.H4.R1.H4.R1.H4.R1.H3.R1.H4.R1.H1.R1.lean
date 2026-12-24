import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1
import Mathlib

/-! Split of the slice with innermost unequal reflection pair 111 into 4 groups of cubes of one refutation tree. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1

/-- The slice p = 111, part 1: the colouring extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 111 ≤ p → p ≤ 111 →
    (∃ F ∈ ([
      [(119, 0), (109, 0)],
      [(119, 0), (109, 1), (106, 0)],
      [(119, 0), (109, 1), (106, 1), (130, 0), (100, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 111, part 2: the colouring extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 111 ≤ p → p ≤ 111 →
    (∃ F ∈ ([
      [(119, 0), (109, 1), (106, 1), (130, 0), (100, 1)],
      [(119, 0), (109, 1), (106, 1), (130, 1)],
      [(119, 1), (117, 0)],
      [(119, 1), (117, 1), (113, 0), (136, 0)],
      [(119, 1), (117, 1), (113, 0), (136, 1), (118, 0)],
      [(119, 1), (117, 1), (113, 0), (136, 1), (118, 1), (130, 0)],
      [(119, 1), (117, 1), (113, 0), (136, 1), (118, 1), (130, 1), (133, 0)],
      [(119, 1), (117, 1), (113, 0), (136, 1), (118, 1), (130, 1), (133, 1), (106, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 111, part 3: the colouring extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 111 ≤ p → p ≤ 111 →
    (∃ F ∈ ([
      [(119, 1), (117, 1), (113, 0), (136, 1), (118, 1), (130, 1), (133, 1), (106, 1)],
      [(119, 1), (117, 1), (113, 1), (131, 0)],
      [(119, 1), (117, 1), (113, 1), (131, 1), (107, 0)],
      [(119, 1), (117, 1), (113, 1), (131, 1), (107, 1), (137, 0)],
      [(119, 1), (117, 1), (113, 1), (131, 1), (107, 1), (137, 1), (101, 0)],
      [(119, 1), (117, 1), (113, 1), (131, 1), (107, 1), (137, 1), (101, 1), (116, 0), (134, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 111, part 4: the colouring extends one of the listed partial colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 111 ≤ p → p ≤ 111 →
    (∃ F ∈ ([
      [(119, 1), (117, 1), (113, 1), (131, 1), (107, 1), (137, 1), (101, 1), (116, 0), (134, 1)],
      [(119, 1), (117, 1), (113, 1), (131, 1), (107, 1), (137, 1), (101, 1), (116, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1.H1 := by
  intro k1 k2 k3 k4 c p hlo hhi q1 q2 q3 q4 q5
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  rcases two (c 119) with w119 | w119
  · rcases two (c 109) with w109 | w109
    · exact k1 c p hlo hhi ⟨[(119, 0), (109, 0)], by decide, by simp [w119, w109]⟩ q1 q2 q3 q4 q5
    · rcases two (c 106) with w106 | w106
      · exact k1 c p hlo hhi ⟨[(119, 0), (109, 1), (106, 0)], by decide, by simp [w119, w109, w106]⟩ q1 q2 q3 q4 q5
      · rcases two (c 130) with w130 | w130
        · rcases two (c 100) with w100 | w100
          · exact k1 c p hlo hhi ⟨[(119, 0), (109, 1), (106, 1), (130, 0), (100, 0)], by decide, by simp [w119, w109, w106, w130, w100]⟩ q1 q2 q3 q4 q5
          · exact k2 c p hlo hhi ⟨[(119, 0), (109, 1), (106, 1), (130, 0), (100, 1)], by decide, by simp [w119, w109, w106, w130, w100]⟩ q1 q2 q3 q4 q5
        · exact k2 c p hlo hhi ⟨[(119, 0), (109, 1), (106, 1), (130, 1)], by decide, by simp [w119, w109, w106, w130]⟩ q1 q2 q3 q4 q5
  · rcases two (c 117) with w117 | w117
    · exact k2 c p hlo hhi ⟨[(119, 1), (117, 0)], by decide, by simp [w119, w117]⟩ q1 q2 q3 q4 q5
    · rcases two (c 113) with w113 | w113
      · rcases two (c 136) with w136 | w136
        · exact k2 c p hlo hhi ⟨[(119, 1), (117, 1), (113, 0), (136, 0)], by decide, by simp [w119, w117, w113, w136]⟩ q1 q2 q3 q4 q5
        · rcases two (c 118) with w118 | w118
          · exact k2 c p hlo hhi ⟨[(119, 1), (117, 1), (113, 0), (136, 1), (118, 0)], by decide, by simp [w119, w117, w113, w136, w118]⟩ q1 q2 q3 q4 q5
          · rcases two (c 130) with w130 | w130
            · exact k2 c p hlo hhi ⟨[(119, 1), (117, 1), (113, 0), (136, 1), (118, 1), (130, 0)], by decide, by simp [w119, w117, w113, w136, w118, w130]⟩ q1 q2 q3 q4 q5
            · rcases two (c 133) with w133 | w133
              · exact k2 c p hlo hhi ⟨[(119, 1), (117, 1), (113, 0), (136, 1), (118, 1), (130, 1), (133, 0)], by decide, by simp [w119, w117, w113, w136, w118, w130, w133]⟩ q1 q2 q3 q4 q5
              · rcases two (c 106) with w106 | w106
                · exact k2 c p hlo hhi ⟨[(119, 1), (117, 1), (113, 0), (136, 1), (118, 1), (130, 1), (133, 1), (106, 0)], by decide, by simp [w119, w117, w113, w136, w118, w130, w133, w106]⟩ q1 q2 q3 q4 q5
                · exact k3 c p hlo hhi ⟨[(119, 1), (117, 1), (113, 0), (136, 1), (118, 1), (130, 1), (133, 1), (106, 1)], by decide, by simp [w119, w117, w113, w136, w118, w130, w133, w106]⟩ q1 q2 q3 q4 q5
      · rcases two (c 131) with w131 | w131
        · exact k3 c p hlo hhi ⟨[(119, 1), (117, 1), (113, 1), (131, 0)], by decide, by simp [w119, w117, w113, w131]⟩ q1 q2 q3 q4 q5
        · rcases two (c 107) with w107 | w107
          · exact k3 c p hlo hhi ⟨[(119, 1), (117, 1), (113, 1), (131, 1), (107, 0)], by decide, by simp [w119, w117, w113, w131, w107]⟩ q1 q2 q3 q4 q5
          · rcases two (c 137) with w137 | w137
            · exact k3 c p hlo hhi ⟨[(119, 1), (117, 1), (113, 1), (131, 1), (107, 1), (137, 0)], by decide, by simp [w119, w117, w113, w131, w107, w137]⟩ q1 q2 q3 q4 q5
            · rcases two (c 101) with w101 | w101
              · exact k3 c p hlo hhi ⟨[(119, 1), (117, 1), (113, 1), (131, 1), (107, 1), (137, 1), (101, 0)], by decide, by simp [w119, w117, w113, w131, w107, w137, w101]⟩ q1 q2 q3 q4 q5
              · rcases two (c 116) with w116 | w116
                · rcases two (c 134) with w134 | w134
                  · exact k3 c p hlo hhi ⟨[(119, 1), (117, 1), (113, 1), (131, 1), (107, 1), (137, 1), (101, 1), (116, 0), (134, 0)], by decide, by simp [w119, w117, w113, w131, w107, w137, w101, w116, w134]⟩ q1 q2 q3 q4 q5
                  · exact k4 c p hlo hhi ⟨[(119, 1), (117, 1), (113, 1), (131, 1), (107, 1), (137, 1), (101, 1), (116, 0), (134, 1)], by decide, by simp [w119, w117, w113, w131, w107, w137, w101, w116, w134]⟩ q1 q2 q3 q4 q5
                · exact k4 c p hlo hhi ⟨[(119, 1), (117, 1), (113, 1), (131, 1), (107, 1), (137, 1), (101, 1), (116, 1)], by decide, by simp [w119, w117, w113, w131, w107, w137, w101, w116]⟩ q1 q2 q3 q4 q5

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1
