import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1
import Mathlib

/-! Split of the slice with innermost unequal reflection pair 111 into 4 groups of cubes of one refutation tree. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1

/-- The slice p = 111, part 1: the colouring extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 111 ≤ p → p ≤ 111 →
    (∃ F ∈ ([
      [(119, 0), (109, 1), (106, 1), (130, 0), (100, 1)],
      [(119, 0), (109, 1), (106, 1), (130, 1), (133, 0)],
      [(119, 0), (109, 1), (106, 1), (130, 1), (133, 1), (136, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 111, part 2: the colouring extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 111 ≤ p → p ≤ 111 →
    (∃ F ∈ ([
      [(119, 0), (109, 1), (106, 1), (130, 1), (133, 1), (136, 1)],
      [(119, 1), (117, 0), (136, 0)],
      [(119, 1), (117, 0), (136, 1), (104, 0)],
      [(119, 1), (117, 0), (136, 1), (104, 1), (96, 0)],
      [(119, 1), (117, 0), (136, 1), (104, 1), (96, 1), (140, 0), (92, 0)],
      [(119, 1), (117, 0), (136, 1), (104, 1), (96, 1), (140, 0), (92, 1), (108, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 111, part 3: the colouring extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 111 ≤ p → p ≤ 111 →
    (∃ F ∈ ([
      [(119, 1), (117, 0), (136, 1), (104, 1), (96, 1), (140, 0), (92, 1), (108, 1)],
      [(119, 1), (117, 0), (136, 1), (104, 1), (96, 1), (140, 1)],
      [(119, 1), (117, 1), (113, 0), (136, 0), (134, 0)],
      [(119, 1), (117, 1), (113, 0), (136, 0), (134, 1), (140, 0)],
      [(119, 1), (117, 1), (113, 0), (136, 0), (134, 1), (140, 1), (137, 0)],
      [(119, 1), (117, 1), (113, 0), (136, 0), (134, 1), (140, 1), (137, 1), (143, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 111, part 4: the colouring extends one of the listed partial colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 111 ≤ p → p ≤ 111 →
    (∃ F ∈ ([
      [(119, 1), (117, 1), (113, 0), (136, 0), (134, 1), (140, 1), (137, 1), (143, 1)],
      [(119, 1), (117, 1), (113, 0), (136, 1), (118, 0)],
      [(119, 1), (117, 1), (113, 0), (136, 1), (118, 1), (130, 0)],
      [(119, 1), (117, 1), (113, 0), (136, 1), (118, 1), (130, 1), (133, 0)],
      [(119, 1), (117, 1), (113, 0), (136, 1), (118, 1), (130, 1), (133, 1), (106, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro k1 k2 k3 k4 c p hlo hhi hc q1 q2 q3 q4 q5
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have w119 : c 119 = 0 := hq (119, 0) (by decide)
    have w109 : c 109 = 1 := hq (109, 1) (by decide)
    have w106 : c 106 = 1 := hq (106, 1) (by decide)
    have w130 : c 130 = 0 := hq (130, 0) (by decide)
    have w100 : c 100 = 1 := hq (100, 1) (by decide)
    exact k1 c p hlo hhi ⟨[(119, 0), (109, 1), (106, 1), (130, 0), (100, 1)], by decide, by simp [w119, w109, w106, w130, w100]⟩ q1 q2 q3 q4 q5
  · have w119 : c 119 = 0 := hq (119, 0) (by decide)
    have w109 : c 109 = 1 := hq (109, 1) (by decide)
    have w106 : c 106 = 1 := hq (106, 1) (by decide)
    have w130 : c 130 = 1 := hq (130, 1) (by decide)
    rcases two (c 133) with w133 | w133
    · exact k1 c p hlo hhi ⟨[(119, 0), (109, 1), (106, 1), (130, 1), (133, 0)], by decide, by simp [w119, w109, w106, w130, w133]⟩ q1 q2 q3 q4 q5
    · rcases two (c 136) with w136 | w136
      · exact k1 c p hlo hhi ⟨[(119, 0), (109, 1), (106, 1), (130, 1), (133, 1), (136, 0)], by decide, by simp [w119, w109, w106, w130, w133, w136]⟩ q1 q2 q3 q4 q5
      · exact k2 c p hlo hhi ⟨[(119, 0), (109, 1), (106, 1), (130, 1), (133, 1), (136, 1)], by decide, by simp [w119, w109, w106, w130, w133, w136]⟩ q1 q2 q3 q4 q5
  · have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w117 : c 117 = 0 := hq (117, 0) (by decide)
    rcases two (c 136) with w136 | w136
    · exact k2 c p hlo hhi ⟨[(119, 1), (117, 0), (136, 0)], by decide, by simp [w119, w117, w136]⟩ q1 q2 q3 q4 q5
    · rcases two (c 104) with w104 | w104
      · exact k2 c p hlo hhi ⟨[(119, 1), (117, 0), (136, 1), (104, 0)], by decide, by simp [w119, w117, w136, w104]⟩ q1 q2 q3 q4 q5
      · rcases two (c 96) with w96 | w96
        · exact k2 c p hlo hhi ⟨[(119, 1), (117, 0), (136, 1), (104, 1), (96, 0)], by decide, by simp [w119, w117, w136, w104, w96]⟩ q1 q2 q3 q4 q5
        · rcases two (c 140) with w140 | w140
          · rcases two (c 92) with w92 | w92
            · exact k2 c p hlo hhi ⟨[(119, 1), (117, 0), (136, 1), (104, 1), (96, 1), (140, 0), (92, 0)], by decide, by simp [w119, w117, w136, w104, w96, w140, w92]⟩ q1 q2 q3 q4 q5
            · rcases two (c 108) with w108 | w108
              · exact k2 c p hlo hhi ⟨[(119, 1), (117, 0), (136, 1), (104, 1), (96, 1), (140, 0), (92, 1), (108, 0)], by decide, by simp [w119, w117, w136, w104, w96, w140, w92, w108]⟩ q1 q2 q3 q4 q5
              · exact k3 c p hlo hhi ⟨[(119, 1), (117, 0), (136, 1), (104, 1), (96, 1), (140, 0), (92, 1), (108, 1)], by decide, by simp [w119, w117, w136, w104, w96, w140, w92, w108]⟩ q1 q2 q3 q4 q5
          · exact k3 c p hlo hhi ⟨[(119, 1), (117, 0), (136, 1), (104, 1), (96, 1), (140, 1)], by decide, by simp [w119, w117, w136, w104, w96, w140]⟩ q1 q2 q3 q4 q5
  · have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w117 : c 117 = 1 := hq (117, 1) (by decide)
    have w113 : c 113 = 0 := hq (113, 0) (by decide)
    have w136 : c 136 = 0 := hq (136, 0) (by decide)
    rcases two (c 134) with w134 | w134
    · exact k3 c p hlo hhi ⟨[(119, 1), (117, 1), (113, 0), (136, 0), (134, 0)], by decide, by simp [w119, w117, w113, w136, w134]⟩ q1 q2 q3 q4 q5
    · rcases two (c 140) with w140 | w140
      · exact k3 c p hlo hhi ⟨[(119, 1), (117, 1), (113, 0), (136, 0), (134, 1), (140, 0)], by decide, by simp [w119, w117, w113, w136, w134, w140]⟩ q1 q2 q3 q4 q5
      · rcases two (c 137) with w137 | w137
        · exact k3 c p hlo hhi ⟨[(119, 1), (117, 1), (113, 0), (136, 0), (134, 1), (140, 1), (137, 0)], by decide, by simp [w119, w117, w113, w136, w134, w140, w137]⟩ q1 q2 q3 q4 q5
        · rcases two (c 143) with w143 | w143
          · exact k3 c p hlo hhi ⟨[(119, 1), (117, 1), (113, 0), (136, 0), (134, 1), (140, 1), (137, 1), (143, 0)], by decide, by simp [w119, w117, w113, w136, w134, w140, w137, w143]⟩ q1 q2 q3 q4 q5
          · exact k4 c p hlo hhi ⟨[(119, 1), (117, 1), (113, 0), (136, 0), (134, 1), (140, 1), (137, 1), (143, 1)], by decide, by simp [w119, w117, w113, w136, w134, w140, w137, w143]⟩ q1 q2 q3 q4 q5
  · have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w117 : c 117 = 1 := hq (117, 1) (by decide)
    have w113 : c 113 = 0 := hq (113, 0) (by decide)
    have w136 : c 136 = 1 := hq (136, 1) (by decide)
    have w118 : c 118 = 0 := hq (118, 0) (by decide)
    exact k4 c p hlo hhi ⟨[(119, 1), (117, 1), (113, 0), (136, 1), (118, 0)], by decide, by simp [w119, w117, w113, w136, w118]⟩ q1 q2 q3 q4 q5
  · have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w117 : c 117 = 1 := hq (117, 1) (by decide)
    have w113 : c 113 = 0 := hq (113, 0) (by decide)
    have w136 : c 136 = 1 := hq (136, 1) (by decide)
    have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w130 : c 130 = 0 := hq (130, 0) (by decide)
    exact k4 c p hlo hhi ⟨[(119, 1), (117, 1), (113, 0), (136, 1), (118, 1), (130, 0)], by decide, by simp [w119, w117, w113, w136, w118, w130]⟩ q1 q2 q3 q4 q5
  · have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w117 : c 117 = 1 := hq (117, 1) (by decide)
    have w113 : c 113 = 0 := hq (113, 0) (by decide)
    have w136 : c 136 = 1 := hq (136, 1) (by decide)
    have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w130 : c 130 = 1 := hq (130, 1) (by decide)
    have w133 : c 133 = 0 := hq (133, 0) (by decide)
    exact k4 c p hlo hhi ⟨[(119, 1), (117, 1), (113, 0), (136, 1), (118, 1), (130, 1), (133, 0)], by decide, by simp [w119, w117, w113, w136, w118, w130, w133]⟩ q1 q2 q3 q4 q5
  · have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w117 : c 117 = 1 := hq (117, 1) (by decide)
    have w113 : c 113 = 0 := hq (113, 0) (by decide)
    have w136 : c 136 = 1 := hq (136, 1) (by decide)
    have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w130 : c 130 = 1 := hq (130, 1) (by decide)
    have w133 : c 133 = 1 := hq (133, 1) (by decide)
    have w106 : c 106 = 0 := hq (106, 0) (by decide)
    exact k4 c p hlo hhi ⟨[(119, 1), (117, 1), (113, 0), (136, 1), (118, 1), (130, 1), (133, 1), (106, 0)], by decide, by simp [w119, w117, w113, w136, w118, w130, w133, w106]⟩ q1 q2 q3 q4 q5

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1
