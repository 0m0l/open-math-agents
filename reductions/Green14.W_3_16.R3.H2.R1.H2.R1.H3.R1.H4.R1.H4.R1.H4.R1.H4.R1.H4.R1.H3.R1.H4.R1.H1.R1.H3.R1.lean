import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1
import Mathlib

/-! Split of the slice with innermost unequal reflection pair 111 into 4 groups of cubes of one refutation tree. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1

/-- The slice p = 111, part 1: the colouring extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 111 ≤ p → p ≤ 111 →
    (∃ F ∈ ([
      [(119, 1), (117, 1), (113, 0), (136, 1), (118, 1), (130, 1), (133, 1), (106, 1)],
      [(119, 1), (117, 1), (113, 1), (131, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 111, part 2: the colouring extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 111 ≤ p → p ≤ 111 →
    (∃ F ∈ ([
      [(119, 1), (117, 1), (113, 1), (131, 1), (107, 0)],
      [(119, 1), (117, 1), (113, 1), (131, 1), (107, 1), (137, 0), (118, 0), (110, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 111, part 3: the colouring extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 111 ≤ p → p ≤ 111 →
    (∃ F ∈ ([
      [(119, 1), (117, 1), (113, 1), (131, 1), (107, 1), (137, 0), (118, 0), (110, 1)],
      [(119, 1), (117, 1), (113, 1), (131, 1), (107, 1), (137, 0), (118, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 111, part 4: the colouring extends one of the listed partial colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 111 ≤ p → p ≤ 111 →
    (∃ F ∈ ([
      [(119, 1), (117, 1), (113, 1), (131, 1), (107, 1), (137, 1), (101, 0)],
      [(119, 1), (117, 1), (113, 1), (131, 1), (107, 1), (137, 1), (101, 1), (116, 0), (134, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro k1 k2 k3 k4 c p hlo hhi hc q1 q2 q3 q4 q5
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w117 : c 117 = 1 := hq (117, 1) (by decide)
    have w113 : c 113 = 0 := hq (113, 0) (by decide)
    have w136 : c 136 = 1 := hq (136, 1) (by decide)
    have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w130 : c 130 = 1 := hq (130, 1) (by decide)
    have w133 : c 133 = 1 := hq (133, 1) (by decide)
    have w106 : c 106 = 1 := hq (106, 1) (by decide)
    exact k1 c p hlo hhi ⟨[(119, 1), (117, 1), (113, 0), (136, 1), (118, 1), (130, 1), (133, 1), (106, 1)], by decide, by simp [w119, w117, w113, w136, w118, w130, w133, w106]⟩ q1 q2 q3 q4 q5
  · have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w117 : c 117 = 1 := hq (117, 1) (by decide)
    have w113 : c 113 = 1 := hq (113, 1) (by decide)
    have w131 : c 131 = 0 := hq (131, 0) (by decide)
    exact k1 c p hlo hhi ⟨[(119, 1), (117, 1), (113, 1), (131, 0)], by decide, by simp [w119, w117, w113, w131]⟩ q1 q2 q3 q4 q5
  · have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w117 : c 117 = 1 := hq (117, 1) (by decide)
    have w113 : c 113 = 1 := hq (113, 1) (by decide)
    have w131 : c 131 = 1 := hq (131, 1) (by decide)
    have w107 : c 107 = 0 := hq (107, 0) (by decide)
    exact k2 c p hlo hhi ⟨[(119, 1), (117, 1), (113, 1), (131, 1), (107, 0)], by decide, by simp [w119, w117, w113, w131, w107]⟩ q1 q2 q3 q4 q5
  · have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w117 : c 117 = 1 := hq (117, 1) (by decide)
    have w113 : c 113 = 1 := hq (113, 1) (by decide)
    have w131 : c 131 = 1 := hq (131, 1) (by decide)
    have w107 : c 107 = 1 := hq (107, 1) (by decide)
    have w137 : c 137 = 0 := hq (137, 0) (by decide)
    rcases two (c 118) with w118 | w118
    · rcases two (c 110) with w110 | w110
      · exact k2 c p hlo hhi ⟨[(119, 1), (117, 1), (113, 1), (131, 1), (107, 1), (137, 0), (118, 0), (110, 0)], by decide, by simp [w119, w117, w113, w131, w107, w137, w118, w110]⟩ q1 q2 q3 q4 q5
      · exact k3 c p hlo hhi ⟨[(119, 1), (117, 1), (113, 1), (131, 1), (107, 1), (137, 0), (118, 0), (110, 1)], by decide, by simp [w119, w117, w113, w131, w107, w137, w118, w110]⟩ q1 q2 q3 q4 q5
    · exact k3 c p hlo hhi ⟨[(119, 1), (117, 1), (113, 1), (131, 1), (107, 1), (137, 0), (118, 1)], by decide, by simp [w119, w117, w113, w131, w107, w137, w118]⟩ q1 q2 q3 q4 q5
  · have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w117 : c 117 = 1 := hq (117, 1) (by decide)
    have w113 : c 113 = 1 := hq (113, 1) (by decide)
    have w131 : c 131 = 1 := hq (131, 1) (by decide)
    have w107 : c 107 = 1 := hq (107, 1) (by decide)
    have w137 : c 137 = 1 := hq (137, 1) (by decide)
    have w101 : c 101 = 0 := hq (101, 0) (by decide)
    exact k4 c p hlo hhi ⟨[(119, 1), (117, 1), (113, 1), (131, 1), (107, 1), (137, 1), (101, 0)], by decide, by simp [w119, w117, w113, w131, w107, w137, w101]⟩ q1 q2 q3 q4 q5
  · have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w117 : c 117 = 1 := hq (117, 1) (by decide)
    have w113 : c 113 = 1 := hq (113, 1) (by decide)
    have w131 : c 131 = 1 := hq (131, 1) (by decide)
    have w107 : c 107 = 1 := hq (107, 1) (by decide)
    have w137 : c 137 = 1 := hq (137, 1) (by decide)
    have w101 : c 101 = 1 := hq (101, 1) (by decide)
    have w116 : c 116 = 0 := hq (116, 0) (by decide)
    have w134 : c 134 = 0 := hq (134, 0) (by decide)
    exact k4 c p hlo hhi ⟨[(119, 1), (117, 1), (113, 1), (131, 1), (107, 1), (137, 1), (101, 1), (116, 0), (134, 0)], by decide, by simp [w119, w117, w113, w131, w107, w137, w101, w116, w134]⟩ q1 q2 q3 q4 q5

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
