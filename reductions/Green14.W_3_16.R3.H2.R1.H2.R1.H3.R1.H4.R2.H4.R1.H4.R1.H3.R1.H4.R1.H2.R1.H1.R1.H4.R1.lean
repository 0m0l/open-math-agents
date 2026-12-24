import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
import Mathlib

/-! Split of the slice with innermost unequal reflection pair 112 into 2 groups of cubes of one refutation tree. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1

/-- The slice p = 112, part 1: the colouring extends one of the listed groups of fixed cells. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 112 ≤ p → p ≤ 112 →
    (∃ F ∈ ([
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 0), (106, 1), (134, 1), (110, 0)],
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 0), (106, 1), (134, 1), (110, 1), (140, 0)],
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 0), (106, 1), (134, 1), (110, 1), (140, 1), (102, 0)],
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 0), (106, 1), (134, 1), (110, 1), (140, 1), (102, 1), (98, 0)],
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 0), (106, 1), (134, 1), (110, 1), (140, 1), (102, 1), (98, 1), (94, 0)],
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 0), (106, 1), (134, 1), (110, 1), (140, 1), (102, 1), (98, 1), (94, 1), (90, 0), (104, 0)],
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 0), (106, 1), (134, 1), (110, 1), (140, 1), (102, 1), (98, 1), (94, 1), (90, 0), (104, 1), (99, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 112, part 2: the colouring extends one of the listed groups of fixed cells. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 112 ≤ p → p ≤ 112 →
    (∃ F ∈ ([
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 0), (106, 1), (134, 1), (110, 1), (140, 1), (102, 1), (98, 1), (94, 1), (90, 0), (104, 1), (99, 1)],
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 0), (106, 1), (134, 1), (110, 1), (140, 1), (102, 1), (98, 1), (94, 1), (90, 1)],
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 0), (108, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1.H4 := by
  intro k1 k2 c p hlo hhi hc q1 q2 q3 q4 q5
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 1 := hq (116, 1) (by decide)
    have w128 : c 128 = 0 := hq (128, 0) (by decide)
    have w132 : c 132 = 1 := hq (132, 1) (by decide)
    have w138 : c 138 = 0 := hq (138, 0) (by decide)
    have w106 : c 106 = 1 := hq (106, 1) (by decide)
    have w134 : c 134 = 1 := hq (134, 1) (by decide)
    rcases two (c 110) with w110 | w110
    · exact k1 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 0), (106, 1), (134, 1), (110, 0)], by decide, by simp [w118, w116, w128, w132, w138, w106, w134, w110]⟩ q1 q2 q3 q4 q5
    · rcases two (c 140) with w140 | w140
      · exact k1 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 0), (106, 1), (134, 1), (110, 1), (140, 0)], by decide, by simp [w118, w116, w128, w132, w138, w106, w134, w110, w140]⟩ q1 q2 q3 q4 q5
      · rcases two (c 102) with w102 | w102
        · exact k1 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 0), (106, 1), (134, 1), (110, 1), (140, 1), (102, 0)], by decide, by simp [w118, w116, w128, w132, w138, w106, w134, w110, w140, w102]⟩ q1 q2 q3 q4 q5
        · rcases two (c 98) with w98 | w98
          · exact k1 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 0), (106, 1), (134, 1), (110, 1), (140, 1), (102, 1), (98, 0)], by decide, by simp [w118, w116, w128, w132, w138, w106, w134, w110, w140, w102, w98]⟩ q1 q2 q3 q4 q5
          · rcases two (c 94) with w94 | w94
            · exact k1 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 0), (106, 1), (134, 1), (110, 1), (140, 1), (102, 1), (98, 1), (94, 0)], by decide, by simp [w118, w116, w128, w132, w138, w106, w134, w110, w140, w102, w98, w94]⟩ q1 q2 q3 q4 q5
            · rcases two (c 90) with w90 | w90
              · rcases two (c 104) with w104 | w104
                · exact k1 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 0), (106, 1), (134, 1), (110, 1), (140, 1), (102, 1), (98, 1), (94, 1), (90, 0), (104, 0)], by decide, by simp [w118, w116, w128, w132, w138, w106, w134, w110, w140, w102, w98, w94, w90, w104]⟩ q1 q2 q3 q4 q5
                · rcases two (c 99) with w99 | w99
                  · exact k1 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 0), (106, 1), (134, 1), (110, 1), (140, 1), (102, 1), (98, 1), (94, 1), (90, 0), (104, 1), (99, 0)], by decide, by simp [w118, w116, w128, w132, w138, w106, w134, w110, w140, w102, w98, w94, w90, w104, w99]⟩ q1 q2 q3 q4 q5
                  · exact k2 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 0), (106, 1), (134, 1), (110, 1), (140, 1), (102, 1), (98, 1), (94, 1), (90, 0), (104, 1), (99, 1)], by decide, by simp [w118, w116, w128, w132, w138, w106, w134, w110, w140, w102, w98, w94, w90, w104, w99]⟩ q1 q2 q3 q4 q5
              · exact k2 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 0), (106, 1), (134, 1), (110, 1), (140, 1), (102, 1), (98, 1), (94, 1), (90, 1)], by decide, by simp [w118, w116, w128, w132, w138, w106, w134, w110, w140, w102, w98, w94, w90]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 1 := hq (118, 1) (by decide)
    have w116 : c 116 = 1 := hq (116, 1) (by decide)
    have w128 : c 128 = 0 := hq (128, 0) (by decide)
    have w132 : c 132 = 1 := hq (132, 1) (by decide)
    have w138 : c 138 = 1 := hq (138, 1) (by decide)
    have w106 : c 106 = 0 := hq (106, 0) (by decide)
    have w108 : c 108 = 0 := hq (108, 0) (by decide)
    exact k2 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 1), (106, 0), (108, 0)], by decide, by simp [w118, w116, w128, w132, w138, w106, w108]⟩ q1 q2 q3 q4 q5

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1
