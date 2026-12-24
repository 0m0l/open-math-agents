import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1
import Mathlib

/-! Split of the position of the INNERMOST unequal reflection pair p into 4 ranges.
The pairs between p and the centre are equal, so they fold. A reflection makes p red. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1

/-- No avoiding colouring of {1,...,238} has its innermost unequal reflection pair at p in
[2, 41], with p red and 239 - p blue. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 2 ≤ p → p ≤ 41 →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- No avoiding colouring of {1,...,238} has its innermost unequal reflection pair at p in
[42, 99], with p red and 239 - p blue. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 42 ≤ p → p ≤ 99 →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- No avoiding colouring of {1,...,238} has its innermost unequal reflection pair at p in
[100, 102], with p red and 239 - p blue. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 100 ≤ p → p ≤ 102 →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- No avoiding colouring of {1,...,238} has its innermost unequal reflection pair at p in
[103, 119], with p red and 239 - p blue. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 103 ≤ p → p ≤ 119 →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1.H4 := by
  intro k1 k2 k3 k4 c x y hlo _ hlt hy _ _ hne _ h3 h16
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  have key : ∀ c : ℕ → Fin 2, ∀ p : ℕ, 2 ≤ p → p ≤ 119 → c p = 0 → c (239 - p) = 1 →
      (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
      (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
      (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) → False := by
    intro c p h1 h2 q1 q2 q3 q4 q5
    have hs : (2 ≤ p ∧ p ≤ 41) ∨ (42 ≤ p ∧ p ≤ 99) ∨ (100 ≤ p ∧ p ≤ 102) ∨ (103 ≤ p ∧ p ≤ 119) := by omega
    rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact k1 c p ha hb q1 q2 q3 q4 q5
    · exact k2 c p ha hb q1 q2 q3 q4 q5
    · exact k3 c p ha hb q1 q2 q3 q4 q5
    · exact k4 c p ha hb q1 q2 q3 q4 q5
  have hex : ∃ m : ℕ, 119 - m > 1 ∧ c (239 - (119 - m)) ≠ c (119 - m) :=
    ⟨119 - y, by omega, by rwa [show 119 - (119 - y) = y by omega]⟩
  classical
  obtain ⟨hm1, hm2⟩ := Nat.find_spec hex
  have hmin := fun m (h : m < Nat.find hex) => Nat.find_min hex h
  generalize Nat.find hex = m at hm1 hm2 hmin
  have hin (z : ℕ) (hz1 : 119 - m < z) (hz2 : z ≤ 119) : c (239 - z) = c z := by
    by_contra hz
    exact hmin (119 - z) (by omega) ⟨by omega, by rwa [show 119 - (119 - z) = z by omega]⟩
  rcases two (c (119 - m)) with hr | hr
  · have hb : c (239 - (119 - m)) = 1 := (two _).resolve_left (fun h => hm2 (h.trans hr.symm))
    exact key c (119 - m) (by omega) (by omega) hr hb hin h3 h16
  · have hb : c (239 - (119 - m)) = 0 := (two _).resolve_right (fun h => hm2 (h.trans hr.symm))
    have hmir (n : ℕ) (hn : n ≤ 239) : 239 - (239 - n) = n := by omega
    refine key (fun n => c (239 - n)) (119 - m) (by omega) (by omega) hb ?_ ?_ ?_ ?_
    · change c (239 - (239 - (119 - m))) = 1
      rw [hmir _ (by omega)]
      exact hr
    · intro z hz1 hz2
      change c (239 - (239 - z)) = c (239 - z)
      rw [hmir _ (by omega)]
      exact (hin z hz1 hz2).symm
    · intro a d ha hd hend
      obtain ⟨i, hi, h⟩ := h3 (239 - (a + 2 * d)) d (by omega) hd (by omega)
      refine ⟨2 - i, by omega, ?_⟩
      have hmul : (2 - i) * d + i * d = 2 * d := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      change c (239 - (a + (2 - i) * d)) = 1
      rw [show 239 - (a + (2 - i) * d) = 239 - (a + 2 * d) + i * d by omega]
      exact h
    · intro a d ha hd hend
      obtain ⟨i, hi, h⟩ := h16 (239 - (a + 15 * d)) d (by omega) hd (by omega)
      refine ⟨15 - i, by omega, ?_⟩
      have hmul : (15 - i) * d + i * d = 15 * d := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      change c (239 - (a + (15 - i) * d)) = 0
      rw [show 239 - (a + (15 - i) * d) = 239 - (a + 15 * d) + i * d by omega]
      exact h

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1
