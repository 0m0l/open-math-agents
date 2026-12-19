import OMAReductions.R_Green14_W_3_15_R2_H2_R2

-- Reduction Green14.W_3_15.R2.H2.R2.H4.R1 of step Green14.W_3_15.R2.H2.R2.H4
-- Credit: @DreamingOfClouds

/-!
# Reduction Green14.W_3_15.R2.H2.R2.H4.R1

Split the cube (116 red, 102..115 blue) along the top of a tawSolver-weighted unit-propagation
search tree into 4 cubes; their certificates cost 5.1e+06, 3.4e+06, 2.9e+06, 4.6e+06 kernel lane-rounds.
-/

namespace OMA.R_Green14_W_3_15_R2_H2_R2_H4_R1

/-- Cube: 116 red, 123 blue, 99 blue, 127 blue, 102..115 blue. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, c 116 = true → c 123 = false → c 99 = false → c 127 = false → 
    (∀ j, 102 ≤ j → j < 116 → c j = false) →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 218 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 14 * d < 218 → ¬ ∀ t ≤ 14, c (a + t * d) = false) →
    (∀ n o : ℕ, n = 201 ∨ n = 206 → o + n ≤ 218 →
      (∃ a d : ℕ, 0 < d ∧ a + 2 * d < n ∧ ∀ t ≤ 2,
        c (o + (a + t * d)) = true ∨ c (o + (n - 1 - (a + t * d))) = true) ∧
      (∃ a d : ℕ, 0 < d ∧ a + 14 * d < n ∧ ∀ t ≤ 14,
        c (o + (a + t * d)) = false ∨ c (o + (n - 1 - (a + t * d))) = false)) →
    False

/-- Cube: 116 red, 123 blue, 99 blue, 127 red, 102..115 blue. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, c 116 = true → c 123 = false → c 99 = false → c 127 = true → 
    (∀ j, 102 ≤ j → j < 116 → c j = false) →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 218 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 14 * d < 218 → ¬ ∀ t ≤ 14, c (a + t * d) = false) →
    (∀ n o : ℕ, n = 201 ∨ n = 206 → o + n ≤ 218 →
      (∃ a d : ℕ, 0 < d ∧ a + 2 * d < n ∧ ∀ t ≤ 2,
        c (o + (a + t * d)) = true ∨ c (o + (n - 1 - (a + t * d))) = true) ∧
      (∃ a d : ℕ, 0 < d ∧ a + 14 * d < n ∧ ∀ t ≤ 14,
        c (o + (a + t * d)) = false ∨ c (o + (n - 1 - (a + t * d))) = false)) →
    False

/-- Cube: 116 red, 123 blue, 99 red, 102..115 blue. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, c 116 = true → c 123 = false → c 99 = true → 
    (∀ j, 102 ≤ j → j < 116 → c j = false) →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 218 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 14 * d < 218 → ¬ ∀ t ≤ 14, c (a + t * d) = false) →
    (∀ n o : ℕ, n = 201 ∨ n = 206 → o + n ≤ 218 →
      (∃ a d : ℕ, 0 < d ∧ a + 2 * d < n ∧ ∀ t ≤ 2,
        c (o + (a + t * d)) = true ∨ c (o + (n - 1 - (a + t * d))) = true) ∧
      (∃ a d : ℕ, 0 < d ∧ a + 14 * d < n ∧ ∀ t ≤ 14,
        c (o + (a + t * d)) = false ∨ c (o + (n - 1 - (a + t * d))) = false)) →
    False

/-- Cube: 116 red, 123 red, 102..115 blue. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, c 116 = true → c 123 = true → 
    (∀ j, 102 ≤ j → j < 116 → c j = false) →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 218 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 14 * d < 218 → ¬ ∀ t ≤ 14, c (a + t * d) = false) →
    (∀ n o : ℕ, n = 201 ∨ n = 206 → o + n ≤ 218 →
      (∃ a d : ℕ, 0 < d ∧ a + 2 * d < n ∧ ∀ t ≤ 2,
        c (o + (a + t * d)) = true ∨ c (o + (n - 1 - (a + t * d))) = true) ∧
      (∃ a d : ℕ, 0 < d ∧ a + 14 * d < n ∧ ∀ t ≤ 14,
        c (o + (a + t * d)) = false ∨ c (o + (n - 1 - (a + t * d))) = false)) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R2_H2_R2.H4 := by
  intro h1 h2 h3 h4 c l0 hlow noRed noBlue windows
  cases hc0 : c 123
  · cases hc1 : c 99
    · cases hc2 : c 127
      · exact h1 c l0 hc0 hc1 hc2 hlow noRed noBlue windows
      · exact h2 c l0 hc0 hc1 hc2 hlow noRed noBlue windows
    · exact h3 c l0 hc0 hc1 hlow noRed noBlue windows
  · exact h4 c l0 hc0 hlow noRed noBlue windows

end OMA.R_Green14_W_3_15_R2_H2_R2_H4_R1
