import OMAReductions.R_Green14_W_3_15_R2_H2_R2

-- Reduction Green14.W_3_15.R2.H2.R2.H1.R1 of step Green14.W_3_15.R2.H2.R2.H1
-- Credit: @DreamingOfClouds

/-!
# Reduction Green14.W_3_15.R2.H2.R2.H1.R1

Split the cube (102 red. Board 0..215) along the top of a tawSolver-weighted unit-propagation
search tree into 4 cubes; their certificates cost 3.5e+08, 8.6e+07, 1.1e+08, 1.3e+08 kernel lane-rounds.
-/

namespace OMA.R_Green14_W_3_15_R2_H2_R2_H1_R1

/-- Cube: 102 red, 115 blue, 121 blue, 109 blue. Board 0..215. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, c 102 = true → c 115 = false → c 121 = false → c 109 = false → 
    (∀ a d : ℕ, 0 < d → a + 2 * d < 216 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 14 * d < 216 → ¬ ∀ t ≤ 14, c (a + t * d) = false) →
    False

/-- Cube: 102 red, 115 blue, 121 blue, 109 red. Board 0..215. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, c 102 = true → c 115 = false → c 121 = false → c 109 = true → 
    (∀ a d : ℕ, 0 < d → a + 2 * d < 216 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 14 * d < 216 → ¬ ∀ t ≤ 14, c (a + t * d) = false) →
    False

/-- Cube: 102 red, 115 blue, 121 red. Board 0..215. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, c 102 = true → c 115 = false → c 121 = true → 
    (∀ a d : ℕ, 0 < d → a + 2 * d < 216 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 14 * d < 216 → ¬ ∀ t ≤ 14, c (a + t * d) = false) →
    False

/-- Cube: 102 red, 115 red. Board 0..215. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, c 102 = true → c 115 = true → 
    (∀ a d : ℕ, 0 < d → a + 2 * d < 216 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 14 * d < 216 → ¬ ∀ t ≤ 14, c (a + t * d) = false) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R2_H2_R2.H1 := by
  intro h1 h2 h3 h4 c l0 noRed noBlue
  cases hc0 : c 115
  · cases hc1 : c 121
    · cases hc2 : c 109
      · exact h1 c l0 hc0 hc1 hc2 noRed noBlue
      · exact h2 c l0 hc0 hc1 hc2 noRed noBlue
    · exact h3 c l0 hc0 hc1 noRed noBlue
  · exact h4 c l0 hc0 noRed noBlue

end OMA.R_Green14_W_3_15_R2_H2_R2_H1_R1
