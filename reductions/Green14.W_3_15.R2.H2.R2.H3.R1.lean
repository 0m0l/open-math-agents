import OMAReductions.R_Green14_W_3_15_R2_H2_R2

-- Reduction Green14.W_3_15.R2.H2.R2.H3.R1 of step Green14.W_3_15.R2.H2.R2.H3
-- Credit: @DreamingOfClouds

/-!
# Reduction Green14.W_3_15.R2.H2.R2.H3.R1

Split the cube (102 blue, 113 blue, 104 blue, 111 blue, 107 red. Board 0..215) along the top of a tawSolver-weighted unit-propagation
search tree into 4 cubes; their certificates cost 1.9e+08, 6e+07, 6.3e+07, 8.5e+07 kernel lane-rounds.
-/

namespace OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1

/-- Cube: 102 blue, 113 blue, 104 blue, 111 blue, 107 red, 120 blue, 108 blue, 96 blue. Board 0..215. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, c 102 = false → c 113 = false → c 104 = false → c 111 = false → c 107 = true → c 120 = false → c 108 = false → c 96 = false → 
    (∀ a d : ℕ, 0 < d → a + 2 * d < 216 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 14 * d < 216 → ¬ ∀ t ≤ 14, c (a + t * d) = false) →
    False

/-- Cube: 102 blue, 113 blue, 104 blue, 111 blue, 107 red, 120 blue, 108 blue, 96 red. Board 0..215. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, c 102 = false → c 113 = false → c 104 = false → c 111 = false → c 107 = true → c 120 = false → c 108 = false → c 96 = true → 
    (∀ a d : ℕ, 0 < d → a + 2 * d < 216 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 14 * d < 216 → ¬ ∀ t ≤ 14, c (a + t * d) = false) →
    False

/-- Cube: 102 blue, 113 blue, 104 blue, 111 blue, 107 red, 120 blue, 108 red. Board 0..215. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, c 102 = false → c 113 = false → c 104 = false → c 111 = false → c 107 = true → c 120 = false → c 108 = true → 
    (∀ a d : ℕ, 0 < d → a + 2 * d < 216 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 14 * d < 216 → ¬ ∀ t ≤ 14, c (a + t * d) = false) →
    False

/-- Cube: 102 blue, 113 blue, 104 blue, 111 blue, 107 red, 120 red. Board 0..215. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, c 102 = false → c 113 = false → c 104 = false → c 111 = false → c 107 = true → c 120 = true → 
    (∀ a d : ℕ, 0 < d → a + 2 * d < 216 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 14 * d < 216 → ¬ ∀ t ≤ 14, c (a + t * d) = false) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R2_H2_R2.H3 := by
  intro h1 h2 h3 h4 c l0 l1 l2 l3 l4 noRed noBlue
  cases hc0 : c 120
  · cases hc1 : c 108
    · cases hc2 : c 96
      · exact h1 c l0 l1 l2 l3 l4 hc0 hc1 hc2 noRed noBlue
      · exact h2 c l0 l1 l2 l3 l4 hc0 hc1 hc2 noRed noBlue
    · exact h3 c l0 l1 l2 l3 l4 hc0 hc1 noRed noBlue
  · exact h4 c l0 l1 l2 l3 l4 hc0 noRed noBlue

end OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1
