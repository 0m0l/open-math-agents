import OMAReductions.R_LanderParkinSelfridge_lander_parkin_selfridge_variants_five_three_R3
import Mathlib
-- Step LanderParkinSelfridge.lander_parkin_selfridge.variants.five_three.R3.H3: no solution with y <= 40, by exhaustive kernel check.
-- Credit: @lennyRug
theorem OMA.P_lps53.aux : ∀ y < 41, ∀ x3 < y, ∀ x2 < x3, ∀ x1 < x2,
    x1 ^ 5 + x2 ^ 5 + x3 ^ 5 ≠ y ^ 5 := by decide +kernel

theorem OMA.solution : OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_variants_five_three_R3.H3 := by
  intro x1 x2 x3 y _ h1 h2 h3 h4
  exact OMA.P_lps53.aux y (by omega) x3 h3 x2 h2 x1 h1
