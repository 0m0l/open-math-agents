import OMAReductions.R_OeisA236998_conjecture_1_R1_H2_R1
import Mathlib

-- Step: hypothesis H1 of the reduction, the single case n = 101. The kernel evaluates the
-- count a 101 (k = 6 already contributes: phi 6 * phi 95 = 2 * 72 = 144 = 12 ^ 2).

theorem OMA.solution : OMA.R_OeisA236998_conjecture_1_R1_H2_R1.H1 := by
  unfold OMA.R_OeisA236998_conjecture_1_R1_H2_R1.H1
  intro n _ hn
  subst hn
  decide +kernel
