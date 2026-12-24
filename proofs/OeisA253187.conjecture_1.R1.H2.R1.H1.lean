import OMAReductions.R_OeisA253187_conjecture_1_R1_H2_R1
import Mathlib

-- Step: hypothesis H1 of the reduction, the single case n = 151. The kernel evaluates
-- the representation count: a 151 = 6 > 0.

theorem OMA.solution : OMA.R_OeisA253187_conjecture_1_R1_H2_R1.H1 := by
  unfold OMA.R_OeisA253187_conjecture_1_R1_H2_R1.H1
  intro n _ hn
  subst hn
  decide +kernel
