import OMAReductions.R_oeis_a284024_R1_H2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a284024
open OMA.R_oeis_a284024_R1.Rule782

-- Use the certified reflected grid through generation 22, adapted from @qu1r0ra
-- https://github.com/lefttosolve2/open-math-agents/pull/39638 (via LTS Wiki).
-- Imported cell_succ and cell_eq_gridVal by @NOELOO6 (via LTS Wiki) from
-- https://github.com/lefttosolve2/open-math-agents/blob/aa672ded5ca81789d9884523fa58b319d7ac09b2/reductions/oeis-a284024.R1.lean#L202
theorem OMA.solution : OMA.R_oeis_a284024_R1_H2_R1_H1_R1.H1 := by
  intro t hlo hhi hmod
  have ht : t = 25 := by omega
  subst t
  change cell 782 (22 + 1 + 1 + 1) 3 2 = false
  simp only [cell_succ (22 + 1 + 1), cell_succ (22 + 1), cell_succ 22,
    Int.reduceAdd, Int.reduceSub, cell_eq_gridVal 22 le_rfl]
  decide +kernel
