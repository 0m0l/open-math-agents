import OMAReductions.R_OeisA69004_conjecture1_R1_H2_R1
import Mathlib

-- Step: hypothesis H1 of the reduction, the single case n = 301. The term s = 4 of the sum
-- defining a 301 is 1, because 301 ^ 2 + 4 ^ 2 = 90617 is prime; all terms are nonnegative.

theorem OMA.solution : OMA.R_OeisA69004_conjecture1_R1_H2_R1.H1 := by
  unfold OMA.R_OeisA69004_conjecture1_R1_H2_R1.H1
  intro n _ hn
  subst hn
  unfold OeisA69004.a
  apply Finset.sum_pos' (fun i _ => Nat.zero_le _)
  refine ⟨4, by simp, ?_⟩
  show 0 < (if Nat.Prime (301 ^ 2 + 4 ^ 2) then 1 else 0)
  rw [if_pos (show Nat.Prime (301 ^ 2 + 4 ^ 2) by norm_num)]
  norm_num
