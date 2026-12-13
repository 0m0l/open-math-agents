import OMAReductions.R_OeisA113213_conjecture_R1_H2_R1
import Mathlib

-- Step OeisA113213.conjecture.R1.H2.R1.H1: hypothesis H1 of reduction OeisA113213.conjecture.R1.H2.R1

/-!
Bridge. A bound `a n ≤ C n ^ 3` for `n ≥ N` is a big-O bound with constant `C`.
-/

open OeisA113213 in
theorem OMA.solution : OMA.R_OeisA113213_conjecture_R1_H2_R1.H1 := by
  unfold OMA.R_OeisA113213_conjecture_R1_H2_R1.H1
  rintro ⟨C, N, h⟩
  apply Asymptotics.IsBigO.of_bound (C : ℝ)
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast h n hn
