import OMAReductions.R_oeis_a360930_R1_H2_R1
import Mathlib

-- Step: hypothesis H1 of the reduction, the single case n = 772301, by the witness
-- 772301 = 768641 + 61 * (61 - 1) with 768641 and 61 prime.

theorem OMA.solution : OMA.R_oeis_a360930_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a360930_R1_H2_R1.H1
  intro n _ _ hn
  subst hn
  unfold OMA.S_oeis_a360930.Expressible
  exact ⟨768641, 61, by norm_num, by norm_num, by norm_num⟩
