import OMAReductions.R_oeis_a131280_R2_H1_R1
import Mathlib

-- Credit: @pankajarm. Expansion over ordered tuples with seven entries.

theorem OMA.solution : OMA.R_oeis_a131280_R2_H1_R1.H2 := by
  intro B p z
  simpa only [Finset.prod_pow_eq_pow_sum] using Fintype.sum_pow (fun i : Fin B => z ^ p i) 7
