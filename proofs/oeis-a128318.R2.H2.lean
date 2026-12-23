import OMAReductions.R_oeis_a128318_R2
import Mathlib
open Finset Filter PowerSeries OMA.S_oeis_a128318

theorem OMA.solution : OMA.R_oeis_a128318_R2.H2 := by
  intro m k
  cases m <;> simp [OMA.S_oeis_a128318.trunc, coeff_zero_eq_constantCoeff_apply]
