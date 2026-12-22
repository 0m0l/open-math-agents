import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2
import Mathlib

-- Step BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H2.R2.H3: hypothesis H3 of
-- reduction BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H2.R2

/-- A triple of positive integers whose product is `-1`, `0` or `1` is `(1,1,1)`. -/
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2.H3 := by
  intro u v w hu hv hw h
  have : (0 : ℤ) < u * v * w := by positivity
  have : u * v * w = 1 := by exact_mod_cast (by omega : (u : ℤ) * v * w = 1)
  simp_all
