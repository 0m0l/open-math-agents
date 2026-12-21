import OMAReductions.R_oeis_a279142_R1_H2_R1

open OMA.S_oeis_a279142
open private cell137_step cell137_eq_model from OMAReductions.R_oeis_a279142_R1

-- The parent certifies the table through generation 17.
-- Apply its local update once at the nine cells in generation 18.
theorem OMA.solution : OMA.R_oeis_a279142_R1_H2_R1.H1 := by
  intro t x ht ht13 hx
  have ht12 : t = 12 := by omega
  subst t
  change cell 137 (17 + 1) (x : ℤ) 0 = cell 137 12 (x : ℤ) 0
  rw [cell137_step, cell137_eq_model 17 (by decide), cell137_eq_model 17 (by decide),
    cell137_eq_model 17 (by decide), cell137_eq_model 17 (by decide),
    cell137_eq_model 17 (by decide), cell137_eq_model 12 (by decide)]
  interval_cases x <;> decide +kernel
