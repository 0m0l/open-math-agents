import OMAStatements.S_oeis_a264745
import Mathlib

open OMA.S_oeis_a264745 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a264745.main) := fun h => by
  have h := congrArg (coeff 2) (h 1 le_rfl)
  ring_nf at h
  simp [coeff_X_pow_mul', coeff_X, coeff_C_mul, mul_comm _ (C _), A, A001566] at h
  rw [show 2 = 1 + 1 from rfl, coeff_succ_X_mul] at h
  norm_num at h
