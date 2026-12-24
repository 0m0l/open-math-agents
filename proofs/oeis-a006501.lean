import OMAStatements.S_oeis_a006501
import Mathlib

open OMA.S_oeis_a006501

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a006501.main := by
  intro n
  have h : seriesA = (1 + X ^ 2) * seriesB := by
    simp only [seriesA, seriesB]
    congr 1
    congr 1
    ring
  rw [h, add_mul, one_mul, map_add, PowerSeries.coeff_X_pow_mul']
