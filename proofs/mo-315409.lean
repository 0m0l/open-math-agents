import OMAStatements.S_mo_315409

open OMA.S_mo_315409

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem algebraCount : algebraCoefficient 8 3 = 146 := by
  unfold algebraCoefficient
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem permutationCount : permutationCoefficient 7 3 = 150 := by
  unfold permutationCoefficient
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem shiftedCount : permutationCoefficient 7 2 = 144 := by
  unfold permutationCoefficient
  decide +kernel

/-- The mismatch persists if the permutation statistic is increased by one
to match the minimum finite tensor exponent. -/
theorem OMA.mo_315409_shifted_mismatch :
    algebraCoefficient 8 3 ≠ permutationCoefficient 7 2 := by
  rw [algebraCount, shiftedCount]
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315409.main) := by
  intro claims
  have h : algebraCoefficient 8 3 = permutationCoefficient 7 3 := claims.2.2 6 3
  rw [algebraCount, permutationCount] at h
  contradiction
