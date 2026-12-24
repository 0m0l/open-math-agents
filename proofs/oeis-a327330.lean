import OMAStatements.S_oeis_a327330

open OMA.S_oeis_a327330

namespace OMA.P_oeis_a327330

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ne128 : term true (2 ^ 7) ≠ term false (2 ^ 7) := by
  decide +kernel

end OMA.P_oeis_a327330

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a327330.main) := by
  intro h
  exact OMA.P_oeis_a327330.ne128 (h 7)
