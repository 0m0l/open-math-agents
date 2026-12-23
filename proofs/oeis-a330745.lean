import OMAStatements.S_oeis_a330745

/-!
J. Lowell's November 2021 counterexample in https://oeis.org/A019505
transfers to the deflated subsequence conjecture in https://oeis.org/A330745.
Recompute the 64th term from the recurrence and compare it with Lowell's
smaller integer. No OEIS table or unproved computation is used as a premise.
-/

open OMA.S_oeis_a330745

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term63 : a 63 = (97039187544499200, [10, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]) := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a330745.main) := by
  intro h
  have record := h.2 63 [6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]
  rw [term63] at record
  exact (by decide +kernel : ¬ (64512 < 63360)) (record (by decide +kernel))
