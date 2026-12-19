import OMAStatements.S_oeis_a071284

-- Original proof: @senamakel and Medulla (PR #7844).
-- Preceding shorter proof: @jrflga (bd432882dcfd9becf0632cc98c574ab8f8cd01c7).
-- Direct verification of the ten residue classes for order four.

open OMA.S_oeis_a071284
set_option maxHeartbeats 200000 in
set_option maxRecDepth 10000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a071284.main := by
  intro i
  have hr : i % 10 < 10 := Nat.mod_lt _ (by decide)
  generalize he : i % 10 = r at *
  interval_cases r
  all_goals
    simp only [denominatorAt]
    repeat'
      rw [OMA.S_oeis_a071284.peirce]
      simp (disch := omega) only [expandStream, if_pos, if_neg]
    norm_num
