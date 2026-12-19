import OMAReductions.R_oeis_a285796_R1

-- Credit: @chimestone
-- For each n from 83 through 1000, try a first summand a from this list.
-- The second summand is determined by n and a.
private def firstSummands : List ℕ :=
  [1, 6, 10, 14, 15, 21, 22, 26, 33, 34, 35, 38, 39, 51, 55, 57]

private def isWitness (n a : ℕ) : Bool :=
  decide (0 < a ∧ a < n ∧ ArithmeticFunction.moebius a = 1 ∧
    ArithmeticFunction.moebius (n - a) = 1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem coversInterval :
    (List.range' 83 918).all (fun n => firstSummands.any (isWitness n)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a285796_R1.H1 := by
  intro n hlo hhi
  have hn : n ∈ List.range' 83 918 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
  obtain ⟨a, _, ha⟩ := List.any_eq_true.mp (List.all_eq_true.mp coversInterval n hn)
  obtain ⟨hpos, hlt, hμa, hμb⟩ := of_decide_eq_true (show isWitness n a = true from ha)
  exact ⟨a, n - a, hpos, by omega, by omega, hμa, hμb⟩
