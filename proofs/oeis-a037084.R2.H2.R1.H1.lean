import OMAReductions.R_oeis_a037084_R2_H2_R1

open OMA.S_oeis_a037084

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a037084_R2_H2_R1.H1 := by
  intro x _ hi hm
  have he : x = 32 * (x/32) + 5 := by omega
  generalize hh : x/32 = i at he
  have h : i ≤ 15 := by omega
  subst x
  interval_cases i
  · exact ⟨0, by unfold inCycle; decide +kernel⟩
  · exact ⟨5, by unfold inCycle; decide +kernel⟩
  · exact ⟨19, by unfold inCycle; decide +kernel⟩
  · exact ⟨35, by unfold inCycle; decide +kernel⟩
  · exact ⟨33, by unfold inCycle; decide +kernel⟩
  · exact ⟨51, by unfold inCycle; decide +kernel⟩
  · exact ⟨28, by unfold inCycle; decide +kernel⟩
  · exact ⟨98, by unfold inCycle; decide +kernel⟩
  · exact ⟨62, by unfold inCycle; decide +kernel⟩
  · exact ⟨57, by unfold inCycle; decide +kernel⟩
  · exact ⟨29, by unfold inCycle; decide +kernel⟩
  · exact ⟨32, by unfold inCycle; decide +kernel⟩
  · exact ⟨29, by unfold inCycle; decide +kernel⟩
  · exact ⟨27, by unfold inCycle; decide +kernel⟩
  · exact ⟨22, by unfold inCycle; decide +kernel⟩
  · exact ⟨58, by unfold inCycle; decide +kernel⟩
