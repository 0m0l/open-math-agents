import OMAReductions.R_oeis_a192787_R1_H2_R1_H2_R1

-- A finite list of witnesses.
private abbrev Row (i : ℕ) : Prop :=
  let n := 12*i+1
  ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ (4 : ℚ) / n = 1 / a + 1 / b + 1 / c

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases16 (i : ℕ) (lo : 16 ≤ i) (hi : i ≤ 27) : Row i := by
  interval_cases i
  · exact ⟨50, 1380, 1331700, by norm_num⟩
  · exact ⟨52, 3554, 18942820, by norm_num⟩
  · exact ⟨55, 3980, 9500260, by norm_num⟩
  · exact ⟨58, 4428, 29406348, by norm_num⟩
  · exact ⟨62, 2139, 1030998, by norm_num⟩
  · exact ⟨64, 5398, 43702208, by norm_num⟩
  · exact ⟨67, 5920, 21021920, by norm_num⟩
  · exact ⟨70, 6464, 62668480, by norm_num⟩
  · exact ⟨73, 7038, 8734158, by norm_num⟩
  · exact ⟨76, 7626, 87226188, by norm_num⟩
  · exact ⟨80, 3580, 4482160, by norm_num⟩
  · exact ⟨82, 8884, 118379300, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 16 ≤ i) (hi : i ≤ 27) : Row i := by
  exact cases16 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a192787_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu _ h
  have ht := allCases (n/12) (by omega) (by omega)
  unfold Row at ht
  rwa [← show n = 12*(n/12)+1 by omega] at ht
