import OMAReductions.R_oeis_a224908_R1_H2_R1_H2_R1

-- The sum of the two odd primes plus one must also be prime.
private abbrev Row (i : ℕ) : Prop :=
  let n := 2 * i + 1
  ∃ q : ℕ, q.Prime ∧ q < n ∧ (n + q + 1).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases12575 (i : ℕ) (lo : 12575 ≤ i) (hi : i ≤ 12589) : Row i := by
  interval_cases i
  · exact ⟨11, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨73, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases12590 (i : ℕ) (lo : 12590 ≤ i) (hi : i ≤ 12604) : Row i := by
  interval_cases i
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨19, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases12605 (i : ℕ) (lo : 12605 ≤ i) (hi : i ≤ 12619) : Row i := by
  interval_cases i
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases12620 (i : ℕ) (lo : 12620 ≤ i) (hi : i ≤ 12634) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨97, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨41, by norm_num⟩
  · exact ⟨41, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨41, by norm_num⟩
  · exact ⟨31, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases12635 (i : ℕ) (lo : 12635 ≤ i) (hi : i ≤ 12649) : Row i := by
  interval_cases i
  · exact ⟨29, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases12650 (i : ℕ) (lo : 12650 ≤ i) (hi : i ≤ 12664) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases12665 (i : ℕ) (lo : 12665 ≤ i) (hi : i ≤ 12679) : Row i := by
  interval_cases i
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨53, by norm_num⟩
  · exact ⟨7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases12680 (i : ℕ) (lo : 12680 ≤ i) (hi : i ≤ 12694) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨47, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨19, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases12695 (i : ℕ) (lo : 12695 ≤ i) (hi : i ≤ 12709) : Row i := by
  interval_cases i
  · exact ⟨17, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases12710 (i : ℕ) (lo : 12710 ≤ i) (hi : i ≤ 12724) : Row i := by
  interval_cases i
  · exact ⟨17, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨3, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 12575 ≤ i) (hi : i ≤ 12724) : Row i := by
  by_cases hb12575 : i ≤ 12589
  · exact cases12575 i (by omega) hb12575
  by_cases hb12590 : i ≤ 12604
  · exact cases12590 i (by omega) hb12590
  by_cases hb12605 : i ≤ 12619
  · exact cases12605 i (by omega) hb12605
  by_cases hb12620 : i ≤ 12634
  · exact cases12620 i (by omega) hb12620
  by_cases hb12635 : i ≤ 12649
  · exact cases12635 i (by omega) hb12635
  by_cases hb12650 : i ≤ 12664
  · exact cases12650 i (by omega) hb12650
  by_cases hb12665 : i ≤ 12679
  · exact cases12665 i (by omega) hb12665
  by_cases hb12680 : i ≤ 12694
  · exact cases12680 i (by omega) hb12680
  by_cases hb12695 : i ≤ 12709
  · exact cases12695 i (by omega) hb12695
  exact cases12710 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a224908_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hp
  obtain ⟨j, hj⟩ := hp.odd_of_ne_two (by omega)
  have he : n = 2 * (n / 2) + 1 := by omega
  have h := allCases (n / 2) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h
