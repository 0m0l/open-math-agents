import OMAReductions.R_oeis_a216944_R1_H2_R1_H2_R1

-- For prime r choose p first and set the other prime to r + 3 − 3p.
private abbrev Row (i : ℕ) : Prop :=
  let n := 2 * i + 1
  n.Prime → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = n

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases12575 (i : ℕ) (lo : 12575 ≤ i) (hi : i ≤ 12589) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, 25147, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨13, 25127, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, 25163, by norm_num⟩
  · exact fun _ => ⟨7, 25153, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases12590 (i : ℕ) (lo : 12590 ≤ i) (hi : i ≤ 12604) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨5, 25171, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, 25183, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases12605 (i : ℕ) (lo : 12605 ≤ i) (hi : i ≤ 12619) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨11, 25189, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨23, 25163, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨7, 25219, by norm_num⟩
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases12620 (i : ℕ) (lo : 12620 ≤ i) (hi : i ≤ 12634) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, 25237, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨7, 25229, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, 25247, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨7, 25243, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases12635 (i : ℕ) (lo : 12635 ≤ i) (hi : i ≤ 12649) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases12650 (i : ℕ) (lo : 12650 ≤ i) (hi : i ≤ 12664) : Row i := by
  interval_cases i
  · exact fun _ => ⟨17, 25253, by norm_num⟩
  · exact fun _ => ⟨23, 25237, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, 25301, by norm_num⟩
  · exact fun _ => ⟨3, 25303, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨5, 25309, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases12665 (i : ℕ) (lo : 12665 ≤ i) (hi : i ≤ 12679) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨7, 25321, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨13, 25307, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, 25343, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨7, 25339, by norm_num⟩
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases12680 (i : ℕ) (lo : 12680 ≤ i) (hi : i ≤ 12694) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨7, 25349, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, 25367, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases12695 (i : ℕ) (lo : 12695 ≤ i) (hi : i ≤ 12709) : Row i := by
  interval_cases i
  · exact fun _ => ⟨7, 25373, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨7, 25391, by norm_num⟩
  · exact fun _ => ⟨19, 25357, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases12710 (i : ℕ) (lo : 12710 ≤ i) (hi : i ≤ 12724) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨5, 25411, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨11, 25409, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨13, 25411, by norm_num⟩
  · exact fun h => absurd h (by norm_num)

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

theorem OMA.solution : OMA.R_oeis_a216944_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hp
  obtain ⟨j, hj⟩ := hp.odd_of_ne_two (by omega)
  have he : n = 2 * (n / 2) + 1 := by omega
  have h := allCases (n / 2) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h hp
