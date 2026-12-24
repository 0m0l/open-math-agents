import OMAReductions.R_oeis_a269329_R1_H2_R1_H2_R1_H4_R1_H2_R1

-- Choose a prime p distinct from its prime complement n − 2p.
private abbrev Row (i : ℕ) : Prop :=
  let n := 2 * i + 1
  ∃ p : ℕ, 2*p < n ∧ 3*p ≠ n ∧ p.Prime ∧ (n-2*p).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4575 (i : ℕ) (lo : 4575 ≤ i) (hi : i ≤ 4589) : Row i := by
  interval_cases i
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨79, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4590 (i : ℕ) (lo : 4590 ≤ i) (hi : i ≤ 4604) : Row i := by
  interval_cases i
  · exact ⟨61, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4605 (i : ℕ) (lo : 4605 ≤ i) (hi : i ≤ 4619) : Row i := by
  interval_cases i
  · exact ⟨19, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨29, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4620 (i : ℕ) (lo : 4620 ≤ i) (hi : i ≤ 4634) : Row i := by
  interval_cases i
  · exact ⟨7, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨41, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4635 (i : ℕ) (lo : 4635 ≤ i) (hi : i ≤ 4649) : Row i := by
  interval_cases i
  · exact ⟨7, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4650 (i : ℕ) (lo : 4650 ≤ i) (hi : i ≤ 4664) : Row i := by
  interval_cases i
  · exact ⟨31, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4665 (i : ℕ) (lo : 4665 ≤ i) (hi : i ≤ 4679) : Row i := by
  interval_cases i
  · exact ⟨19, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4680 (i : ℕ) (lo : 4680 ≤ i) (hi : i ≤ 4694) : Row i := by
  interval_cases i
  · exact ⟨19, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨23, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4695 (i : ℕ) (lo : 4695 ≤ i) (hi : i ≤ 4709) : Row i := by
  interval_cases i
  · exact ⟨7, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4710 (i : ℕ) (lo : 4710 ≤ i) (hi : i ≤ 4724) : Row i := by
  interval_cases i
  · exact ⟨97, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 4575 ≤ i) (hi : i ≤ 4724) : Row i := by
  by_cases hb4575 : i ≤ 4589
  · exact cases4575 i (by omega) hb4575
  by_cases hb4590 : i ≤ 4604
  · exact cases4590 i (by omega) hb4590
  by_cases hb4605 : i ≤ 4619
  · exact cases4605 i (by omega) hb4605
  by_cases hb4620 : i ≤ 4634
  · exact cases4620 i (by omega) hb4620
  by_cases hb4635 : i ≤ 4649
  · exact cases4635 i (by omega) hb4635
  by_cases hb4650 : i ≤ 4664
  · exact cases4650 i (by omega) hb4650
  by_cases hb4665 : i ≤ 4679
  · exact cases4665 i (by omega) hb4665
  by_cases hb4680 : i ≤ 4694
  · exact cases4680 i (by omega) hb4680
  by_cases hb4695 : i ≤ 4709
  · exact cases4695 i (by omega) hb4695
  exact cases4710 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a269329_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro n hlo hhi ho
  obtain ⟨j, hj⟩ := ho
  have he : n = 2 * (n / 2) + 1 := by omega
  have h := allCases (n / 2) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h
