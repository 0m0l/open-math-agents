import OMAReductions.R_oeis_a103274_R1_H2_R1_H2_R1_H4_R1_H2_R1

-- Subtract twice a prime and test the remainder for primality.
private abbrev Row (i : ℕ) : Prop :=
  let n := 2 * i + 1
  n.Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n = 2*q + r

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4575 (i : ℕ) (lo : 4575 ≤ i) (hi : i ≤ 4589) : Row i := by
  interval_cases i
  · exact fun _ => ⟨7, 9137, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, 9151, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, 9157, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨11, 9151, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4590 (i : ℕ) (lo : 4590 ≤ i) (hi : i ≤ 4604) : Row i := by
  interval_cases i
  · exact fun _ => ⟨61, 9059, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, 9181, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨13, 9173, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, 9199, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, 9203, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4605 (i : ℕ) (lo : 4605 ≤ i) (hi : i ≤ 4619) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨11, 9199, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, 9221, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨29, 9181, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4620 (i : ℕ) (lo : 4620 ≤ i) (hi : i ≤ 4634) : Row i := by
  interval_cases i
  · exact fun _ => ⟨7, 9227, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨29, 9199, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4635 (i : ℕ) (lo : 4635 ≤ i) (hi : i ≤ 4649) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨19, 9239, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, 9277, by norm_num⟩
  · exact fun _ => ⟨3, 9277, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨5, 9283, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4650 (i : ℕ) (lo : 4650 ≤ i) (hi : i ≤ 4664) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨17, 9277, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨13, 9293, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, 9319, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4665 (i : ℕ) (lo : 4665 ≤ i) (hi : i ≤ 4679) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨7, 9323, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, 9337, by norm_num⟩
  · exact fun _ => ⟨3, 9337, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, 9343, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4680 (i : ℕ) (lo : 4680 ≤ i) (hi : i ≤ 4694) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨11, 9349, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, 9371, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4695 (i : ℕ) (lo : 4695 ≤ i) (hi : i ≤ 4709) : Row i := by
  interval_cases i
  · exact fun _ => ⟨7, 9377, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, 9391, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, 9397, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨5, 9403, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, 9413, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases4710 (i : ℕ) (lo : 4710 ≤ i) (hi : i ≤ 4724) : Row i := by
  interval_cases i
  · exact fun _ => ⟨97, 9227, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨5, 9421, by norm_num⟩
  · exact fun _ => ⟨7, 9419, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, 9433, by norm_num⟩
  · exact fun _ => ⟨3, 9433, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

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

theorem OMA.solution : OMA.R_oeis_a103274_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro n hlo hhi hp
  obtain ⟨j, hj⟩ := hp.odd_of_ne_two (by omega)
  have he : n = 2 * (n / 2) + 1 := by omega
  have h := allCases (n / 2) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h hp
