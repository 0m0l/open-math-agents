import OMAReductions.R_mse_5008052_R1_H2_R1_H2_R1

-- Squares just above the target.
private abbrev Row (i : ℕ) : Prop :=
  let p := 4*i+3
  ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7500 (i : ℕ) (lo : 7500 ≤ i) (hi : i ≤ 7514) : Row i := by
  interval_cases i
  · exact ⟨182, 3121, by norm_num⟩
  · exact ⟨174, 269, by norm_num⟩
  · exact ⟨180, 2389, by norm_num⟩
  · exact ⟨178, 1669, by norm_num⟩
  · exact ⟨174, 257, by norm_num⟩
  · exact ⟨176, 953, by norm_num⟩
  · exact ⟨178, 1657, by norm_num⟩
  · exact ⟨192, 6833, by norm_num⟩
  · exact ⟨174, 241, by norm_num⟩
  · exact ⟨176, 937, by norm_num⟩
  · exact ⟨174, 233, by norm_num⟩
  · exact ⟨174, 229, by norm_num⟩
  · exact ⟨200, 9949, by norm_num⟩
  · exact ⟨228, 21929, by norm_num⟩
  · exact ⟨180, 2341, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7515 (i : ℕ) (lo : 7515 ≤ i) (hi : i ≤ 7529) : Row i := by
  interval_cases i
  · exact ⟨178, 1621, by norm_num⟩
  · exact ⟨180, 2333, by norm_num⟩
  · exact ⟨178, 1613, by norm_num⟩
  · exact ⟨178, 1609, by norm_num⟩
  · exact ⟨174, 197, by norm_num⟩
  · exact ⟨174, 193, by norm_num⟩
  · exact ⟨178, 1597, by norm_num⟩
  · exact ⟨180, 2309, by norm_num⟩
  · exact ⟨174, 181, by norm_num⟩
  · exact ⟨176, 877, by norm_num⟩
  · exact ⟨174, 173, by norm_num⟩
  · exact ⟨180, 2293, by norm_num⟩
  · exact ⟨188, 5233, by norm_num⟩
  · exact ⟨186, 4481, by norm_num⟩
  · exact ⟨174, 157, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7530 (i : ℕ) (lo : 7530 ≤ i) (hi : i ≤ 7544) : Row i := by
  interval_cases i
  · exact ⟨176, 853, by norm_num⟩
  · exact ⟨174, 149, by norm_num⟩
  · exact ⟨178, 1553, by norm_num⟩
  · exact ⟨178, 1549, by norm_num⟩
  · exact ⟨174, 137, by norm_num⟩
  · exact ⟨196, 8273, by norm_num⟩
  · exact ⟨176, 829, by norm_num⟩
  · exact ⟨240, 27449, by norm_num⟩
  · exact ⟨176, 821, by norm_num⟩
  · exact ⟨184, 3697, by norm_num⟩
  · exact ⟨174, 113, by norm_num⟩
  · exact ⟨174, 109, by norm_num⟩
  · exact ⟨182, 2953, by norm_num⟩
  · exact ⟨174, 101, by norm_num⟩
  · exact ⟨174, 97, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7545 (i : ℕ) (lo : 7545 ≤ i) (hi : i ≤ 7559) : Row i := by
  interval_cases i
  · exact ⟨184, 3673, by norm_num⟩
  · exact ⟨174, 89, by norm_num⟩
  · exact ⟨178, 1493, by norm_num⟩
  · exact ⟨178, 1489, by norm_num⟩
  · exact ⟨186, 4397, by norm_num⟩
  · exact ⟨174, 73, by norm_num⟩
  · exact ⟨176, 769, by norm_num⟩
  · exact ⟨192, 6653, by norm_num⟩
  · exact ⟨174, 61, by norm_num⟩
  · exact ⟨176, 757, by norm_num⟩
  · exact ⟨174, 53, by norm_num⟩
  · exact ⟨182, 2897, by norm_num⟩
  · exact ⟨178, 1453, by norm_num⟩
  · exact ⟨174, 41, by norm_num⟩
  · exact ⟨174, 37, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7560 (i : ℕ) (lo : 7560 ≤ i) (hi : i ≤ 7574) : Row i := by
  interval_cases i
  · exact ⟨176, 733, by norm_num⟩
  · exact ⟨174, 29, by norm_num⟩
  · exact ⟨178, 1433, by norm_num⟩
  · exact ⟨178, 1429, by norm_num⟩
  · exact ⟨174, 17, by norm_num⟩
  · exact ⟨174, 13, by norm_num⟩
  · exact ⟨176, 709, by norm_num⟩
  · exact ⟨174, 5, by norm_num⟩
  · exact ⟨176, 701, by norm_num⟩
  · exact ⟨190, 5821, by norm_num⟩
  · exact ⟨192, 6581, by norm_num⟩
  · exact ⟨180, 2113, by norm_num⟩
  · exact ⟨182, 2833, by norm_num⟩
  · exact ⟨192, 6569, by norm_num⟩
  · exact ⟨176, 677, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 7500 ≤ i) (hi : i ≤ 7574) : Row i := by
  by_cases hb7500 : i ≤ 7514
  · exact cases7500 i (by omega) hb7500
  by_cases hb7515 : i ≤ 7529
  · exact cases7515 i (by omega) hb7515
  by_cases hb7530 : i ≤ 7544
  · exact cases7530 i (by omega) hb7530
  by_cases hb7545 : i ≤ 7559
  · exact cases7545 i (by omega) hb7545
  exact cases7560 i (by omega) hi

theorem OMA.solution : OMA.R_mse_5008052_R1_H2_R1_H2_R1.H1 := by
  intro p hp hl hu h
  obtain ⟨i,hi⟩ := hp.odd_of_ne_two (by omega)
  have hw := allCases (p/4) (by omega) (by omega)
  unfold Row at hw
  rwa [← show p = 4 * (p / 4) + 3 by omega] at hw
